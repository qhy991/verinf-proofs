/-! One output coordinate of tiled attention over exact scalars. Every tile
uses the running score maximum for both sums. No exponentials are evaluated
by Lean, and no associativity is assumed for machine floating point. -/

namespace VerInf.Spec.OnlineAttention

/-- Primitive laws used by the proof. The ratio is totalized at (0,0) so
that an entirely masked row yields zero. The equivalence holds for any
sequence of pivots, so it needs no order laws for max. -/
structure Algebra (α : Type) where
  zero : α
  add : α → α → α
  mul : α → α → α
  sub : α → α → α
  div : α → α → α
  max : α → α → α
  exp : α → α
  positive : α → Prop
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  mul_zero : ∀ x, mul x zero = zero
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_add : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  sub_zero : ∀ x, sub x zero = x
  exp_shift : ∀ x y z, mul (exp (sub x y)) (exp (sub z x)) = exp (sub z y)
  exp_pos : ∀ x, positive (exp x)
  add_pos : ∀ x y, positive x → positive y → positive (add x y)
  pos_ne_zero : ∀ x, positive x → x ≠ zero
  div_cancel : ∀ c x y, positive c → div (mul c x) (mul c y) = div x y
  div_empty : div zero zero = zero

variable {α : Type} (a : Algebra α)

def sum (f : Nat → α) : List Nat → α
  | [] => a.zero
  | k :: ks => a.add (f k) (sum f ks)

theorem sum_append (f : Nat → α) (xs ys : List Nat) :
    sum a f (xs ++ ys) = a.add (sum a f xs) (sum a f ys) := by
  induction xs with
  | nil => simp [sum, a.zero_add]
  | cons i xs ih => simp only [List.cons_append, sum, ih, a.add_assoc]

theorem sum_perm (f : Nat → α) {xs ys : List Nat} (h : xs.Perm ys) :
    sum a f xs = sum a f ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [sum, ih]
  | swap i j ks =>
    simp only [sum]
    rw [← a.add_assoc, a.add_comm (f j) (f i), a.add_assoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem scale_sum (f g : Nat → α) (c : α) (keys : List Nat)
    (h : ∀ k, a.mul c (f k) = g k) :
    a.mul c (sum a f keys) = sum a g keys := by
  induction keys with
  | nil => exact a.mul_zero c
  | cons k ks ih => simp only [sum, a.mul_add, ih, h]

variable (score value : Nat → α)

def weight (m : α) (k : Nat) := a.exp (a.sub (score k) m)

def weighted (m : α) (k : Nat) := a.mul (weight a score m k) (value k)

private theorem shift_mass (x y : α) (keys : List Nat) :
    a.mul (a.exp (a.sub x y)) (sum a (weight a score x) keys) =
      sum a (weight a score y) keys :=
  scale_sum a _ _ _ keys fun k => a.exp_shift x y (score k)

private theorem shift_numerator (x y : α) (keys : List Nat) :
    a.mul (a.exp (a.sub x y)) (sum a (weighted a score value x) keys) =
      sum a (weighted a score value y) keys := by
  apply scale_sum
  intro k
  unfold weighted weight
  rw [← a.mul_assoc, a.exp_shift]

theorem mass_pos (m : α) (k : Nat) (ks : List Nat) :
    a.positive (sum a (weight a score m) (k :: ks)) := by
  induction ks generalizing k with
  | nil =>
    rw [sum, sum, a.add_comm, a.zero_add]
    exact a.exp_pos _
  | cons i ks ih => exact a.add_pos _ _ (a.exp_pos _) (ih i)

structure State (α : Type) where
  peak : α
  numerator : α
  mass : α

/-- Directly summarize a prefix at its final maximum. The empty prefix
has no maximum, allowing all scores to be negative. -/
def summary : List Nat → Option (State α)
  | [] => none
  | i :: ks =>
    let m := ks.foldl (fun x k => a.max x (score k)) (score i)
    some ⟨m, sum a (weighted a score value m) (i :: ks), sum a (weight a score m) (i :: ks)⟩

def step : Option (State α) → List Nat → Option (State α)
  | state, [] => state
  | none, tile => summary a score value tile
  | some prev, tile =>
    let m := tile.foldl (fun x k => a.max x (score k)) prev.peak
    let c := a.exp (a.sub prev.peak m)
    some ⟨m, a.add (a.mul c prev.numerator) (sum a (weighted a score value m) tile),
             a.add (a.mul c prev.mass) (sum a (weight a score m) tile)⟩

theorem step_summary (prefixKeys tile : List Nat) :
    step a score value (summary a score value prefixKeys) tile =
      summary a score value (prefixKeys ++ tile) := by
  cases tile with
  | nil => simp [step]
  | cons j tile =>
    cases prefixKeys with
    | nil => rfl
    | cons i ks =>
      simp only [step, summary, List.cons_append, List.foldl_append]
      rw [shift_numerator, shift_mass, ← sum_append, ← sum_append]
      rfl

theorem state_invariant (tiles : List (List Nat)) (seen : List Nat) :
    tiles.foldl (step a score value) (summary a score value seen) =
      summary a score value (seen ++ tiles.flatten) := by
  induction tiles generalizing seen with
  | nil => simp
  | cons tile tiles ih =>
    rw [List.foldl_cons, step_summary, ih, List.flatten_cons, List.append_assoc]

def online (tiles : List (List Nat)) : α :=
  match tiles.foldl (step a score value) none with
  | none => a.zero
  | some s => a.div s.numerator s.mass

def dense (keys : List Nat) : α :=
  a.div (sum a (fun k => a.mul (a.exp (score k)) (value k)) keys)
        (sum a (fun k => a.exp (score k)) keys)

theorem online_eq_dense (tiles : List (List Nat)) (keys : List Nat)
    (h : tiles.flatten.Perm keys) :
    online a score value tiles = dense a score value keys := by
  have run := state_invariant a score value tiles []
  simp only [List.nil_append, summary] at run
  unfold online dense
  rw [run, ← sum_perm a _ h, ← sum_perm a _ h]
  cases tiles.flatten with
  | nil => exact a.div_empty.symm
  | cons i ks =>
    let m := ks.foldl (fun x k => a.max x (score k)) (score i)
    change a.div (sum a (weighted a score value m) (i :: ks))
      (sum a (weight a score m) (i :: ks)) = _
    rw [← shift_numerator a score value a.zero, ← shift_mass a score a.zero,
        a.div_cancel _ _ _ (a.exp_pos _)]
    have w : weight a score a.zero = fun k => a.exp (score k) := by
      funext k
      simp [weight, a.sub_zero]
    have v : weighted a score value a.zero = fun k => a.mul (a.exp (score k)) (value k) := by
      funext k
      rw [weighted, w]
    rw [w, v]

theorem online_mass_ne_zero (tiles : List (List Nat)) (s : State α)
    (h : tiles.foldl (step a score value) none = some s) : s.mass ≠ a.zero := by
  have run := state_invariant a score value tiles []
  simp only [List.nil_append, summary] at run
  rw [run] at h
  revert h
  cases tiles.flatten with
  | nil => simp
  | cons i ks =>
    intro h
    cases h
    exact a.pos_ne_zero _ (mass_pos a score _ i ks)

/-- A concrete specialization for uniform scores and integer-valued means.
The unit weight maps all score differences to one. -/
def unitWeights : Algebra Nat where
  zero := 0
  add := Nat.add
  mul := Nat.mul
  sub := Nat.sub
  div := Nat.div
  max := Nat.max
  exp := fun _ => 1
  positive := fun n => 0 < n
  zero_add := Nat.zero_add
  add_comm := Nat.add_comm
  add_assoc := Nat.add_assoc
  mul_zero := Nat.mul_zero
  mul_assoc := Nat.mul_assoc
  mul_add := Nat.mul_add
  sub_zero := Nat.sub_zero
  exp_shift := by intros; rfl
  exp_pos := fun _ => Nat.zero_lt_one
  add_pos := fun _ y h _ => Nat.add_pos_left h y
  pos_ne_zero := fun _ h => Nat.ne_of_gt h
  div_cancel := fun _ x y h => Nat.mul_div_mul_left x y h
  div_empty := rfl

end VerInf.Spec.OnlineAttention
