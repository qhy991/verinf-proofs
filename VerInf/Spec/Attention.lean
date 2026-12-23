import VerInf.Spec.CausalBlocks
import VerInf.Spec.OnlineAttention

/-! Bottom-right causal attention for a single head in exact arithmetic.
The same statement applies independently to every head and output column. -/
namespace VerInf.Spec.Attention
open CausalBlocks OnlineAttention

abbrev Matrix (α : Type) := Nat → Nat → α

def score {α : Type} (a : Algebra α) (d : Nat) (scale : α)
    (q k : Matrix α) (i j : Nat) : α :=
  a.mul scale (sum a (fun t => a.mul (q i t) (k j t)) (List.range d))

/-- The dense side enumerates keys directly, without any block metadata.
Use scale = 1 / sqrt(d) for standard scaled dot-product attention. -/
def Equivalent (nq nk tm tn b : Nat) (blocks : Blocks) : Prop :=
  ∀ {α : Type} (a : Algebra α) (d : Nat) (scale : α) (q k v : Matrix α)
    (i col : Nat), i < nq → i / tm = b →
    ∀ schedule, List.Perm schedule (tiles nq nk tn i blocks) →
      online a (score a d scale q k i) (fun j => v j col) schedule =
      dense a (score a d scale q k i) (fun j => v j col) (keys nq nk i)

theorem fromList {nq nk tm tn b : Nat} {blocks : Blocks}
    (bypass : Nat → Bool) (ok : check nq nk tm tn b blocks bypass = true) : Equivalent nq nk tm tn b blocks := by
  intro α a d scale q k v i col row inBlock schedule reordered
  exact online_eq_dense a _ _ _ _ (reordered.flatten.trans (coverage ok row inBlock))

/-- A concrete valid key is absent from the row. This is stronger than a
failure to match a canonical list (which can also be caused by ordering). -/
def LostKey (nq nk tm tn b : Nat) (blocks : Blocks) (i j : Nat) : Prop :=
  i < nq ∧ i / tm = b ∧ j ∈ keys nq nk i ∧ j ∉ (tiles nq nk tn i blocks).flatten

theorem lostOfMissingId {nq nk tm tn b i j : Nat} {blocks : Blocks}
    (row : i < nq) (inBlock : i / tm = b) (valid : j < nk) (visible : j + nq ≤ i + nk)
    (ht : 0 < tn) (absent : j / tn ∉ blocks.partialIds ++ blocks.fullIds) :
    LostKey nq nk tm tn b blocks i j := by
  refine ⟨row, inBlock, List.mem_filter.mpr ⟨List.mem_range.mpr valid, decide_eq_true visible⟩, ?_⟩
  have unique (c : Nat) (h : j ∈ tile nk tn c) : j / tn = c := by
    have bounds := mem_tile.mp h
    have lo := (Nat.le_div_iff_mul_le ht).mpr bounds.1
    have hi := (Nat.div_lt_iff_lt_mul ht).mpr (show j < (c+1)*tn by omega)
    omega
  intro mem
  apply absent
  obtain ⟨xs, source, hj⟩ := List.mem_flatten.mp mem
  rcases List.mem_append.mp source with left | right
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp left
    rw [unique c (List.mem_filter.mp hj).1]
    exact List.mem_append.mpr (.inl hc)
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp right
    rw [unique c hj]
    exact List.mem_append.mpr (.inr hc)

def pulse {α : Type} (a : Algebra α) (one : α) (j k : Nat) : α :=
  if k = j then one else a.zero

/-- Numerator and mass before division, so even a fractional pulse response
is represented exactly by two naturals. -/
def uniformParts (j : Nat) (xs : List Nat) : Nat × Nat :=
  (sum unitWeights (weighted unitWeights (fun _ => 0) (pulse unitWeights 1 j) 0) xs,
   sum unitWeights (weight unitWeights (fun _ => 0) 0) xs)

private theorem uniformRange (j n : Nat) :
    uniformParts j (List.range n) = (if j < n then 1 else 0, n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold uniformParts at *
    rw [List.range_succ, sum_append, sum_append]
    obtain ⟨a, b⟩ := Prod.mk.inj ih
    rw [a, b]
    simp [sum, weighted, weight, pulse, unitWeights, Nat.add, Nat.mul]
    split <;> split <;> split <;> omega

theorem LostKey.uniform {nq nk tm tn b i j : Nat} {blocks : Blocks}
    (lost : LostKey nq nk tm tn b blocks i j) :
    uniformParts j (keys nq nk i) = (1, i + nk + 1 - nq) := by
  have row := lost.1
  obtain ⟨_, vis⟩ := List.mem_filter.mp lost.2.2.1
  have visible := of_decide_eq_true vis
  let n := i + nk + 1 - nq
  have hn : n ≤ nk := by omega
  have keyRange : keys nq nk i = List.range n := by
    have splitAt : List.range nk = List.range n ++ List.range' n (nk - n) := by
      rw [List.range'_eq_map_range, ← List.range_add, Nat.add_sub_of_le hn]
    unfold keys
    rw [splitAt, List.filter_append]
    have left : (List.range n).filter (fun k => decide (k + nq ≤ i + nk)) = List.range n := by
      apply List.filter_eq_self.mpr
      simp only [List.mem_range, decide_eq_true_eq]
      intros
      omega
    rw [left]
    conv => rhs; rw [← List.append_nil (List.range n)]
    congr 1
    apply List.filter_eq_nil_iff.mpr
    simp only [List.mem_range', Nat.one_mul, decide_eq_true_eq]
    rintro k ⟨x, _, rfl⟩
    omega
  rw [keyRange, uniformRange, if_pos (show j < n by omega)]

private theorem pulseSum {α : Type} (a : Algebra α) (one : α)
    (unit : ∀ x, a.mul x one = x) (s : Nat → α) (j : Nat) (xs : List Nat) :
    let n := sum a (fun k => a.mul (a.exp (s k)) (pulse a one j k)) xs
    (j ∈ xs → a.positive n) ∧ (j ∉ xs → n = a.zero) := by
  induction xs with
  | nil => simp [sum]
  | cons k ks ih =>
    by_cases eq : k = j
    · subst k
      simp only [sum, pulse, if_true, unit, List.mem_cons, true_or, not_true_eq_false,
        false_implies, and_true, true_implies]
      by_cases mem : j ∈ ks
      · exact a.add_pos _ _ (a.exp_pos _) (ih.1 mem)
      · have tail := ih.2 mem
        unfold pulse at tail
        rw [tail, a.add_comm, a.zero_add]
        exact a.exp_pos _
    · simpa [sum, pulse, eq, Ne.symm eq, a.mul_zero, a.zero_add] using ih

/-- A missing key has a separating value vector for *any* logits. Use the
field laws for zero and positive quotients explicitly, since truncated
integer division in the unit-weight example need not preserve positivity. -/
theorem LostKey.separates {nq nk tm tn b i j : Nat} {blocks : Blocks}
    (lost : LostKey nq nk tm tn b blocks i j) {α : Type} (a : Algebra α)
    (one : α) (unit : ∀ x, a.mul x one = x)
    (zero : ∀ y, a.div a.zero y = a.zero)
    (nonzero : ∀ x y, a.positive x → a.positive y → a.div x y ≠ a.zero)
    (s : Nat → α) :
    online a s (pulse a one j) (tiles nq nk tn i blocks) = a.zero ∧
    dense a s (pulse a one j) (keys nq nk i) ≠ a.zero := by
  obtain ⟨_, _, visible, absent⟩ := lost
  constructor
  · rw [online_eq_dense a _ _ _ _ (List.Perm.refl _)]
    unfold dense
    rw [(pulseSum a one unit s j _).2 absent, zero]
  · apply nonzero _ _ ((pulseSum a one unit s j _).1 visible)
    have h : weight a s a.zero = fun k => a.exp (s k) := by
      funext k
      simp [weight, a.sub_zero]
    rw [← h]
    revert visible
    cases keys nq nk i with
    | nil => simp
    | cons k ks => exact fun _ => mass_pos a s _ k ks

end VerInf.Spec.Attention
