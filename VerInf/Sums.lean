/-! Exact reference sums. A device proof must separately justify exact
representability or bound rounding error for the chosen evaluation order.

`sumRange n f` accumulates `f 0 + f 1 + ... + f (n-1)` as
`((0 + f 0) + f 1) + ...`, the same order as a serial loop.
-/

namespace VerInf

def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

theorem sumRange_congr {n : Nat} {f g : Nat → Int}
    (h : ∀ i, i < n → f i = g i) : sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [sumRange, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),
          h n (Nat.lt_succ_self n)]

theorem sumRange_add (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp [sumRange, ih]
    omega

theorem sumRange_split (m n : Nat) (f : Nat → Int) :
    sumRange (m + n) f = sumRange m f + sumRange n (fun j => f (m + j)) := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    rw [Nat.add_succ, sumRange, ih, sumRange]
    omega

theorem sumRange_const_zero (n : Nat) : sumRange n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumRange, ih]

/-- A constant sum: `sumRange n (fun _ => c) = n * c`. -/
theorem sumRange_const (n : Nat) (c : Int) :
    sumRange n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
      simp only [sumRange, ih, Int.natCast_succ]
      rw [Int.add_mul, Int.one_mul]

/-- A sum whose terms vanish past `n` is unchanged by the extra width. -/
theorem sumRange_zero_tail (n m : Nat) (f : Nat → Int)
    (h : ∀ k, n ≤ k → f k = 0) : sumRange (n + m) f = sumRange n f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.add_succ, sumRange, ih]
    rw [h (n + m) (Nat.le_add_right n m), Int.add_zero]

theorem sumRange_flatten (a b : Nat) (f : Nat → Int) :
    sumRange a (fun i => sumRange b (fun j => f (i * b + j))) =
      sumRange (a * b) f := by
  induction a with
  | zero => simp [sumRange]
  | succ a ih =>
    rw [sumRange, ih, Nat.succ_mul, sumRange_split]

theorem sumRange_swap (a b : Nat) (f : Nat → Nat → Int) :
    sumRange a (fun i => sumRange b (fun j => f i j)) =
      sumRange b (fun j => sumRange a (fun i => f i j)) := by
  induction a with
  | zero => simp [sumRange, sumRange_const_zero]
  | succ a ih =>
    calc
      sumRange (a + 1) (fun i => sumRange b (fun j => f i j))
          = sumRange a (fun i => sumRange b (fun j => f i j)) +
              sumRange b (fun j => f a j) := rfl
      _ = sumRange b (fun j => sumRange a (fun i => f i j)) +
              sumRange b (fun j => f a j) := by rw [ih]
      _ = sumRange b (fun j => sumRange a (fun i => f i j) + f a j) := by
            rw [sumRange_add]
      _ = sumRange b (fun j => sumRange (a + 1) (fun i => f i j)) := by
            apply sumRange_congr
            intro j _
            rfl

/-- Reindexing by the transposition `(d, i) -> 4*i + d` over a `4 x G` grid.
This is what makes the transposed fragment encoding a permutation of the
contraction indices rather than a different sum. -/
theorem sumRange_transpose (G : Nat) (f : Nat → Int) :
    sumRange (4 * G) (fun k => f (4 * (k % G) + k / G)) = sumRange (4 * G) f := by
  cases G with
  | zero => simp [sumRange]
  | succ G' =>
    have hG : 0 < G' + 1 := Nat.succ_pos G'
    rw [← sumRange_flatten 4 (G' + 1) (fun k => f (4 * (k % (G' + 1)) + k / (G' + 1)))]
    rw [← sumRange_flatten 4 (G' + 1) f]
    have hcongr :
        sumRange 4 (fun d => sumRange (G' + 1)
          (fun i => f (4 * ((d * (G' + 1) + i) % (G' + 1)) + (d * (G' + 1) + i) / (G' + 1))))
          = sumRange 4 (fun d => sumRange (G' + 1) (fun i => f (4 * i + d))) := by
      apply sumRange_congr
      intro d _
      apply sumRange_congr
      intro i hi
      have hmod : (d * (G' + 1) + i) % (G' + 1) = i := by
        rw [Nat.add_comm (d * (G' + 1)) i, Nat.mul_comm d (G' + 1)]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
      have hdiv : (d * (G' + 1) + i) / (G' + 1) = d := by
        rw [Nat.add_comm (d * (G' + 1)) i, Nat.mul_comm d (G' + 1)]
        rw [Nat.add_mul_div_left _ _ hG, Nat.div_eq_of_lt hi, Nat.zero_add]
      rw [hmod, hdiv]
    rw [hcongr]
    rw [sumRange_swap 4 (G' + 1) (fun d i => f (4 * i + d))]
    rw [show (fun i => sumRange 4 (fun d => f (4 * i + d)))
          = (fun i => sumRange 4 (fun d => f (i * 4 + d))) from by
          funext i
          apply sumRange_congr
          intro d _
          rw [Nat.mul_comm 4 i]]
    rw [sumRange_flatten (G' + 1) 4 f, Nat.mul_comm (G' + 1) 4,
        ← sumRange_flatten 4 (G' + 1) f]

/-- Split a sum over an even width into its even-indexed and odd-indexed
terms. This is the algebraic identity behind a stride-2 reduction level:
`sumRange (2*a) g = sumRange a g∘(2·) + sumRange a g∘(2·+1)`. -/
theorem sumRange_parity (a : Nat) (g : Nat → Int) :
    sumRange (2 * a) g =
      sumRange a (fun e => g (2 * e)) + sumRange a (fun e => g (2 * e + 1)) := by
  induction a with
  | zero => simp [sumRange]
  | succ a ih =>
      rw [show 2 * (a + 1) = 2 * a + 1 + 1 by omega, sumRange, sumRange]
      rw [ih]
      simp only [sumRange]
      omega

/-- A normalized causal linear-attention coordinate lies between the prefix
bounds when its denominator is positive. State the inequality without division
on an exact integer grid. Positive epsilon adds mass at value zero. This
algebraic bound does not account for rounding in the device implementation. -/
theorem weighted_prefix_bounds (n : Nat) (w v : Nat → Int) (lo hi eps : Int)
    (he : 0 ≤ eps) (hz : eps = 0 ∨ (lo ≤ 0 ∧ 0 ≤ hi))
    (h : ∀ i, i < n → 0 ≤ w i ∧ lo ≤ v i ∧ v i ≤ hi) :
    (sumRange n w + eps) * lo ≤ sumRange n (fun i => w i * v i) ∧
    sumRange n (fun i => w i * v i) ≤ (sumRange n w + eps) * hi := by
  induction n with
  | zero =>
    simp only [sumRange, Int.zero_add]
    rcases hz with rfl | ⟨hl, hu⟩
    · simp
    · have a := Int.mul_le_mul_of_nonneg_left hl he
      have b := Int.mul_le_mul_of_nonneg_left hu he
      simpa using And.intro a b
  | succ n ih =>
    obtain ⟨a, b⟩ := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    obtain ⟨hw, hl, hu⟩ := h n (Nat.lt_succ_self n)
    have l := Int.mul_le_mul_of_nonneg_left hl hw
    have u := Int.mul_le_mul_of_nonneg_left hu hw
    simp only [sumRange, Int.add_mul] at a b ⊢
    omega

/-- Constant unit values make the numerator equal to the full weight sum.
Dropping earlier blocks from just the denominator violates the upper bound
of one whenever the omitted mass exceeds epsilon. -/
theorem dropped_prefix_exceeds_one (past block : Nat) (w : Nat → Int) (eps : Int)
    (lost : eps < sumRange past w) :
    sumRange block (fun j => w (past + j)) + eps <
      sumRange (past + block) (fun i => w i * 1) := by
  simp only [Int.mul_one]
  change _ < sumRange (past + block) w
  rw [sumRange_split]
  omega

end VerInf
