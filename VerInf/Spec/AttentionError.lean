import VerInf.Numeric.Binary

/-! Weight rounding on the numerator path of one attention coordinate.
Weights share one nonnegative integer scale. Signed values and the output
share a second scale. The reference denominator uses the original weights.
The local relative bound is checked, so tiny weights rounded to zero cannot
silently use the normal-range BF16 budget. -/

namespace VerInf.Spec.AttentionError

/-- Original weight, rounded weight and value. -/
abbrev Term := Nat × Nat × Int

def check (xs : List Term) (M : Nat) : Bool :=
  xs.all fun (w,b,v) => decide (256 * ((b : Int) - w).natAbs ≤ w ∧ v.natAbs ≤ M)

def mass : List Term → Nat
  | [] => 0
  | (w,_,_) :: xs => w + mass xs

def numerator : List Term → Int
  | [] => 0
  | (w,_,v) :: xs => (w : Int) * v + numerator xs

def roundedNumerator : List Term → Int
  | [] => 0
  | (_,b,v) :: xs => (b : Int) * v + roundedNumerator xs

def weightedAbs : List Term → Nat
  | [] => 0
  | (w,_,v) :: xs => w * v.natAbs + weightedAbs xs

theorem weighted_bound (xs : List Term) (M : Nat) (h : check xs M = true) :
    256 * (roundedNumerator xs - numerator xs).natAbs ≤ weightedAbs xs ∧
    weightedAbs xs ≤ mass xs * M := by
  induction xs with
  | nil => simp [weightedAbs, roundedNumerator, numerator, mass]
  | cons term xs ih =>
    obtain ⟨w,b,v⟩ := term
    simp only [check, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨prior, size⟩ := ih h.2
    simp only [roundedNumerator, numerator, weightedAbs, mass]
    constructor
    · rw [show (b : Int) * v + roundedNumerator xs - ((w : Int) * v + numerator xs) =
          ((b : Int) - w) * v + (roundedNumerator xs - numerator xs) by
            rw [Int.sub_mul]; omega]
      apply Nat.le_trans (Nat.mul_le_mul_left 256 (Int.natAbs_add_le _ _))
      rw [Nat.mul_add, Int.natAbs_mul, ← Nat.mul_assoc]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ h.1.1) prior
    · rw [Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ h.1.2) size

/-- With a positive common mass Z, the output error is at most M/256 in
value units. This is an absolute bound even when signed values cancel. -/
theorem bound (xs : List Term) (M : Nat) (h : check xs M = true) :
    256 * (roundedNumerator xs - numerator xs).natAbs ≤ mass xs * M :=
  Nat.le_trans (weighted_bound xs M h).1 (weighted_bound xs M h).2

theorem numerator_bound (xs : List Term) : (numerator xs).natAbs ≤ weightedAbs xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons term xs ih =>
    obtain ⟨w,b,v⟩ := term
    simp only [numerator, weightedAbs]
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    rw [Int.natAbs_mul, Int.natAbs_ofNat]
    exact Nat.add_le_add_left ih _

private theorem cross (a n : Int) (z d : Nat) :
    (a * z - n * d).natAbs ≤ (a - n).natAbs * z + n.natAbs * ((d : Int) - z).natAbs := by
  rw [show a * z - n * d = (a - n) * z + n * ((z : Int) - d) by
    rw [Int.sub_mul, Int.mul_sub]; omega]
  apply Nat.le_trans (Int.natAbs_add_le _ _)
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_ofNat,
      show ((z : Int) - d).natAbs = ((d : Int) - z).natAbs by omega]
  exact Nat.le_refl _

/-- Let A/Z be the reference output, N/D the implemented ratio and y the
stored output in value units. The three residuals cover accumulation,
mass and final division/rounding. Given these independent budgets, the
result bounds |y - A/Z| after multiplication by 256 D Z. -/
theorem output_bound (xs : List Term) (M : Nat) (h : check xs M = true)
    (N : Int) (D : Nat) (y : Int) (dn dz dr : Nat)
    (acc : (N - roundedNumerator xs).natAbs ≤ dn)
    (den : ((D : Int) - mass xs).natAbs ≤ dz) (small : dz < mass xs)
    (store : (y * D - N).natAbs ≤ dr) :
    0 < D ∧ 256 * D * (y * mass xs - numerator xs).natAbs ≤
      mass xs * (weightedAbs xs + 256 * (dn + dr + M * dz)) := by
  have hn := Nat.le_trans (numerator_bound xs) (weighted_bound xs M h).2
  have weight := (weighted_bound xs M h).1
  have num : 256 * (y * D - numerator xs).natAbs ≤ weightedAbs xs + 256 * (dn + dr) := by
    omega
  have eq : (y * mass xs - numerator xs) * (D : Int) =
      y * D * (mass xs : Int) - numerator xs * D := by
    rw [Int.sub_mul, Int.mul_right_comm]
  refine ⟨by omega, ?_⟩
  have scaled := congrArg Int.natAbs eq
  rw [Int.natAbs_mul, Int.natAbs_ofNat] at scaled
  rw [Nat.mul_right_comm, Nat.mul_assoc, scaled]
  apply Nat.le_trans (Nat.mul_le_mul_left 256 (cross _ _ _ _))
  rw [Nat.mul_add, ← Nat.mul_assoc]
  have p := Nat.mul_le_mul_right (mass xs) num
  have q := Nat.mul_le_mul_left 256 (Nat.mul_le_mul hn den)
  apply Nat.le_trans (Nat.add_le_add p q)
  rw [Nat.mul_comm (weightedAbs xs + _), Nat.mul_assoc (mass xs),
      Nat.mul_left_comm 256 (mass xs), ← Nat.mul_add, Nat.add_assoc,
      ← Nat.mul_add]
  exact Nat.le_refl _

open VerInf.Binary

/-- FP32 weight bits and signed BF16 value bits. Decode to integer units
of 2⁻¹⁴⁹. Rounding a nonnegative FP32 word drops its low 16 bits with
ties to even, including carry to the next exponent. -/
abbrev Input := Nat × Nat

def term (p : Input) : Term :=
  ((decode32 p.1).toNat, (decode32 (significand p.1 65536 * 65536)).toNat,
   decode32 (p.2 * 65536))

def finite (p : Input) : Bool :=
  decide (p.1 < 2^31) && finite32 p.1 && finite32 (significand p.1 65536 * 65536)
    && finite32 (p.2 * 65536)

/-- Check a mixed numerator and an observed output against two budgets.
The second budget is measured relative to the mixed result and therefore
requires exact zero if the rounded-weight numerator cancels. -/
def accepts (raw : List Input) (word M : Nat) : Bool :=
  let xs := raw.map term
  let y := decode32 (word * 65536)
  raw.all finite && finite32 (word * 65536) && check xs M &&
    decide (0 < mass xs ∧
      256 * (y * mass xs - roundedNumerator xs).natAbs ≤ (roundedNumerator xs).natAbs)

theorem observed (raw : List Input) (word M : Nat) (ok : accepts raw word M = true) :
    let xs := raw.map term
    let y := decode32 (word * 65536)
    0 < mass xs ∧
      256 * (y * mass xs - numerator xs).natAbs ≤ weightedAbs xs + (roundedNumerator xs).natAbs := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at ok
  have h := (weighted_bound _ M ok.1.2).1
  exact ⟨ok.2.1, by omega⟩

end VerInf.Spec.AttentionError
