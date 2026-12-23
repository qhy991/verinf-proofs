import VerInf.Numeric.Binary
import VerInf.Spec.RmsNorm

/-! A finite FP16 observation of weighted RMSNorm with FP32 epsilon.
The observation is independent of the device's thread layout. -/
namespace VerInf.Spec.RmsRow

open VerInf.Binary

/-- Input, weight and observed output bits, in column order. -/
abbrev Column := Nat × Nat × Nat

def input (row : List Column) (i : Nat) := decode16 (row.getD i (0, 0, 0)).1
def weight (row : List Column) (i : Nat) := decode16 (row.getD i (0, 0, 0)).2.1
def squareAt (row : List Column) (i : Nat) := input row i * input row i

/-- In squared FP16 units epsilon has denominator 2^(149 - 2*24). -/
def scale : Nat := 2^101

def energy (row : List Column) : Nat :=
  row.foldr (fun c s => (decode16 c.1).natAbs ^ 2 + s) 0

private theorem square (x : Int) : x * x = ((x.natAbs ^ 2 : Nat) : Int) := by
  rw [Nat.pow_two, Int.natAbs_mul_self]

/-- The linear-time fold used in certificates computes the specification's sum. -/
theorem energy_sum (row : List Column) :
    RmsNorm.sumSq row.length (input row) = (energy row : Int) := by
  induction row with
  | nil => rfl
  | cons c rest ih =>
    unfold RmsNorm.sumSq at *
    rw [List.length_cons, Nat.add_comm, sumRange_split]
    have tail : sumRange rest.length (fun j => squareAt (c :: rest) (1 + j)) =
        sumRange rest.length (squareAt rest) := by
      apply sumRange_congr
      intro j _
      rw [Nat.add_comm]
      rfl
    unfold squareAt at tail
    rw [tail, ih]
    simp only [sumRange, Int.zero_add, square, energy, List.foldr_cons, Int.ofNat_add]
    rfl

def denominator (row : List Column) (eps : Nat) : Nat :=
  energy row * scale + row.length * (decode32 eps).toNat

theorem denominator_eq (row : List Column) {eps : Nat} (he : 0 < decode32 eps) :
    RmsNorm.denominator row.length (input row) (decode32 eps) scale =
      (denominator row eps : Int) := by
  rw [RmsNorm.denominator, energy_sum, denominator, Int.ofNat_add,
      Int.ofNat_mul, Int.ofNat_mul, Int.toNat_of_nonneg (by omega)]
  ac_rfl

def relativeDivisor : Nat := 2^9

/-- For u = |observed| and z² = num / den, these compare
    (u − 1)₊ q ≤ (q + 1) z and (q − 1) z ≤ (u + 1) q.
    One absolute unit here is 2⁻²⁴. Zero can result from rounding. -/
def within (c : Column) (num den : Nat) : Bool :=
  let y := decode16 c.2.2
  let q := relativeDivisor
  finite16 c.1 && finite16 c.2.1 && finite16 c.2.2 &&
    (y == 0 || y * (decode16 c.1 * decode16 c.2.1) > 0) &&
    Nat.ble (((y.natAbs - 1) * q)^2 * den) ((q + 1)^2 * num) &&
    Nat.ble ((q - 1)^2 * num) (((y.natAbs + 1) * q)^2 * den)

def outputOK (n d : Nat) (c : Column) : Bool :=
  within c (n * scale * (decode16 c.1 * decode16 c.2.1).natAbs ^ 2) d

def Matches (row : List Column) (eps : Nat) : Prop :=
  let d := RmsNorm.denominator row.length (input row) (decode32 eps) scale
  0 < row.length ∧ finite32 eps ∧ 0 < decode32 eps ∧ 0 < d ∧
  ∀ i < row.length, within (row.getD i (0, 0, 0))
    (RmsNorm.numerator row.length (input row) (weight row) scale i).toNat d.toNat

private theorem numerator_eq (row : List Column) (i : Nat) :
    (RmsNorm.numerator row.length (input row) (weight row) scale i).toNat =
      row.length * scale * (input row i * weight row i).natAbs ^ 2 := by
  rw [RmsNorm.numerator, Int.mul_assoc, Int.mul_comm (weight row i), square,
      ← Int.ofNat_mul, ← Int.ofNat_mul, Int.toNat_ofNat]

theorem matches_iff (row : List Column) {eps : Nat} (hn : 0 < row.length)
    (hf : finite32 eps) (he : 0 < decode32 eps) :
    Matches row eps ↔ row.all (outputOK row.length (denominator row eps)) := by
  have pos := RmsNorm.denominator_pos (input row) hn he (by decide : (0 : Int) < scale)
  simp only [Matches, hn, hf, he, pos, true_and]
  simp only [denominator_eq row he, Int.toNat_ofNat, numerator_eq, List.all_eq_true]
  constructor
  · intro h c hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    simpa only [input, weight, List.getD, List.getElem?_eq_getElem hi, Option.getD_some,
      outputOK] using h i hi
  · intro h i hi
    have mem : row.getD i (0, 0, 0) ∈ row := by
      simp [List.getD, hi]
    exact h _ mem

end VerInf.Spec.RmsRow
