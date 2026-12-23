import VerInf.Numeric.Binary
import VerInf.Sums

/-! Shared mathematical specification for Row Softmax in `VerInf.Spec`.

Complements `VerInf.Spec.RmsNorm` / `VerInf.Spec.RmsRow` so that Stage 3
cross-operator generalization has multiple machine-checked operator specs
connecting to `VerInf.Backend.Contract.EndToEndLaunch`.

Model:
- Given nonnegative scaled-integer unnormalized weights `w : Nat → Nat` (e.g.,
  exact fixed-point encodings of `exp(x_i - m)`), the exact normalization mass
  is `mass n w = ∑_{i < n} w i`, and the exact probability at column `i` is
  the rational ratio `w i / mass n w`.
- All theorems use standard core axioms only (`0 sorry`, `0 native_decide`). -/

namespace VerInf.Spec.Softmax

/-- Exact natural-number sum `∑_{i < n} f i`. -/
def sumNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

/-- Row normalization mass `∑_{i < n} w i`. -/
def mass (n : Nat) (w : Nat → Nat) : Nat :=
  sumNat n w

theorem sumNat_congr {n : Nat} {f g : Nat → Nat}
    (h : ∀ i < n, f i = g i) : sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumNat]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

theorem sumNat_scale (n c : Nat) (w : Nat → Nat) :
    sumNat n (fun i => c * w i) = c * sumNat n w := by
  induction n with
  | zero => simp [sumNat]
  | succ m ih =>
    simp only [sumNat, ih, Nat.mul_add]

theorem le_sumNat {n i : Nat} (w : Nat → Nat) (hi : i < n) :
    w i ≤ sumNat n w := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumNat]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact Nat.le_trans (ih hlt) (Nat.le_add_right _ _)
    · exact Nat.le_add_left _ _

/-- Positive weight at any index implies strictly positive row mass. -/
theorem mass_pos_of_pos {n i : Nat} (w : Nat → Nat) (hi : i < n) (hw : 0 < w i) :
    0 < mass n w :=
  Nat.lt_of_lt_of_le hw (le_sumNat w hi)

/-- Exact probability conservation: the sum of probability numerators equals the
common denominator `mass n w` (i.e. `∑_i (w_i / mass) = 1`). -/
theorem prob_sum_eq_mass (n : Nat) (w : Nat → Nat) :
    sumNat n w = mass n w := rfl

/-- Every probability lies in `[0, 1]`: `w i ≤ mass n w`. -/
theorem prob_le_one {n i : Nat} (w : Nat → Nat) (hi : i < n) :
    w i ≤ mass n w :=
  le_sumNat w hi

/-- Log-space shift invariance (`exp(x_i + s) = c * exp(x_i)` with `c > 0`):
scaling every weight by `c` scales the mass by `c` and preserves exact ratios. -/
theorem mass_scale (n c : Nat) (w : Nat → Nat) :
    mass n (fun i => c * w i) = c * mass n w :=
  sumNat_scale n c w

theorem shift_invariance_ratio (n c i : Nat) (w : Nat → Nat) :
    w i * mass n (fun j => c * w j) = (c * w i) * mass n w := by
  rw [mass_scale]
  ac_rfl

/-- Order preservation (monotonicity): `w i ≤ w j → p_i ≤ p_j`. -/
theorem order_preserving {n i j : Nat} (w : Nat → Nat) (h : w i ≤ w j) :
    w i * mass n w ≤ w j * mass n w :=
  Nat.mul_le_mul_right (mass n w) h

end VerInf.Spec.Softmax

namespace VerInf.Spec.SoftmaxRow

open VerInf.Binary VerInf.Spec.Softmax

/-- One observed Softmax column: `(unnormalizedWeight, observedFp16Bits)`.
`unnormalizedWeight` is an exact nonnegative integer numerator in shared row units. -/
abbrev Column := Nat × Nat

def weightAt (row : List Column) (i : Nat) : Nat :=
  (row.getD i (0, 0)).1

def listMass (row : List Column) : Nat :=
  row.foldr (fun c acc => c.1 + acc) 0

private theorem sumNat_cons (c : Column) (rest : List Column) :
    sumNat (c :: rest).length (weightAt (c :: rest)) =
      c.1 + sumNat rest.length (weightAt rest) := by
  have hshift : ∀ n (f : Nat → Nat),
      sumNat (n + 1) f = f 0 + sumNat n (fun i => f (i + 1)) := by
    intro n f
    induction n with
    | zero => simp [sumNat]
    | succ m ih =>
      change sumNat (m + 1) f + f (m + 1) = f 0 + (sumNat m (fun i => f (i + 1)) + f (m + 1))
      rw [ih, Nat.add_assoc]
  rw [List.length_cons, hshift]
  rfl

/-- Linear-time fold matches the specification's `mass`. -/
theorem mass_eq_listMass (row : List Column) :
    mass row.length (weightAt row) = listMass row := by
  unfold mass
  induction row with
  | nil => rfl
  | cons c rest ih =>
    rw [sumNat_cons, ih]
    rfl

/-- Tolerance parameters matching `RmsRow`: absolute unit `2⁻²⁴` (`decode16` unit),
relative divisor `2⁹ = 512` (so `|y - p| <= 2⁻²⁴ + 2⁻⁹ * p`). -/
def unitScale : Nat := 2^24
def relativeDivisor : Nat := 2^9

/-- Decidable per-column tolerance check comparing non-negative FP16 output `y`
against exact probability `w / m`:
  `(y - 1) * q * m <= (q + 1) * unitScale * w` and
  `(q - 1) * unitScale * w <= (y + 1) * q * m`. -/
def within (c : Column) (m : Nat) : Bool :=
  let y := decode16 c.2
  let q := relativeDivisor
  finite16 c.2 && (0 ≤ y) &&
    Nat.ble ((y.natAbs - 1) * q * m) ((q + 1) * unitScale * c.1) &&
    Nat.ble ((q - 1) * unitScale * c.1) ((y.natAbs + 1) * q * m)

/-- Row-level logical specification for finite FP16 Softmax outputs. -/
def Matches (row : List Column) : Prop :=
  let m := mass row.length (weightAt row)
  0 < row.length ∧ 0 < m ∧ ∀ i < row.length, within (row.getD i (0, 0)) m = true

/-- Computable decision equivalence for certificate generation. -/
theorem matches_iff (row : List Column) (hn : 0 < row.length) (hm : 0 < listMass row) :
    Matches row ↔ row.all (fun c => within c (listMass row)) = true := by
  simp only [Matches, mass_eq_listMass, hn, hm, true_and, List.all_eq_true]
  constructor
  · intro h c hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    simpa only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some] using h i hi
  · intro h i hi
    have mem : row.getD i (0, 0) ∈ row := by simp [List.getD, hi]
    exact h _ mem

/-- Rational enclosure of exact probability `p = unitScale * w / m` in units of `2⁻²⁴`,
mirroring `VerInf.Spec.RmsRow.Accurate` without floating-point division assumptions. -/
def Accurate (row : List Column) (k : Nat) : Prop :=
  let c := row.getD k (0, 0)
  let y := decode16 c.2
  let m := mass row.length (weightAt row)
  finite16 c.2 = true ∧ 0 ≤ y ∧ 0 < m ∧
    (y.natAbs - 1) * relativeDivisor * m ≤ (relativeDivisor + 1) * unitScale * c.1 ∧
    (relativeDivisor - 1) * unitScale * c.1 ≤ (y.natAbs + 1) * relativeDivisor * m

theorem Matches.accurate {row : List Column} {k : Nat} (h : Matches row)
    (hk : k < row.length) : Accurate row k := by
  obtain ⟨_, hm, hall⟩ := h
  have ok := hall k hk
  simp only [within, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hf, hnn⟩, hup⟩, hlo⟩ := ok
  exact ⟨hf, hnn, hm, hup, hlo⟩

/-- Zero normalization mass (e.g. unshifted FP16/FP32 exponential underflow)
refutes `Matches`. -/
theorem zero_mass_refutes {row : List Column} (hz : listMass row = 0) :
    ¬ Matches row := by
  intro h
  have hm := h.2.1
  rw [mass_eq_listMass, hz] at hm
  omega

end VerInf.Spec.SoftmaxRow
