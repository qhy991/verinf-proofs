import VerInf.Numeric.Binary
import VerInf.Spec.Gemm
import VerInf.Spec.Adequacy
import VerInf.Backend.Contract

/-! Zero-Oracle Raw-Bits GEMM Specification, Condition-Number-Aware Cancellation
Stability, Block-Scale Coarsening (EXP-08), and Spec Adequacy in `VerInf.Spec`.

Eliminates the Python floating-point reference oracle from the GEMM TCB:
1. `exactDot48 aRow bCol`: computes the exact integer inner product
   `∑_{k < K} decode16(aRow[k]) * decode16(bCol[k])` directly from raw IEEE-754
   binary16 input words in units of `2⁻⁴⁸` inside Lean's kernel.
2. `withinRaw` / `RawMatches` / `rawGemmRowSpec`: certifies FP16 outputs against
   `exactDot48` with zero external floating-point computation, directly
   instantiating the unmodified `VerInf.Backend.Contract.EndToEndLaunch`.
3. `withinCond`: condition-number-aware (weighted-L1) enclosure that remains
   stable under catastrophic signed cancellation (`|∑ a_k b_k| ≪ ∑ |a_k b_k|`),
   where pure relative tolerances falsely reject valid FP16/BF16 MMA kernels.
4. `blockScale` & `block128_coarsening_inflates_error`: formalizes real MTT S5000
   defect **EXP-08** (`gate32.patch`, `Block32 → Block128` coarsening degrading
   128K GPQA from 179/198 to 173/198), paired with an `Adequacy.challenge`
   witness showing a coarse spec yields `.acceptsFault` while `withinRaw` yields
   `.distinguishes`.

All proofs use standard core axioms only (`0 sorry`, `0 native_decide`). -/

namespace VerInf.Spec.GemmRaw

open VerInf.Binary
open VerInf.Spec.Gemm
open VerInf.Spec.GemmTile
open VerInf.Spec.Adequacy
open VerInf.Backend.Contract

/-- Exact signed inner product directly from raw IEEE-754 binary16 input words,
in exact units of `2⁻⁴⁸` (`decode16` is in units of `2⁻²⁴`). Zero float oracle. -/
def exactDot48 (k : Nat) (aRow bCol : List Nat) : Int :=
  dotProd k (fun idx => decode16 (aRow.getD idx 0)) (fun idx => decode16 (bCol.getD idx 0))

/-- Exact weighted-L1 inner-product magnitude `∑_{idx < k} |a[idx] * b[idx]|`
in units of `2⁻⁴⁸`, capturing the condition numerator for signed cancellation. -/
def dotAbs48 : Nat → List Nat → List Nat → Nat
  | 0, _, _ => 0
  | k + 1, aRow, bCol =>
    dotAbs48 k aRow bCol +
      (decode16 (aRow.getD k 0) * decode16 (bCol.getD k 0)).natAbs

theorem exactDot48_abs_le_dotAbs48 (k : Nat) (aRow bCol : List Nat) :
    (exactDot48 k aRow bCol).natAbs ≤ dotAbs48 k aRow bCol := by
  induction k with
  | zero =>
    simp [exactDot48, dotProd, dotAbs48]
  | succ m ih =>
    simp only [exactDot48, dotProd, dotAbs48]
    have htri := Int.natAbs_add_le
      (dotProd m (fun idx => decode16 (aRow.getD idx 0)) (fun idx => decode16 (bCol.getD idx 0)))
      (decode16 (aRow.getD m 0) * decode16 (bCol.getD m 0))
    have hih : (dotProd m (fun idx => decode16 (aRow.getD idx 0))
        (fun idx => decode16 (bCol.getD idx 0))).natAbs ≤ dotAbs48 m aRow bCol := ih
    omega

/-- One raw-bits GEMM output observation `(aRow, bCol, outBits)` with contraction
dimension `k`: ONLY raw IEEE-754 binary16 words, ZERO precomputed reference value. -/
structure RawCell where
  k : Nat
  aRow : List Nat
  bCol : List Nat
  outBits : Nat
  deriving DecidableEq, Repr

def defaultRawCell : RawCell := ⟨0, [], [], 0⟩

/-- Scale factor bridging `decode16` (`2⁻²⁴` units) to `exactDot48` (`2⁻⁴⁸` units). -/
def fp16To48Scale : Nat := 2^24

/-- All input words and the output word are finite IEEE-754 binary16 numbers. -/
def allFinite16 (c : RawCell) : Bool :=
  c.aRow.length == c.k &&
  c.bCol.length == c.k &&
  c.aRow.all finite16 &&
  c.bCol.all finite16 &&
  finite16 c.outBits

/-- Zero-oracle decidable FP16 enclosure against `exactDot48` in `2⁻⁴⁸` units:
`|y - exact| ≤ 2⁻²⁴ + 2⁻⁹ * |exact|`. -/
def withinRaw (c : RawCell) : Bool :=
  let y48 : Int := decode16 c.outBits * (fp16To48Scale : Int)
  let exact := exactDot48 c.k c.aRow c.bCol
  let q := relativeDivisor
  allFinite16 c &&
    Nat.ble ((y48 - exact).natAbs * q) (fp16To48Scale * q + exact.natAbs)

/-- Condition-number-aware (weighted-L1) enclosure in `2⁻⁴⁸` units:
`|y - exact| ≤ 2⁻²⁴ + 2⁻⁹ * ∑ |a_k * b_k|`.
Monotonically weaker than `withinRaw` (accepts every cell accepted by `withinRaw`)
while remaining stable under signed catastrophic cancellation (`|exact| ≪ dotAbs48`). -/
def withinCond (c : RawCell) : Bool :=
  let y48 : Int := decode16 c.outBits * (fp16To48Scale : Int)
  let exact := exactDot48 c.k c.aRow c.bCol
  let condL1 := dotAbs48 c.k c.aRow c.bCol
  let q := relativeDivisor
  allFinite16 c &&
    Nat.ble ((y48 - exact).natAbs * q) (fp16To48Scale * q + condL1)

/-- Every raw cell passing strict relative enclosure `withinRaw` automatically
passes condition-number-aware enclosure `withinCond`. -/
theorem withinRaw_implies_withinCond (c : RawCell) (h : withinRaw c = true) :
    withinCond c = true := by
  simp only [withinRaw, withinCond, Bool.and_eq_true, Nat.ble_eq] at h ⊢
  refine ⟨h.1, ?_⟩
  have hle := exactDot48_abs_le_dotAbs48 c.k c.aRow c.bCol
  omega

/-- A bit-exact FP16 output (`decode16 outBits * 2^24 = exactDot48`) over finite
inputs always satisfies `withinRaw`. -/
theorem exact_match_implies_withinRaw (c : RawCell)
    (hfin : allFinite16 c = true)
    (hexact : decode16 c.outBits * (fp16To48Scale : Int) = exactDot48 c.k c.aRow c.bCol) :
    withinRaw c = true := by
  simp only [withinRaw, hfin, Bool.true_and, Nat.ble_eq, hexact, Int.sub_self]
  simp

/-- Catastrophic signed cancellation witness (`a = [1.0, 1.0]`, `b = [1.0, -1.0]`,
exact dot product = `0`, `dotAbs48 = 2.0`, perturbed output = `2^-10`):
pure relative `withinRaw` rejects (`|2^-10 - 0| > 2^-24`), whereas
condition-number-aware `withinCond` accepts (`2^-10 ≤ 2^-24 + 2^-9 * 2`). -/
theorem cancellation_separates_raw_and_cond :
    let c : RawCell := ⟨2, [0x3c00, 0x3c00], [0x3c00, 0xbc00], 0x1400⟩
    exactDot48 c.k c.aRow c.bCol = 0 ∧
    withinRaw c = false ∧
    withinCond c = true := by
  decide +kernel

/-- Row-level zero-oracle raw-bits GEMM specification. -/
def RawMatches (row : List RawCell) : Prop :=
  0 < row.length ∧ ∀ j < row.length, withinRaw (row.getD j defaultRawCell) = true

theorem rawMatches_iff (row : List RawCell) (hn : 0 < row.length) :
    RawMatches row ↔ row.all withinRaw = true := by
  simp only [RawMatches, hn, true_and, List.all_eq_true]
  constructor
  · intro h c hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    simpa only [List.getD, List.getElem?_eq_getElem hj, Option.getD_some] using h j hj
  · intro h j hj
    have mem : row.getD j defaultRawCell ∈ row := by simp [List.getD, hj]
    exact h _ mem

/-- Per-coordinate zero-oracle mathematical accuracy predicate over raw FP16 bits. -/
def RawAccurate (row : List RawCell) (j : Nat) : Prop :=
  let c := row.getD j defaultRawCell
  let y48 : Int := decode16 c.outBits * (fp16To48Scale : Int)
  let exact := exactDot48 c.k c.aRow c.bCol
  allFinite16 c = true ∧
    (y48 - exact).natAbs * relativeDivisor ≤ fp16To48Scale * relativeDivisor + exact.natAbs

theorem RawMatches.accurate {row : List RawCell} {j : Nat} (h : RawMatches row)
    (hj : j < row.length) : RawAccurate row j := by
  have ok := h.2 j hj
  simp only [withinRaw, Bool.and_eq_true, Nat.ble_eq] at ok
  exact ok

/-- Shared zero-oracle `RowSpec` for `VerInf.Backend.Contract.EndToEndLaunch`. -/
def rawGemmRowSpec (rows : List (List RawCell)) (m n : Nat) : RowSpec m n :=
  fun i _ j _ => RawAccurate (rows.getD i []) j

/-- Lift ANY `ExactlyOnce` write trace (for example, a decoded MTT S5000 MUSA
LLVM IR GEMM launch) plus row-wise `RawMatches` proofs directly into the
UNMODIFIED `VerInf.Backend.Contract.EndToEndLaunch` — with zero Python oracle! -/
theorem raw_gemm_endToEnd_of_exactlyOnce
    {rows : List (List RawCell)} {m n : Nat} {writes : List OutputWrite}
    (heo : ExactlyOnce m n writes)
    (hcoord : ∀ i (_ : i < m) j (_ : j < n),
      ∃ w ∈ writes, w.row = i ∧ w.col = j ∧ w.addr = i * n + j)
    (hlen : rows.length = m)
    (hwidth : ∀ i (hi : i < rows.length), rows[i].length = n)
    (hmatch : ∀ r ∈ rows, RawMatches r) :
    EndToEndLaunch m n writes (rawGemmRowSpec rows m n) := by
  refine ⟨heo, ?_⟩
  intro i hi j hj
  obtain ⟨w, hw, hr, hc, ha⟩ := hcoord i hi j hj
  have hi_r : i < rows.length := by omega
  have hget : rows.getD i [] = rows[i] := by simp [List.getD, hi_r]
  have hj_r : j < rows[i].length := by rw [hwidth i hi_r]; exact hj
  refine ⟨w, hw, hr, hc, ha, ?_, ?_⟩
  · intro w' hw' haddr
    exact heo.unique_writer hw hw' haddr.symm
  · unfold rawGemmRowSpec
    rw [hget]
    exact (hmatch rows[i] (List.getElem_mem hi_r)).accurate hj_r

/-! ### EXP-08 Formalization: Block-Scale Coarsening (`Block32 → Block128`) & Spec Adequacy -/

/-- Exact max-abs block quantization scale of a weight block (e.g. FP8 E4M3
block scaling factor proportional to `max_i |w_i|`). -/
def blockScale : List Int → Nat
  | [] => 0
  | x :: xs => max x.natAbs (blockScale xs)

theorem blockScale_append (a b : List Int) :
    blockScale (a ++ b) = max (blockScale a) (blockScale b) := by
  induction a with
  | nil => simp [blockScale]
  | cons x xs ih =>
    simp only [List.cons_append, blockScale, ih, Nat.max_assoc]

theorem blockScale_append_ge_left (a b : List Int) :
    blockScale a ≤ blockScale (a ++ b) := by
  rw [blockScale_append]
  exact Nat.le_max_left _ _

theorem blockScale_append_ge_right (a b : List Int) :
    blockScale b ≤ blockScale (a ++ b) := by
  rw [blockScale_append]
  exact Nat.le_max_right _ _

/-- Universal EXP-08 (`gate32.patch`) quantization-granularity theorem:
coarsening four sub-blocks (`b0, b1, b2, b3`, e.g., 4×Block32) into a single
coarsened block (`b0 ++ b1 ++ b2 ++ b3`, e.g., Block128) NEVER decreases the
quantization scale of any sub-block; whenever ANY sibling sub-block has an
outlier exceeding `blockScale b0`, coarsening strictly inflates `b0`'s
quantization step (`blockScale b0 < blockScale (b0 ++ b1 ++ b2 ++ b3)`). -/
theorem block128_coarsening_inflates_error (b0 b1 b2 b3 : List Int)
    (houtlier : blockScale b0 < blockScale b1 ∨
      blockScale b0 < blockScale b2 ∨ blockScale b0 < blockScale b3) :
    blockScale b0 < blockScale (b0 ++ b1 ++ b2 ++ b3) := by
  rw [blockScale_append, blockScale_append, blockScale_append]
  omega

/-- Loose relative check (`tol = 1/32 = 3.125%`, representative of coarse
random-Gaussian `localtest` smoke gates that missed EXP-08). -/
def withinLoose (c : RawCell) : Bool :=
  let y48 : Int := decode16 c.outBits * (fp16To48Scale : Int)
  let exact := exactDot48 c.k c.aRow c.bCol
  allFinite16 c &&
    Nat.ble ((y48 - exact).natAbs * 32) (fp16To48Scale * 32 + exact.natAbs)

/-- Spec Adequacy witness for EXP-08 (`Block32` exact vs `Block128` coarsening
drift of ~1.56% on a `1.0 * 1.0 = 1.0` product -> `0x3c40 = 1.0625` vs `0x3c10 = 1.015625`):
- `withinLoose` (`1/32`) yields `Adequacy.Verdict.acceptsFault` (rubber-stamp spec!).
- `withinRaw` (`1/512`) yields `Adequacy.Verdict.distinguishes` (catches the drift!). -/
theorem exp08_adequacy_loose_vs_tight :
    let good : RawCell := ⟨1, [0x3c00], [0x3c00], 0x3c00⟩ -- exact 1.0
    let coarsenedFault : RawCell := ⟨1, [0x3c00], [0x3c00], 0x3c10⟩ -- 1.015625 (~1.56% drift)
    challenge withinLoose good coarsenedFault = Verdict.acceptsFault ∧
    challenge withinRaw good coarsenedFault = Verdict.distinguishes := by
  decide +kernel

end VerInf.Spec.GemmRaw
