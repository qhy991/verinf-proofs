import VerInf.Numeric.Binary
import VerInf.Backend.Contract

/-! Shared mathematical specification for GEMM (Matrix Multiplication) in `VerInf.Spec`.

Provides pure Lean 4.19 core theorems (`0 sorry`, `0 native_decide`, standard
axioms only) for exact matrix contraction, Split-K / K-tiling associativity,
bilinearity, transposition identity, refutations for contraction-axis/truncation
defects, and direct instantiation of the unmodified
`VerInf.Backend.Contract.EndToEndLaunch` contract. -/

namespace VerInf.Spec.Gemm

/-- Exact signed-integer inner product `∑_{k < K} a(k) * b(k)`. -/
def dotProd : Nat → (Nat → Int) → (Nat → Int) → Int
  | 0, _, _ => 0
  | k + 1, a, b => dotProd k a b + a k * b k

/-- Exact matrix multiplication entry `(A · B)(i, j) = ∑_{k < K} A(i, k) * B(k, j)`. -/
def matmul (K : Nat) (A B : Nat → Nat → Int) (i j : Nat) : Int :=
  dotProd K (fun k => A i k) (fun k => B k j)

/-- Matrix transpose `Mᵀ(i, j) = M(j, i)`. -/
def transpose (M : Nat → Nat → Int) (i j : Nat) : Int :=
  M j i

theorem dotProd_zero (a b : Nat → Int) : dotProd 0 a b = 0 := rfl

theorem dotProd_congr {K : Nat} {a1 a2 b1 b2 : Nat → Int}
    (ha : ∀ k < K, a1 k = a2 k) (hb : ∀ k < K, b1 k = b2 k) :
    dotProd K a1 b1 = dotProd K a2 b2 := by
  induction K with
  | zero => rfl
  | succ m ih =>
    simp only [dotProd]
    rw [ih (fun k hk => ha k (Nat.lt_succ_of_lt hk)) (fun k hk => hb k (Nat.lt_succ_of_lt hk)),
      ha m (Nat.lt_succ_self m), hb m (Nat.lt_succ_self m)]

/-- Exact Split-K / K-tiling associativity for inner products:
splitting contraction axis `k1 + k2` into two K-tiles and summing partial
accumulators equals single-pass exact contraction. -/
theorem dotProd_add_split (k1 k2 : Nat) (a b : Nat → Int) :
    dotProd (k1 + k2) a b =
      dotProd k1 a b + dotProd k2 (fun k => a (k1 + k)) (fun k => b (k1 + k)) := by
  induction k2 with
  | zero => simp [dotProd]
  | succ m ih =>
    rw [Nat.add_succ]
    simp only [dotProd]
    rw [ih, Int.add_assoc]

/-- Exact Split-K / K-tiling associativity at the matrix level. -/
theorem matmul_split_k (k1 k2 : Nat) (A B : Nat → Nat → Int) (i j : Nat) :
    matmul (k1 + k2) A B i j =
      matmul k1 A B i j +
        matmul k2 (fun r k => A r (k1 + k)) (fun k c => B (k1 + k) c) i j :=
  dotProd_add_split k1 k2 (fun k => A i k) (fun k => B k j)

theorem dotProd_comm (K : Nat) (a b : Nat → Int) :
    dotProd K a b = dotProd K b a := by
  induction K with
  | zero => rfl
  | succ m ih =>
    simp only [dotProd, ih, Int.mul_comm]

theorem dotProd_scale_left (K : Nat) (c : Int) (a b : Nat → Int) :
    dotProd K (fun k => c * a k) b = c * dotProd K a b := by
  induction K with
  | zero => simp [dotProd]
  | succ m ih =>
    simp only [dotProd, ih, Int.mul_add, Int.mul_assoc]

theorem dotProd_scale_right (K : Nat) (c : Int) (a b : Nat → Int) :
    dotProd K a (fun k => c * b k) = c * dotProd K a b := by
  rw [dotProd_comm, dotProd_scale_left, dotProd_comm]

theorem dotProd_add_left (K : Nat) (a1 a2 b : Nat → Int) :
    dotProd K (fun k => a1 k + a2 k) b = dotProd K a1 b + dotProd K a2 b := by
  induction K with
  | zero => simp [dotProd]
  | succ m ih =>
    simp only [dotProd, ih, Int.add_mul]
    omega

theorem dotProd_add_right (K : Nat) (a b1 b2 : Nat → Int) :
    dotProd K a (fun k => b1 k + b2 k) = dotProd K a b1 + dotProd K a b2 := by
  rw [dotProd_comm, dotProd_add_left, dotProd_comm K b1 a, dotProd_comm K b2 a]

/-- Exact GEMM transposition identity: `(Bᵀ · Aᵀ)(j, i) = (A · B)(i, j)`. -/
theorem matmul_transpose (K : Nat) (A B : Nat → Nat → Int) (i j : Nat) :
    matmul K (transpose B) (transpose A) j i = matmul K A B i j := by
  unfold matmul transpose
  exact dotProd_comm K (fun k => B k j) (fun k => A i k)

/-- Exact zero-padding / masked K-tail non-interference:
zeroing padded tail elements `k ≥ K_valid` leaves the contraction identical to `K_valid`. -/
theorem dotProd_padded_tail {K K_valid : Nat} (a b : Nat → Int) (hkv : K_valid ≤ K)
    (hpad : ∀ k, K_valid ≤ k → k < K → a k = 0 ∨ b k = 0) :
    dotProd K a b = dotProd K_valid a b := by
  have hsplit : K = K_valid + (K - K_valid) := by omega
  rw [hsplit, dotProd_add_split]
  have hzero : dotProd (K - K_valid) (fun k => a (K_valid + k)) (fun k => b (K_valid + k)) = 0 := by
    have hstep : ∀ n : Nat,
        (∀ k < n, a (K_valid + k) = 0 ∨ b (K_valid + k) = 0) →
        dotProd n (fun k => a (K_valid + k)) (fun k => b (K_valid + k)) = 0 := by
      intro n hn
      induction n with
      | zero => rfl
      | succ m ih =>
        simp only [dotProd, ih (fun k hk => hn k (Nat.lt_succ_of_lt hk))]
        rcases hn m (Nat.lt_succ_self m) with ha0 | hb0
        · simp [ha0]
        · simp [hb0]
    exact hstep (K - K_valid) (fun k hk => hpad (K_valid + k) (by omega) (by omega))
  rw [hzero, Int.add_zero]

end VerInf.Spec.Gemm

namespace VerInf.Spec.GemmTile

open VerInf.Binary VerInf.Backend.Contract

/-- One observed GEMM output element `(i, j)`:
- `exactVal` is the exact matrix product `matmul K A B i j` in units of `2⁻²⁴` (`decode16` scale).
- `outBits` is the observed IEEE-754 binary16 output word. -/
structure Cell where
  exactVal : Int
  outBits : Nat
  deriving DecidableEq, Repr

def defaultCell : Cell := ⟨0, 0⟩

/-- Relative tolerance divisor `2⁹ = 512` (`|y - exact| <= 2⁻²⁴ + 2⁻⁹ * |exact|`),
matching `RmsRow`, `SoftmaxRow`, and `FlashAttentionRow`. -/
def relativeDivisor : Nat := 2^9

/-- Decidable signed FP16 enclosure against exact matrix product `exactVal`. -/
def within (c : Cell) : Bool :=
  let y := decode16 c.outBits
  let q := relativeDivisor
  finite16 c.outBits &&
    Nat.ble ((y - c.exactVal).natAbs * q) (q + c.exactVal.natAbs)

/-- Row-level specification for finite FP16 GEMM outputs. -/
def Matches (row : List Cell) : Prop :=
  0 < row.length ∧ ∀ j < row.length, within (row.getD j defaultCell) = true

/-- Computable decision equivalence for certificate generation. -/
theorem matches_iff (row : List Cell) (hn : 0 < row.length) :
    Matches row ↔ row.all within = true := by
  simp only [Matches, hn, true_and, List.all_eq_true]
  constructor
  · intro h c hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    simpa only [List.getD, List.getElem?_eq_getElem hj, Option.getD_some] using h j hj
  · intro h j hj
    have mem : row.getD j defaultCell ∈ row := by simp [List.getD, hj]
    exact h _ mem

/-- Per-coordinate rational enclosure for GEMM output `(i, j)`. -/
def Accurate (row : List Cell) (j : Nat) : Prop :=
  let c := row.getD j defaultCell
  let y := decode16 c.outBits
  finite16 c.outBits = true ∧
    (y - c.exactVal).natAbs * relativeDivisor ≤ relativeDivisor + c.exactVal.natAbs

theorem Matches.accurate {row : List Cell} {j : Nat} (h : Matches row)
    (hj : j < row.length) : Accurate row j := by
  have ok := h.2 j hj
  simp only [within, Bool.and_eq_true, Nat.ble_eq] at ok
  exact ok

/-- Any observed cell exceeding the tolerance bound (e.g. contraction-axis transpose
mismatch or truncated K-tile accumulation) refutes `Matches`. -/
theorem wrong_value_refutes {row : List Cell} {j : Nat} (hj : j < row.length)
    (hbad : relativeDivisor + (row.getD j defaultCell).exactVal.natAbs <
      (decode16 (row.getD j defaultCell).outBits - (row.getD j defaultCell).exactVal).natAbs *
        relativeDivisor) :
    ¬ Matches row := by
  intro h
  have hacc := h.accurate hj
  have hle := hacc.2
  omega

/-- A non-finite (NaN / Inf) FP16 GEMM output refutes `Matches`. -/
theorem nonfinite_cell_refutes {row : List Cell} {j : Nat} (hj : j < row.length)
    (hnan : finite16 (row.getD j defaultCell).outBits = false) :
    ¬ Matches row := by
  intro h
  have hacc := h.accurate hj
  have hf := hacc.1
  rw [hnan] at hf
  cases hf

/-- Shared per-coordinate `RowSpec` for `VerInf.Backend.Contract.EndToEndLaunch`. -/
def gemmRowSpec (rows : List (List Cell)) (m n : Nat) : RowSpec m n :=
  fun i _ j _ => Accurate (rows.getD i []) j

/-- Direct instantiation of the unmodified `VerInf.Backend.Contract.EndToEndLaunch`
from row-wise `GemmTile.Matches` proofs. -/
theorem gemm_endToEnd_of_rows
    {rows : List (List Cell)} {m n : Nat}
    (workerOf : Nat → Nat → Nat)
    (hlen : rows.length = m)
    (hwidth : ∀ i (hi : i < rows.length), rows[i].length = n)
    (hmatch : ∀ r ∈ rows, Matches r) :
    EndToEndLaunch m n (canonicalWrites m n workerOf) (gemmRowSpec rows m n) := by
  refine endToEnd_of_canonical workerOf ?_
  intro i hi j hj
  have hi_r : i < rows.length := by omega
  have hget : rows.getD i [] = rows[i] := by simp [List.getD, hi_r]
  have hj_r : j < rows[i].length := by rw [hwidth i hi_r]; exact hj
  unfold gemmRowSpec
  rw [hget]
  exact (hmatch rows[i] (List.getElem_mem hi_r)).accurate hj_r

end VerInf.Spec.GemmTile
