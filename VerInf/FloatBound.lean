/-
Composed specs (`Spec = mathSpec ∘ layoutSpec`) and quantitative error bounds
in Mathlib-free Lean 4 core.

Realizes two mechanisms from `docs/adr/0003-tensorlean-adoption.md`:
- §1.2: Make `Spec = mathSpec ∘ layoutSpec` a typed combinator so the boundary
  between evidence-backed layout maps (`Nd2Nz`, `block_table`, `poolRow`) and
  pure mathematical semantics is explicit and machine-checked.
- §1.5: Quantitative rounding/approximation bounds (`absDiff a b ≤ ε`) over
  scaled integers/fixed-point units (`2^-s` or rational denominators), plus
  margin-stability (`argmax_gap_preserved`) showing when floating-point drift
  cannot flip discrete selections such as DSA Top-K or MoE routing.
-/

import VerInf.Numeric.Binary
import VerInf.Sums

namespace VerInf
namespace FloatBound

/-- Symmetric absolute distance between two exact scaled/integer values. -/
def absDiff (a b : Int) : Nat := (a - b).natAbs

/-- Natural-number error sum across `n` terms (mirroring `sumRange`). -/
def sumErr : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, e => sumErr n e + e n

/-- Uniform error sum equals `n * ε`. -/
theorem sumErr_const (n ε : Nat) : sumErr n (fun _ => ε) = n * ε := by
  induction n with
  | zero => simp [sumErr]
  | succ n ih =>
    simp [sumErr, ih, Nat.succ_mul]

theorem absDiff_self (a : Int) : absDiff a a = 0 := by
  simp [absDiff]

theorem absDiff_symm (a b : Int) : absDiff a b = absDiff b a := by
  unfold absDiff
  omega

theorem absDiff_triangle (a b c : Int) :
    absDiff a c ≤ absDiff a b + absDiff b c := by
  unfold absDiff
  omega

theorem absDiff_add_le (a1 a2 b1 b2 : Int) :
    absDiff (a1 + b1) (a2 + b2) ≤ absDiff a1 a2 + absDiff b1 b2 := by
  unfold absDiff
  omega

/-- Accumulating `n` approximate terms accumulates at most the sum of their
individual error bounds — valid independent of fp rounding vs fp64 ordering when
each step's local error bound is known. -/
theorem absDiff_sumRange_le (n : Nat) (f g : Nat → Int) (ε : Nat → Nat)
    (h : ∀ i, i < n → absDiff (f i) (g i) ≤ ε i) :
    absDiff (sumRange n f) (sumRange n g) ≤ sumErr n ε := by
  induction n with
  | zero => simp [sumRange, sumErr, absDiff]
  | succ n ih =>
    have ihn := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hlast := h n (Nat.lt_succ_self n)
    have hstep := absDiff_add_le (sumRange n f) (sumRange n g) (f n) (g n)
    simp only [sumRange, sumErr]
    omega

/-- Uniform per-element error bound `ε` over `n` elements gives total bound `n * ε`. -/
theorem absDiff_sumRange_const_le (n : Nat) (f g : Nat → Int) (ε : Nat)
    (h : ∀ i, i < n → absDiff (f i) (g i) ≤ ε) :
    absDiff (sumRange n f) (sumRange n g) ≤ n * ε := by
  rw [← sumErr_const n ε]
  exact absDiff_sumRange_le n f g (fun _ => ε) h

/-- Exact scalar multiplication scales error by `|c|`. -/
theorem absDiff_mul_left_le (c a b : Int) :
    absDiff (c * a) (c * b) ≤ c.natAbs * absDiff a b := by
  unfold absDiff
  rw [← Int.mul_sub, Int.natAbs_mul]
  exact Nat.le_refl _

/-- Product perturbation bound: `|a1*b1 - a2*b2| ≤ |a1|*|b1-b2| + |b2|*|a1-a2|`. -/
theorem absDiff_mul_le (a1 a2 b1 b2 : Int) :
    absDiff (a1 * b1) (a2 * b2) ≤
      a1.natAbs * absDiff b1 b2 + b2.natAbs * absDiff a1 a2 := by
  have h1 : absDiff (a1 * b1) (a1 * b2) ≤ a1.natAbs * absDiff b1 b2 :=
    absDiff_mul_left_le a1 b1 b2
  have h2 : absDiff (a1 * b2) (a2 * b2) ≤ b2.natAbs * absDiff a1 a2 := by
    unfold absDiff
    rw [← Int.sub_mul, Int.natAbs_mul, Nat.mul_comm]
    exact Nat.le_refl _
  have htri := absDiff_triangle (a1 * b1) (a1 * b2) (a2 * b2)
  omega

/-- Margin-preservation theorem (explaining when fp32 logits preserve fp64 Top-K
or router ranking): if true score `exactHi` exceeds `exactLo` by more than
`2 * eps`, and approximate scores differ from exact by at most `eps`, then the
strict ranking `approxHi > approxLo` holds identically. -/
theorem order_preserved_under_error (exactHi exactLo approxHi approxLo : Int) (eps : Nat)
    (hhi : absDiff approxHi exactHi ≤ eps)
    (hlo : absDiff approxLo exactLo ≤ eps)
    (hgap : (2 * eps : Int) < exactHi - exactLo) :
    approxLo < approxHi := by
  unfold absDiff at hhi hlo
  omega

/-! ## Explicit `Spec = mathSpec ∘ layoutSpec` combinator (`ADR 0003` §1.2) -/

/-- A kernel spec factored into a hardware-measured layout/gather map
`layoutSpec` followed by a pure mathematical operator `mathSpec`. -/
def composedSpec {Src Logical Dst : Type}
    (layoutSpec : Src → Logical) (mathSpec : Logical → Dst) : Src → Dst :=
  mathSpec ∘ layoutSpec

/-- Whenever an implementation factors through the same `layoutSpec` and its
computational core equals `mathSpec` on every reachable staged value, the whole
pipeline equals `composedSpec layoutSpec mathSpec`. -/
theorem composed_spec_eq {Src Logical Dst : Type}
    (layoutSpec : Src → Logical)
    (implMath mathSpec : Logical → Dst)
    (hmath : ∀ x, implMath x = mathSpec x) :
    (fun s => implMath (layoutSpec s)) = composedSpec layoutSpec mathSpec := by
  funext s
  exact hmath (layoutSpec s)

/-! ## Symmetric Quantize-Dequant Rounding & Per-Channel Scaled MatVec Bounds -/

export VerInf.Binary (roundHalfEvenNat roundHalfEven)

/-- Symmetric quantize-then-dequantize operator `roundHalfEven(x / s) * s`. -/
def quantDequant (x : Int) (s : Nat) : Int :=
  roundHalfEven x s * (s : Int)

theorem roundHalfEvenNat_err (n s : Nat) (hs : 0 < s) :
    absDiff ((roundHalfEvenNat n s * s : Nat) : Int) (n : Int) ≤ s / 2 := by
  have h := (Binary.nearest_even n s hs).1
  simp only [absDiff, roundHalfEvenNat, Nat.ne_of_gt hs, ↓reduceIte]
  omega

/-- Symmetric quantize-dequantize error bound for a positive scale. -/
theorem quantDequantErrBound (x : Int) (s : Nat) (hs : 0 < s) :
    absDiff (quantDequant x s) x ≤ s / 2 := by
  have h := Binary.signed_error x s hs
  unfold absDiff quantDequant
  omega

/-- Per-output-channel scaled mat-vec error bound: combining input quantization error
`|xq[k] - x[k]| ≤ epsX` with bounded weights `|w[k]| ≤ Wmax` and channel scale `wScale`
yields total output error `≤ |wScale| * (D * Wmax * epsX)`. -/
theorem scaledMatVecErrBound (D : Nat) (xq x w : Nat → Int) (wScale : Int)
    (epsX Wmax : Nat)
    (hx : ∀ k, k < D → absDiff (xq k) (x k) ≤ epsX)
    (hw : ∀ k, k < D → (w k).natAbs ≤ Wmax) :
    absDiff (wScale * sumRange D (fun k => xq k * w k))
            (wScale * sumRange D (fun k => x k * w k)) ≤
      wScale.natAbs * (D * (Wmax * epsX)) := by
  have hsum :
      absDiff (sumRange D (fun k => xq k * w k))
              (sumRange D (fun k => x k * w k)) ≤ D * (Wmax * epsX) := by
    refine absDiff_sumRange_const_le D _ _ (Wmax * epsX) ?_
    intro k hk
    have hmul := absDiff_mul_le (xq k) (x k) (w k) (w k)
    rw [absDiff_self (w k), Nat.mul_zero, Nat.zero_add] at hmul
    exact Nat.le_trans hmul (Nat.mul_le_mul (hw k hk) (hx k hk))
  exact Nat.le_trans (absDiff_mul_left_le wScale _ _)
    (Nat.mul_le_mul_left wScale.natAbs hsum)

/-- Combined quantize-dequantize + per-channel scaled mat-vec bound with `epsX = s / 2`. -/
theorem scaledQuantMatVecErrBound (D : Nat) (x w : Nat → Int) (wScale : Int)
    (s Wmax : Nat) (hs : 0 < s)
    (hw : ∀ k, k < D → (w k).natAbs ≤ Wmax) :
    absDiff (wScale * sumRange D (fun k => quantDequant (x k) s * w k))
            (wScale * sumRange D (fun k => x k * w k)) ≤
      wScale.natAbs * (D * (Wmax * (s / 2))) :=
  scaledMatVecErrBound D (fun k => quantDequant (x k) s) x w wScale (s / 2) Wmax
    (fun k _ => quantDequantErrBound (x k) s hs) hw

end FloatBound
end VerInf
