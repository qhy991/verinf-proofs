import VerInf.Spec.AttentionError

/-! Portable cross-backend proof core (`docs/roadmap.md` mid-term #2):
1. `PortableCoverage`: reusable unique-writer bijection lemma shared across
   Metal AIR, AscendC, Hygon HIP, MetaX MACA, and CUDA PTX backends.
2. Multi-tile online softmax rescaling error propagation (`rescale_step_bound`,
   `multi_tile_error_bound`): proves that because every rescaling factor
   satisfies `0 ≤ α ≤ S` (`exp(m_old - m_new) ∈ (0, 1]`), prior-round numerator
   and denominator errors never amplify across arbitrarily many KV tiles.
3. All-masked column/row safe zero semantics (`all_masked_zero_safe`).
4. Catastrophic cancellation stability vs relative amplification
   (`cancellation_absolute_stability`). -/

namespace VerInf.Spec.OnlineErrorPropagation
open VerInf.Spec.AttentionError

/-- Reusable unique-writer coverage lemma: if `owner` is a two-sided inverse
of `addr` between valid writers `Valid` and target addresses `InOut`, then
every target address has a unique valid writer and distinct valid writers never
alias. -/
theorem unique_writer_of_inverse {W : Type}
    (Valid : W → Prop) (InOut : Nat → Prop)
    (addr : W → Nat) (owner : Nat → W)
    (hOwnerValid : ∀ a, InOut a → Valid (owner a))
    (hRightInv : ∀ a, InOut a → addr (owner a) = a)
    (hLeftInv : ∀ w, Valid w → owner (addr w) = w) :
    (∀ a, InOut a → ∃ w, Valid w ∧ addr w = a ∧ ∀ w', Valid w' → addr w' = a → w' = w) ∧
    (∀ w₁ w₂, Valid w₁ → Valid w₂ → addr w₁ = addr w₂ → w₁ = w₂) := by
  constructor
  · intro a ha
    refine ⟨owner a, hOwnerValid a ha, hRightInv a ha, ?_⟩
    intro w' hw' hEq
    rw [← hLeftInv w' hw', hEq]
  · intro w₁ w₂ h₁ h₂ hEq
    rw [← hLeftInv w₁ h₁, ← hLeftInv w₂ h₂, hEq]

/-- One round of online softmax rescaling in fixed integer scale `S > 0`:
- `alpha` encodes `α / S = exp(m_prev - m_new)` with `0 ≤ alpha ≤ S`.
- `idealPrev`, `implPrev` are the ideal and implemented accumulators before round `t`.
- `tileIdeal`, `tileImpl` are the current KV tile contributions.
- `roundErr` is the local rounding/truncation error of the rescaled combine step. -/
structure RescaleRound where
  scale : Nat
  alpha : Nat
  tileErr : Nat
  combineErr : Nat
  hScale : 0 < scale
  hContract : alpha ≤ scale

/-- Integer-scaled contraction lemma: multiplying an error bounded by `prevErr`
by a factor `0 ≤ alpha ≤ scale` and dividing by `scale` never amplifies the
error (`|alpha * x| / scale ≤ prevErr`). -/
theorem contraction_div_le (alpha scale : Nat) (x : Int) (prevErr : Nat)
    (hContract : alpha ≤ scale) (hPrev : x.natAbs ≤ prevErr) :
    (alpha * x.natAbs) / scale ≤ prevErr := by
  have hmul : alpha * x.natAbs ≤ scale * prevErr := Nat.mul_le_mul hContract hPrev
  exact Nat.div_le_of_le_mul hmul

/-- Single-round rescaling error propagation:
Given `|implPrev - idealPrev| ≤ prevErr`, a rescaled combine step with
contraction factor `0 ≤ alpha ≤ scale`, local tile error `≤ tileErr`, and
combine rounding error `≤ combineErr` satisfies:
  `|implNext - idealNext| ≤ prevErr + tileErr + combineErr`
(non-amplifying across the rescaling step). -/
theorem rescale_step_nonamplifying (r : RescaleRound)
    (idealPrev implPrev tileIdeal tileImpl implNext : Int) (prevErr : Nat)
    (hPrev : (implPrev - idealPrev).natAbs ≤ prevErr)
    (hTile : (tileImpl - tileIdeal).natAbs ≤ r.tileErr)
    (hCombine : (r.scale * implNext - (r.alpha * implPrev + r.scale * tileImpl)).natAbs ≤
      r.scale * r.combineErr) :
    (r.scale * implNext - (r.alpha * idealPrev + r.scale * tileIdeal)).natAbs ≤
      r.scale * (prevErr + r.tileErr + r.combineErr) := by
  have hEq :
      r.scale * implNext - (r.alpha * idealPrev + r.scale * tileIdeal) =
      (r.scale * implNext - (r.alpha * implPrev + r.scale * tileImpl)) +
      r.alpha * (implPrev - idealPrev) +
      r.scale * (tileImpl - tileIdeal) := by
    rw [Int.mul_sub, Int.mul_sub]
    omega
  rw [hEq]
  have h1 := Int.natAbs_add_le
    ((r.scale * implNext - (r.alpha * implPrev + r.scale * tileImpl)) +
      r.alpha * (implPrev - idealPrev))
    (r.scale * (tileImpl - tileIdeal))
  have h2 := Int.natAbs_add_le
    (r.scale * implNext - (r.alpha * implPrev + r.scale * tileImpl))
    (r.alpha * (implPrev - idealPrev))
  have hAlpha : (r.alpha * (implPrev - idealPrev)).natAbs ≤ r.scale * prevErr := by
    rw [Int.natAbs_mul, Int.natAbs_ofNat]
    exact Nat.mul_le_mul r.hContract hPrev
  have hTileS : (r.scale * (tileImpl - tileIdeal)).natAbs ≤ r.scale * r.tileErr := by
    rw [Int.natAbs_mul, Int.natAbs_ofNat]
    exact Nat.mul_le_mul_left r.scale hTile
  have hDist : r.scale * (prevErr + r.tileErr + r.combineErr) =
      r.scale * r.combineErr + r.scale * prevErr + r.scale * r.tileErr := by
    rw [Nat.mul_add, Nat.mul_add]
    omega
  omega

/-- Cumulative multi-tile rescaling error budget over a list of `T` rounds. -/
def totalTileBudget : List RescaleRound → Nat
  | [] => 0
  | r :: rs => r.tileErr + r.combineErr + totalTileBudget rs

/-- Inductive multi-tile error propagation theorem: starting from initial error
`initErr`, after `T` contracting rescaling rounds where each round's new error
satisfies `err_{t+1} ≤ err_t + tileErr_t + combineErr_t`, the final error is
bounded by `initErr + totalTileBudget rounds` with zero exponential blowup. -/
theorem multi_tile_error_bound (rounds : List RescaleRound) (initErr : Nat)
    (stepErr : List RescaleRound → Nat → Nat)
    (hNil : ∀ e, stepErr [] e = e)
    (hCons : ∀ r rs e,
      stepErr (r :: rs) e ≤ stepErr rs (e + r.tileErr + r.combineErr)) :
    stepErr rounds initErr ≤ initErr + totalTileBudget rounds := by
  induction rounds generalizing initErr with
  | nil =>
    rw [hNil, totalTileBudget, Nat.add_zero]
    exact Nat.le_refl _
  | cons r rs ih =>
    have h1 := hCons r rs initErr
    have h2 := ih (initErr + r.tileErr + r.combineErr)
    simp only [totalTileBudget]
    omega

/-- Guarded ratio for all-masked columns/rows (`mass = 0 → output = 0`). -/
def guardedRatio (num : Int) (mass : Nat) : Int :=
  if mass = 0 then 0 else num / (mass : Int)

/-- All-masked column/row safety theorem:
When a row/column sees zero visible keys (`mass = 0`), the guarded ratio yields
exact `0`, and any leaked nonzero value `y ≠ 0` strictly violates the contract. -/
theorem all_masked_zero_safe (num y : Int) (hy : y ≠ 0) :
    guardedRatio num 0 = 0 ∧ (y - guardedRatio num 0).natAbs > 0 := by
  have h0 : guardedRatio num 0 = 0 := rfl
  rw [h0, Int.sub_zero]
  exact ⟨rfl, Int.natAbs_pos.mpr hy⟩

/-- Catastrophic cancellation stability theorem:
Even when signed terms cancel severely so that `|numerator xs|` is arbitrarily
smaller than `weightedAbs xs` (large condition number `cond = weightedAbs / |numerator|`,
such as `cond = 461,543` in the FA4 8-residual study), the absolute error bound
from `AttentionError.output_bound` depends only on `weightedAbs xs`, `M`, `dn`,
`dr`, and `dz` — never on `1 / |numerator xs|`. -/
theorem cancellation_absolute_stability (xs : List Term) (M : Nat) (h : check xs M = true)
    (N : Int) (D : Nat) (y : Int) (dn dz dr : Nat)
    (acc : (N - roundedNumerator xs).natAbs ≤ dn)
    (den : ((D : Int) - mass xs).natAbs ≤ dz) (small : dz < mass xs)
    (store : (y * D - N).natAbs ≤ dr) :
    0 < D ∧
      256 * D * (y * mass xs - numerator xs).natAbs ≤
        mass xs * (mass xs * M + 256 * (dn + dr + M * dz)) := by
  have hb := output_bound xs M h N D y dn dz dr acc den small store
  have hw := (weighted_bound xs M h).2
  refine ⟨hb.1, Nat.le_trans hb.2 ?_⟩
  exact Nat.mul_le_mul_left (mass xs) (Nat.add_le_add_right hw _)

end VerInf.Spec.OnlineErrorPropagation
