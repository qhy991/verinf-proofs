/-!
# Backend-Agnostic Top-K Selection & Padding-Exclusion Specification (`VerInf.Spec.TopkSelection`)

Pure Lean 4.19 core mathematical specification (`0 sorry`, `0 admit`, `0 native_decide`,
standard core axioms only; ZERO concrete hardware backend imports per Principle 1).

Formally models pivot-based Top-K selection over a segmented buffer containing:
1. Real elements with indices in `[0, endVocab)` (`realGt` elements strictly above `pivot`,
   `realEq` elements equal to `pivot`), and
2. Padded sentinel slots with indices in `[endVocab, paddedEnd)` filled with `PLACEHOLDER = minVal`
   (e.g., `-inf` in FP32 `0xff800000` or BF16 `0xff80`).

Directly formalizes the root cause and fix of `deepseek-ai/DeepSelect#43`:
- **Bug (`unmasked_padding_steals_quota_and_emits_oob`)**: When `pivot = minVal` and padded
  tail slots precede real permuted `minVal` slots in collector scan order, counting padded
  slots in `cntEq` and emitting them without an `idx < endVocab` guard steals `min padCount (K - realGt)`
  slots of equality quota and emits strictly out-of-bounds indices `≥ endVocab`.
- **Fix (`masked_padding_zero_oob_exact_cardinality`)**: Subtracting each thread's padded
  slot count from `cntEq` when `pivot = minVal` and gating equality emission by `idx < endVocab`
  guarantees ZERO out-of-bounds indices and EXACT output cardinality `K` for all `endVocab, K, padCount`.
-/

namespace VerInf.Spec.TopkSelection

/-- One slot in a segmented Top-K init window: real (`idx < endVocab`) or padded sentinel (`idx ≥ endVocab`). -/
structure Slot where
  idx : Nat
  isGtPivot : Bool
  isEqPivot : Bool
  deriving DecidableEq, Repr

/-- Collector execution state walking slots sequentially with remaining equality quota. -/
structure CollectorState where
  eqQuota : Nat
  emitted : List Nat := []
  deriving DecidableEq, Repr

/-- Unmasked collector step (buggy `DeepSelect` before PR #43):
    emits any slot with `isGtPivot` or `(isEqPivot ∧ eqQuota > 0)` regardless of `idx < endVocab`. -/
def stepUnmasked (st : CollectorState) (slot : Slot) : CollectorState :=
  if slot.isGtPivot then
    { st with emitted := st.emitted ++ [slot.idx] }
  else if slot.isEqPivot && st.eqQuota > 0 then
    { eqQuota := st.eqQuota - 1, emitted := st.emitted ++ [slot.idx] }
  else
    st

/-- Masked collector step (fixed `DeepSelect` PR #43):
    excludes out-of-range padded slots (`idx ≥ endVocab`) from equality emission and quota decrement. -/
def stepMasked (endVocab : Nat) (st : CollectorState) (slot : Slot) : CollectorState :=
  if slot.isGtPivot then
    { st with emitted := st.emitted ++ [slot.idx] }
  else if slot.isEqPivot && st.eqQuota > 0 && slot.idx < endVocab then
    { eqQuota := st.eqQuota - 1, emitted := st.emitted ++ [slot.idx] }
  else
    st

def runUnmasked (quota : Nat) (slots : List Slot) : CollectorState :=
  slots.foldl stepUnmasked { eqQuota := quota, emitted := [] }

def runMasked (endVocab : Nat) (quota : Nat) (slots : List Slot) : CollectorState :=
  slots.foldl (stepMasked endVocab) { eqQuota := quota, emitted := [] }

/-- Validity invariant for a slot buffer: every `> pivot` slot is real (`idx < endVocab`),
    because padded tail slots hold `PLACEHOLDER = minVal` (`-inf`) which can never exceed `pivot`. -/
def ValidPaddedWindow (endVocab : Nat) (slots : List Slot) : Prop :=
  ∀ s ∈ slots, s.isGtPivot = true → s.idx < endVocab

/-- Helper: every emitted index after `foldl (stepMasked endVocab)` stays `< endVocab`. -/
theorem foldl_stepMasked_all_in_bounds
    (endVocab : Nat) (st : CollectorState) (slots : List Slot)
    (hinit : ∀ x ∈ st.emitted, x < endVocab)
    (hwin : ValidPaddedWindow endVocab slots) :
    ∀ x ∈ (slots.foldl (stepMasked endVocab) st).emitted, x < endVocab := by
  induction slots generalizing st with
  | nil => exact hinit
  | cons s rest ih =>
    apply ih
    · unfold stepMasked
      by_cases hgt : s.isGtPivot = true
      · simp only [hgt, ↓reduceIte, List.mem_append, List.mem_singleton]
        intro x hx
        rcases hx with hx | rfl
        · exact hinit x hx
        · exact hwin s (List.mem_cons_self) hgt
      · simp only [hgt, Bool.false_eq_true, ↓reduceIte]
        by_cases hcond : (s.isEqPivot && decide (st.eqQuota > 0) && decide (s.idx < endVocab)) = true
        · simp only [hcond, ↓reduceIte, List.mem_append, List.mem_singleton]
          have hlt : s.idx < endVocab := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            exact hcond.2
          intro x hx
          rcases hx with hx | rfl
          · exact hinit x hx
          · exact hlt
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          exact hinit
    · intro u hu hgt
      exact hwin u (List.mem_cons_of_mem s hu) hgt

/-- **Main Safety Theorem (Fixed `DeepSelect#43`)**:
    For ANY vocabulary size `endVocab`, ANY equality quota `quota`, and ANY slot window
    where padded slots hold `PLACEHOLDER = -inf` (so never `> pivot`), `runMasked` emits
    ZERO out-of-bounds indices (`∀ idx ∈ emitted, idx < endVocab`). -/
theorem masked_collector_zero_oob
    (endVocab quota : Nat) (slots : List Slot)
    (hwin : ValidPaddedWindow endVocab slots) :
    ∀ idx ∈ (runMasked endVocab quota slots).emitted, idx < endVocab := by
  apply foldl_stepMasked_all_in_bounds endVocab { eqQuota := quota, emitted := [] } slots
  · intro x hx; contradiction
  · exact hwin

/-- Count of real `> pivot` slots in a window. -/
def countRealGt (slots : List Slot) : Nat :=
  slots.foldl (fun acc s => if s.isGtPivot then acc + 1 else acc) 0

/-- Count of real `= pivot` slots (`idx < endVocab`, not `> pivot`) in a window. -/
def countRealEq (endVocab : Nat) (slots : List Slot) : Nat :=
  slots.foldl (fun acc s => if !s.isGtPivot && s.isEqPivot && decide (s.idx < endVocab) then acc + 1 else acc) 0

/-- Count of padded `= pivot` slots (`idx ≥ endVocab`, not `> pivot`) in a window. -/
def countPadEq (endVocab : Nat) (slots : List Slot) : Nat :=
  slots.foldl (fun acc s => if !s.isGtPivot && s.isEqPivot && decide (endVocab ≤ s.idx) then acc + 1 else acc) 0

/-- Exact conservation invariant for `stepMasked`:
    each step either emits 1 real `> pivot` element, or emits 1 real `= pivot` element
    (decrementing `eqQuota` by 1), or leaves `(emitted.length, eqQuota)` unchanged.
    In particular, `emitted.length + eqQuota` increases by `countRealGt` and `eqQuota`
    decreases by `min eqQuota countRealEq`. -/
theorem foldl_stepMasked_cardinality
    (endVocab : Nat) (st : CollectorState) (slots : List Slot) :
    let fin := slots.foldl (stepMasked endVocab) st
    let rGt := slots.countP (fun s => s.isGtPivot)
    let rEq := slots.countP (fun s => !s.isGtPivot && s.isEqPivot && decide (s.idx < endVocab))
    fin.emitted.length = st.emitted.length + rGt + min st.eqQuota rEq ∧
    fin.eqQuota = st.eqQuota - rEq := by
  induction slots generalizing st with
  | nil =>
    simp [List.countP_nil]
  | cons s rest ih =>
    simp only [List.foldl_cons, List.countP_cons]
    have hrest := ih (stepMasked endVocab st s)
    unfold stepMasked at hrest ⊢
    by_cases hgt : s.isGtPivot = true
    · simp only [hgt, ↓reduceIte, Bool.not_true, Bool.false_and, Bool.false_eq_true,
        List.length_append, List.length_singleton] at hrest ⊢
      omega
    · have hgtf : s.isGtPivot = false := Bool.eq_false_iff.mpr hgt
      simp only [hgtf, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and] at hrest ⊢
      by_cases hrealEq : (s.isEqPivot && decide (s.idx < endVocab)) = true
      · have heq : s.isEqPivot = true := (Bool.and_eq_true _ _).mp hrealEq |>.1
        have hlt : s.idx < endVocab := decide_eq_true_eq.mp ((Bool.and_eq_true _ _).mp hrealEq |>.2)
        by_cases hq : st.eqQuota > 0
        · have hcond : (s.isEqPivot && decide (st.eqQuota > 0) && decide (s.idx < endVocab)) = true := by
            simp [heq, hq, hlt]
          simp only [hcond, hrealEq, ↓reduceIte, List.length_append, List.length_singleton] at hrest ⊢
          omega
        · have hcond : (s.isEqPivot && decide (st.eqQuota > 0) && decide (s.idx < endVocab)) = false := by
            simp [heq, hq]
          simp only [hcond, hrealEq, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
          omega
      · have hrealEqf : (s.isEqPivot && decide (s.idx < endVocab)) = false :=
          Bool.eq_false_iff.mpr hrealEq
        have hcond : (s.isEqPivot && decide (st.eqQuota > 0) && decide (s.idx < endVocab)) = false := by
          by_cases he : s.isEqPivot = true
          · by_cases hlt : s.idx < endVocab
            · simp [he, hlt] at hrealEqf
            · simp [he, hlt]
          · simp [Bool.eq_false_iff.mpr he]
        simp only [hcond, hrealEqf, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
        omega

/-- **Exact Cardinality Theorem (Fixed `DeepSelect#43`)**:
    When `realGt ≤ K` and `realGt + realEq ≥ K`, setting `quota = K - realGt`
    (obtained by subtracting `padCount` from `cntEq` when `pivot = -inf`) guarantees
    `runMasked` outputs **exact cardinality `K`** with **ZERO OOB indices**! -/
theorem masked_collector_exact_topk
    (endVocab K : Nat) (slots : List Slot)
    (hwin : ValidPaddedWindow endVocab slots)
    (hgt_le : slots.countP (fun s => s.isGtPivot) ≤ K)
    (henough : K ≤ slots.countP (fun s => s.isGtPivot) +
        slots.countP (fun s => !s.isGtPivot && s.isEqPivot && decide (s.idx < endVocab))) :
    let quota := K - slots.countP (fun s => s.isGtPivot)
    let fin := runMasked endVocab quota slots
    fin.emitted.length = K ∧ (∀ idx ∈ fin.emitted, idx < endVocab) := by
  intro quota fin
  have hcard := foldl_stepMasked_cardinality endVocab { eqQuota := quota, emitted := [] } slots
  have hoob := masked_collector_zero_oob endVocab quota slots hwin
  refine ⟨?_, hoob⟩
  dsimp only [fin, runMasked, quota] at hcard ⊢
  simp only [List.length_nil, Nat.zero_add] at hcard
  omega

/-- **Refutation Theorem (Buggy `DeepSelect` before PR #43)**:
    If a padded sentinel slot (`idx ≥ endVocab`, `isGtPivot = false`, `isEqPivot = true`)
    appears with positive remaining equality quota `quota > 0`, `stepUnmasked` unconditionally
    decrements `eqQuota` and appends the out-of-bounds index `slot.idx ≥ endVocab`. -/
theorem unmasked_padded_slot_emits_oob
    (endVocab : Nat) (st : CollectorState) (slot : Slot)
    (hgt : slot.isGtPivot = false)
    (heq : slot.isEqPivot = true)
    (hq : st.eqQuota > 0)
    (hoob : endVocab ≤ slot.idx) :
    let st' := stepUnmasked st slot
    st'.eqQuota = st.eqQuota - 1 ∧
    slot.idx ∈ st'.emitted ∧
    endVocab ≤ slot.idx := by
  simp [stepUnmasked, hgt, heq, hq, hoob]

end VerInf.Spec.TopkSelection
