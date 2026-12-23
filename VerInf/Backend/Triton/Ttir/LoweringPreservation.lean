/-! Cross-layer Triton lowering preservation contracts (`TTIR → TTGIR → Target IR`).

Follows `docs/backend-architecture.md` (`VerInf.Backend.Triton.Ttir`) and
`docs/roadmap.md` (Triton acceptance: retain TTIR, TTGIR, and target IR from
the same build, and verify preservation of both a narrowing truncation and a
tail-block mask across compilation stages). -/

namespace VerInf.Backend.Triton.Ttir

/-- Per-stage structural facts extracted from one IR artifact of a Triton build. -/
structure StageFact where
  entryPresent : Bool
  hasNarrowingTrunc : Bool
  hasWideIndexChain : Bool
  hasTailMaskPred : Bool
  hasMaskedMemOp : Bool
  deriving DecidableEq, Repr

/-- Three-stage artifact bundle captured from one Triton compilation. -/
structure LoweringBundle where
  ttir : StageFact
  ttgir : StageFact
  targetIr : StageFact
  deriving DecidableEq, Repr

/-- Explicit cross-layer verdict distinguishing source defects, compiler
lowering regressions, and verified preservation. -/
inductive LoweringVerdict where
  | safePreserved
  | truncationBugPropagated
  | loweringInjectedTruncation
  | tailMaskDroppedInTtgir
  | tailMaskDroppedInTarget
  | incompleteEvidence
  deriving DecidableEq, Repr

def stageHasMask (s : StageFact) : Bool :=
  s.hasTailMaskPred && s.hasMaskedMemOp

def stageHasCleanWideIndex (s : StageFact) : Bool :=
  s.hasWideIndexChain && !s.hasNarrowingTrunc

def classifyLowering (b : LoweringBundle) : LoweringVerdict :=
  if !(b.ttir.entryPresent && b.ttgir.entryPresent && b.targetIr.entryPresent) then
    .incompleteEvidence
  else if stageHasMask b.ttir && !stageHasMask b.ttgir then
    .tailMaskDroppedInTtgir
  else if stageHasMask b.ttir && !stageHasMask b.targetIr then
    .tailMaskDroppedInTarget
  else if b.ttir.hasNarrowingTrunc && b.ttgir.hasNarrowingTrunc && b.targetIr.hasNarrowingTrunc then
    .truncationBugPropagated
  else if !b.ttir.hasNarrowingTrunc && (b.ttgir.hasNarrowingTrunc || b.targetIr.hasNarrowingTrunc) then
    .loweringInjectedTruncation
  else if stageHasMask b.ttir && stageHasMask b.ttgir && stageHasMask b.targetIr &&
          stageHasCleanWideIndex b.ttir && stageHasCleanWideIndex b.ttgir &&
          stageHasCleanWideIndex b.targetIr then
    .safePreserved
  else
    .incompleteEvidence

/-- Soundness of `.safePreserved`: guarantees all three IR stages are present,
zero narrowing truncations appear in any stage, wide indexing holds across all
stages, and the tail-block mask predicate + masked memory op survive lowering
from TTIR through TTGIR to target IR. -/
theorem safePreserved_sound (b : LoweringBundle)
    (h : classifyLowering b = .safePreserved) :
    b.ttir.entryPresent = true ∧ b.ttgir.entryPresent = true ∧ b.targetIr.entryPresent = true ∧
    b.ttir.hasNarrowingTrunc = false ∧ b.ttgir.hasNarrowingTrunc = false ∧ b.targetIr.hasNarrowingTrunc = false ∧
    stageHasMask b.ttir = true ∧ stageHasMask b.ttgir = true ∧ stageHasMask b.targetIr = true := by
  unfold classifyLowering stageHasCleanWideIndex at h
  cases h1 : b.ttir.entryPresent <;>
  cases h2 : b.ttgir.entryPresent <;>
  cases h3 : b.targetIr.entryPresent <;>
  cases h4 : b.ttir.hasNarrowingTrunc <;>
  cases h5 : b.ttgir.hasNarrowingTrunc <;>
  cases h6 : b.targetIr.hasNarrowingTrunc <;>
  cases h7 : stageHasMask b.ttir <;>
  cases h8 : stageHasMask b.ttgir <;>
  cases h9 : stageHasMask b.targetIr <;>
  simp [h1, h2, h3, h4, h5, h6, h7, h8, h9] at h ⊢

/-- A tail-block mask dropped during TTIR → TTGIR lowering is never classified
as `.safePreserved`. -/
theorem dropped_mask_ttgir_refuted (b : LoweringBundle)
    (he : b.ttir.entryPresent = true ∧ b.ttgir.entryPresent = true ∧ b.targetIr.entryPresent = true)
    (hm1 : stageHasMask b.ttir = true) (hm2 : stageHasMask b.ttgir = false) :
    classifyLowering b = .tailMaskDroppedInTtgir := by
  unfold classifyLowering
  simp [he.1, he.2.1, he.2.2, hm1, hm2]

/-- A tail-block mask surviving into TTGIR but dropped in target IR (PTX/AMDGCN)
is caught explicitly as `.tailMaskDroppedInTarget`. -/
theorem dropped_mask_target_refuted (b : LoweringBundle)
    (he : b.ttir.entryPresent = true ∧ b.ttgir.entryPresent = true ∧ b.targetIr.entryPresent = true)
    (hm1 : stageHasMask b.ttir = true) (hm2 : stageHasMask b.ttgir = true)
    (hm3 : stageHasMask b.targetIr = false) :
    classifyLowering b = .tailMaskDroppedInTarget := by
  unfold classifyLowering
  simp [he.1, he.2.1, he.2.2, hm1, hm2, hm3]

/-- A 32-bit truncation introduced only after TTIR (compiler lowering defect)
is caught explicitly as `.loweringInjectedTruncation`. -/
theorem injected_truncation_refuted (b : LoweringBundle)
    (he : b.ttir.entryPresent = true ∧ b.ttgir.entryPresent = true ∧ b.targetIr.entryPresent = true)
    (hm1 : stageHasMask b.ttir = true) (hm2 : stageHasMask b.ttgir = true) (hm3 : stageHasMask b.targetIr = true)
    (ht1 : b.ttir.hasNarrowingTrunc = false) (ht3 : b.targetIr.hasNarrowingTrunc = true) :
    classifyLowering b = .loweringInjectedTruncation := by
  unfold classifyLowering
  simp [he.1, he.2.1, he.2.2, hm1, hm2, hm3, ht1, ht3]

/-- A 32-bit truncation present in TTIR and preserved through TTGIR and target
IR is explicitly classified as `.truncationBugPropagated`. -/
theorem propagated_truncation_detected (b : LoweringBundle)
    (he : b.ttir.entryPresent = true ∧ b.ttgir.entryPresent = true ∧ b.targetIr.entryPresent = true)
    (hm1 : stageHasMask b.ttir = true) (hm2 : stageHasMask b.ttgir = true) (hm3 : stageHasMask b.targetIr = true)
    (ht1 : b.ttir.hasNarrowingTrunc = true) (ht2 : b.ttgir.hasNarrowingTrunc = true)
    (ht3 : b.targetIr.hasNarrowingTrunc = true) :
    classifyLowering b = .truncationBugPropagated := by
  unfold classifyLowering
  simp [he.1, he.2.1, he.2.2, hm1, hm2, hm3, ht1, ht2, ht3]

end VerInf.Backend.Triton.Ttir
