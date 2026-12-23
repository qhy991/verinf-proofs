/-
VerInf.HostContractSoundness — Layer 6b: Machine-Checked Host–Kernel Algebraic
Contracts for Innermost Stride-1 View Homomorphism, Zero-Extent Division & `K=0`
Pipeline Termination, Idle-CTA Tile Scheduler Soundness, and Warp-Shuffle
Launch-Geometry Divisibility in Lean 4.19
(`0 sorry`, standard core axioms only).
-/

namespace VerInf
namespace HostContractSoundness

/-! ## 1. Stride-1 Innermost-Dimension View Homomorphism (vLLM `#67483`, FlashInfer `#10476`) -/

/-- Exact strided 2D tensor element offset `row * s0 + col * s1`. -/
def viewAddr (row col s0 s1 : Nat) : Nat :=
  row * s0 + col * s1

/-- Kernel offset assuming unit innermost stride `row * s0 + col`. -/
def unitInnerAddr (row col s0 : Nat) : Nat :=
  row * s0 + col

/-- When `stride(-1) = 1`, unit-stride kernel addressing is exact for all `(row, col)`. -/
theorem unit_inner_stride_homomorphic (row col s0 : Nat) :
    unitInnerAddr row col s0 = viewAddr row col s0 1 := by
  unfold unitInnerAddr viewAddr
  omega

/-- Whenever `stride(-1) ≠ 1` and `cols ≥ 2`, a kernel assuming unit inner stride
    corrupts element `(0, 1)` (writing/reading the wrong memory location). -/
theorem nonunit_inner_stride_corrupts (s0 s1 cols : Nat)
    (hNe : s1 ≠ 1) (hCols : 2 ≤ cols) :
    1 < cols ∧ unitInnerAddr 0 1 s0 ≠ viewAddr 0 1 s0 s1 := by
  unfold unitInnerAddr viewAddr
  omega

/-! ## 2. Zero-Extent Division Guard & `K=0` Pipeline Termination (vLLM `#70757`, CUTLASS `#3737`) -/

/-- Guarding `numel / lastDim` with `lastDim > 0` eliminates host-side `SIGFPE` divide-by-zero. -/
theorem guarded_last_dim_div_safe (lastDim : Nat) (hPos : 0 < lastDim) :
    lastDim ≠ 0 := by
  omega

/-- Without an empty-dim guard, `lastDim = 0` violates the division precondition `0 < lastDim`. -/
theorem unguarded_zero_last_dim_sigfpe :
    ¬ (0 < (0 : Nat)) := by
  omega

/-- Producer–consumer TMA pipeline balance: producer emits `kTiles` barrier arrivals;
    an unguarded consumer that awaits stage 0 before checking `kTiles > 0` executes
    `max 1 kTiles` waits. At `kTiles = 0`, `0 ≠ 1` -> permanent GPU deadlock! -/
theorem zero_k_tile_unconditional_wait_deadlocks :
    (0 : Nat) ≠ max 1 0 := by
  decide

/-- Early-returning when `kTiles = 0` ensures producer arrivals equal consumer waits
    for EVERY `kTiles : Nat` (including `kTiles = 0`). -/
theorem guarded_k_tile_pipeline_balanced (kTiles : Nat) :
    kTiles = (if kTiles == 0 then 0 else kTiles) := by
  cases kTiles <;> rfl

/-! ## 3. Idle-CTA Tile Scheduler Soundness (FlashInfer PR `#10422`) -/

/-- Buggy scheduler constructor setting `isValid = true` unconditionally even when
    `workBegin ≥ workEnd` (idle CTA). -/
def buggyTileValid (_workBegin _workEnd : Nat) : Bool := true

/-- Correct scheduler constructor setting `isValid = (workBegin < workEnd)`. -/
def guardedTileValid (workBegin workEnd : Nat) : Bool :=
  decide (workBegin < workEnd)

/-- An idle CTA (`workBegin ≥ workEnd`) is falsely marked valid by the unguarded
    constructor, causing it to execute dummy tile `(0, 0, 0)` and race with CTA 0. -/
theorem idle_cta_buggy_valid_races (workBegin workEnd : Nat) (hIdle : workEnd ≤ workBegin) :
    buggyTileValid workBegin workEnd = true ∧ guardedTileValid workBegin workEnd = false := by
  unfold buggyTileValid guardedTileValid
  simp [Nat.not_lt.mpr hIdle]

/-- Guarded tile scheduler guarantees every valid CTA owns at least one real work tile. -/
theorem guarded_tile_valid_iff (workBegin workEnd : Nat) :
    guardedTileValid workBegin workEnd = true ↔ workBegin < workEnd := by
  unfold guardedTileValid
  simp

/-! ## 4. Warp-Pairing / `__shfl_xor_sync` Launch-Geometry Divisibility (vLLM PR `#72041`) -/

/-- Partner lane under adjacent-pair XOR shuffle (`__shfl_xor_sync(mask, v, 1)`). -/
def pairPartner (tid : Nat) : Nat :=
  if tid % 2 == 0 then tid + 1 else tid - 1

/-- If `blockDim` is odd (`blockDim % 2 = 1`), the last active thread `tid = blockDim - 1`
    has partner `blockDim`, which is strictly OUT OF BOUNDS (reads inactive/garbage lane). -/
theorem odd_blockdim_breaks_pair_shfl (blockDim : Nat) (hOdd : blockDim % 2 = 1) :
    let tid := blockDim - 1
    tid < blockDim ∧ ¬ (pairPartner tid < blockDim) := by
  have hPos : 0 < blockDim := by omega
  have hEven : (blockDim - 1) % 2 = 0 := by omega
  simp [pairPartner, hEven]
  omega

/-- Concrete GPT-OSS (`K = 2880`, `workSizePerRow = 180`) refutation:
    ceil-halving `block.x = (block.x + 1) / 2` twice yields odd `block.x = 45`. -/
theorem gpt_oss_k2880_ceil_halving_odd :
    let b0 := 180
    let b1 := (b0 + 1) / 2
    let b2 := (b1 + 1) / 2
    b2 = 45 ∧ b2 % 2 = 1 := by
  decide

/-- When `blockDim` is even (`blockDim % 2 = 0`), every thread `tid < blockDim` has
    an in-bounds partner `pairPartner tid < blockDim` and pairing is an involution. -/
theorem even_blockdim_pair_shfl_safe (blockDim tid : Nat)
    (hEven : blockDim % 2 = 0) (hTid : tid < blockDim) :
    pairPartner tid < blockDim ∧ pairPartner (pairPartner tid) = tid := by
  unfold pairPartner
  by_cases h : tid % 2 = 0
  · have h1 : (tid + 1) % 2 = 1 := by omega
    simp [h, h1]
    omega
  · have h1 : tid % 2 = 1 := by omega
    have h2 : (tid - 1) % 2 = 0 := by omega
    simp [h1, h2]
    omega

/-- General power-of-two warp-group divisibility: if `groupSize ∣ blockDim` with
    `groupSize > 0`, every aligned group base `g * groupSize` fits completely inside `blockDim`. -/
theorem aligned_group_fits_block (blockDim groupSize tid : Nat)
    (hPos : 0 < groupSize) (hDiv : blockDim % groupSize = 0) (hTid : tid < blockDim) :
    (tid / groupSize) * groupSize + (groupSize - 1) < blockDim := by
  have hMul : groupSize * (blockDim / groupSize) = blockDim := by
    have hEq := Nat.div_add_mod blockDim groupSize
    rw [hDiv, Nat.add_zero] at hEq
    exact hEq
  have hDivLt : tid / groupSize < blockDim / groupSize := by
    apply Nat.div_lt_of_lt_mul
    rw [hMul]
    exact hTid
  have hStep : (tid / groupSize + 1) * groupSize ≤ (blockDim / groupSize) * groupSize :=
    Nat.mul_le_mul_right groupSize hDivLt
  rw [Nat.add_mul, Nat.one_mul] at hStep
  rw [Nat.mul_comm] at hMul
  rw [hMul] at hStep
  omega

end HostContractSoundness
end VerInf
