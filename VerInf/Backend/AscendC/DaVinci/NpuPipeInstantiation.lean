import VerInf.Backend.Contract
import VerInf.Backend.Generic.HardwareProfile
import VerInf.Backend.Generic.NpuPipeMachine

/-! Thin Huawei Ascend DaVinci (910B/A2, 910C/A3, 950/A5) Instantiation of
`VerInf.Backend.Generic.NpuPipeMachine` (ADR-0004 Principle 3).

Supplies ONLY:
  1. Target AscendC/HIVM opcode lowering (`AscendOp → NpuStmt`, fail-closed `.unknown`),
  2. Generation-specific `NpuPipeConfig` bindings (`ascend910bConfig`, `ascend910cConfig`,
     `ascend950Config`) derived from `VerInf.Backend.Generic.HardwareProfile`,
  3. One-line `EndToEndLaunch` / `HasEndToEndLaunch` & fail-closed refutation theorems
     inherited directly from `NpuPipeMachine` (ZERO copied coverage lemmas).

All proofs use Lean 4.19 standard core axioms only (`0 sorry`, `0 admit`, `0 native_decide`). -/

namespace VerInf.Backend.AscendC.DaVinci.NpuPipeInstantiation

open VerInf.Backend.Contract
open VerInf.Backend.Generic
open VerInf.Backend.Generic.NpuPipeMachine

/-- Ascend 910B (A2, `arch22`, 192 KiB UB, 32B DMA, 1:2 MIX) pipeline configuration. -/
def ascend910bConfig : NpuPipeConfig := NpuPipeConfig.ofProfile ascend910bProfile

/-- Ascend 910C (A3, `arch22`/`dav-2201`, 192 KiB UB, 32B DMA, 1:2 MIX) pipeline configuration. -/
def ascend910cConfig : NpuPipeConfig := NpuPipeConfig.ofProfile ascend910cProfile

/-- Ascend 950 (A5, `arch35`, 256 KiB UB, 32B DMA, 1:2 MIX, MXFP8) pipeline configuration. -/
def ascend950Config : NpuPipeConfig := NpuPipeConfig.ofProfile ascend950Profile

/-- Thin AscendC / HIVM-HIR surface opcodes lowered fail-closed into `NpuStmt`. -/
inductive AscendOp where
  | initBuffer (bytes : Nat)
  | dataCopyGmToUb (bytes : Nat)
  | setFlag (src dst : NpuPipe) (eid : Nat)
  | waitFlag (src dst : NpuPipe) (eid : Nat)
  | pipeBarrierV
  | vectorOp (ok : Bool)
  | cubeMatmul (ok : Bool)
  | crossCoreSetFlag (fid : Nat)
  | crossCoreWaitFlag (fid : Nat)
  | dataCopyUbToGmRow (rowBytes : Nat)
  | syncAll
  | unmodeledIntrinsic (tag : Nat)
  deriving DecidableEq, Repr

/-- Fail-closed lowering from AscendC/HIVM opcodes into generic `NpuStmt`. -/
def lowerAscendOp : AscendOp → NpuStmt
  | .initBuffer b            => .ubAlloc b
  | .dataCopyGmToUb b        => .dmaLoad b
  | .setFlag s d e           => .setFlag s d e
  | .waitFlag s d e          => .waitFlag s d e
  | .pipeBarrierV            => .pipeBarrier .pipeV
  | .vectorOp ok             => .vecCompute ok
  | .cubeMatmul ok           => .cubeCompute ok
  | .crossCoreSetFlag f      => .crossCoreSet f
  | .crossCoreWaitFlag f     => .crossCoreWait f
  | .dataCopyUbToGmRow b     => .dmaStoreRow b
  | .syncAll                 => .syncAll
  | .unmodeledIntrinsic tag  => .unknown tag

def lowerAscendProg (ops : List AscendOp) : List NpuStmt :=
  ops.map lowerAscendOp

/-- Any lowered Ascend kernel passing `symCheckNpuRowProg` inherits full
`EndToEndLaunch` (`ExactlyOnce` + spec) across Ascend A2/A3/A5 with ZERO copied proofs. -/
theorem ascend_npu_endToEnd (cfg : NpuPipeConfig) (ops : List AscendOp) (d : NpuDispatch)
    {spec : RowSpec d.totalRows d.width}
    (hsym : symCheckNpuRowProg cfg (lowerAscendProg ops) = true)
    (hCores : 0 < d.numCores)
    (hspec : ∀ i (hi : i < d.totalRows) k (hk : k < d.width), spec i hi k hk) :
    HasEndToEndLaunch d.totalRows d.width spec :=
  npu_launch_hasEndToEnd cfg (lowerAscendProg ops) d hsym hCores hspec

/-- Canonical Ascend 910C AIV row-streaming kernel (e.g. RMSNorm / Engram Gate / Softmax):
    allocates 128 KiB UB (fits 192 KiB A3 UB), copies 32B-aligned row via MTE2,
    synchronizes MTE2→V, computes on Vector pipe, synchronizes V→MTE3, writes back via MTE3. -/
def ascend910cRowKernelProg : List AscendOp := [
  .initBuffer 131072,
  .dataCopyGmToUb 10240,
  .setFlag .pipeMte2 .pipeV 0,
  .waitFlag .pipeMte2 .pipeV 0,
  .vectorOp true,
  .setFlag .pipeV .pipeMte3 0,
  .waitFlag .pipeV .pipeMte3 0,
  .dataCopyUbToGmRow 10240,
  .syncAll
]

/-- Canonical Ascend 910C/950 1:2 MIX Cube-Vector kernel (e.g. FlashAttention / MLA):
    Cube produces scores and signals `CrossCoreSetFlag 0`; Vector waits `CrossCoreWaitFlag 0`,
    runs online-softmax on Vector pipe, and writes output via MTE3. -/
def ascendMixCubeVecKernelProg : List AscendOp := [
  .initBuffer 163840,
  .cubeMatmul true,
  .crossCoreSetFlag 0,
  .crossCoreWaitFlag 0,
  .vectorOp true,
  .setFlag .pipeV .pipeMte3 1,
  .waitFlag .pipeV .pipeMte3 1,
  .dataCopyUbToGmRow 1024,
  .syncAll
]

/-- High-UB Ascend 950 (A5, 256 KiB UB) kernel using 224 KiB UB:
    accepted on A5 (`ascend950Config`), rejected fail-closed on A3 (`ascend910cConfig`). -/
def ascend950LargeUbProg : List AscendOp := [
  .initBuffer 229376,
  .dataCopyGmToUb 10240,
  .setFlag .pipeMte2 .pipeV 0,
  .waitFlag .pipeMte2 .pipeV 0,
  .vectorOp true,
  .setFlag .pipeV .pipeMte3 0,
  .waitFlag .pipeV .pipeMte3 0,
  .dataCopyUbToGmRow 10240,
  .syncAll
]

theorem ascend910c_row_kernel_sym_safe :
    symCheckNpuRowProg ascend910cConfig (lowerAscendProg ascend910cRowKernelProg) = true := by
  decide

theorem ascend910c_mix_cube_vec_sym_safe :
    symCheckNpuRowProg ascend910cConfig (lowerAscendProg ascendMixCubeVecKernelProg) = true := by
  decide

/-- Cross-generation A3 vs A5 UB budget separation theorem:
    a 224 KiB UB kernel passes on Ascend 950 (256 KiB UB) and fails closed on Ascend 910C (192 KiB UB). -/
theorem ascend950_large_ub_passes_a5_rejects_a3 :
    symCheckNpuRowProg ascend950Config (lowerAscendProg ascend950LargeUbProg) = true ∧
    symCheckNpuRowProg ascend910cConfig (lowerAscendProg ascend950LargeUbProg) = false := by
  decide

/-- Unsynchronized `PipeBarrier(PIPE_V)` replacing `SetFlag/WaitFlag(MTE2, V)` is rejected fail-closed. -/
def ascend910cBuggyBarrierProg : List AscendOp := [
  .initBuffer 65536,
  .dataCopyGmToUb 1024,
  .pipeBarrierV,
  .vectorOp true,
  .setFlag .pipeV .pipeMte3 0,
  .waitFlag .pipeV .pipeMte3 0,
  .dataCopyUbToGmRow 1024
]

theorem ascend910c_buggy_pipe_barrier_rejected :
    symCheckNpuRowProg ascend910cConfig (lowerAscendProg ascend910cBuggyBarrierProg) = false := by
  decide

/-- Missing `CrossCoreWaitFlag` between Cube and Vector is rejected fail-closed. -/
def ascend910cBuggyMissingCrossWaitProg : List AscendOp := [
  .initBuffer 65536,
  .cubeMatmul true,
  .crossCoreSetFlag 0,
  .vectorOp true,
  .setFlag .pipeV .pipeMte3 1,
  .waitFlag .pipeV .pipeMte3 1,
  .dataCopyUbToGmRow 1024
]

theorem ascend910c_buggy_missing_crosscore_wait_rejected :
    symCheckNpuRowProg ascend910cConfig (lowerAscendProg ascend910cBuggyMissingCrossWaitProg) = false := by
  decide

/-- Unmodeled intrinsic fails closed (`false`). -/
theorem ascend910c_unmodeled_intrinsic_rejected :
    symCheckNpuRowProg ascend910cConfig (lowerAscendProg [.unmodeledIntrinsic 42]) = false := by
  decide

end VerInf.Backend.AscendC.DaVinci.NpuPipeInstantiation
