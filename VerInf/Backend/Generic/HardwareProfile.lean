/-! Backend-agnostic hardware profile metadata for VerInf's parameterized
execution machines (`RowStridedMachine`, `Tile2DMachine`).

Architectural Principle (ADR-0004):
Hardware differences between GPU/NPU architectures (warp/wave width, on-chip
SMEM/LDS capacity cap, head-dim alignment constraints, explicit wait-counter vs.
implicit barrier drain) are represented as **data** (`HardwareProfile`), not by
copy-pasting 1,000-line concrete/symbolic equivalence and `ExactlyOnce` proofs
for every `(backend × operator)` pair.

All definitions use Lean 4 core only (`0 sorry`, `0 admit`, `0 native_decide`). -/

namespace VerInf.Backend.Generic

/-- Declarative hardware parameters characterizing a SIMT/SIMD accelerator
target for VerInf's parameterized execution machines. -/
structure HardwareProfile where
  /-- Short identifier (e.g. `"hip_amdgcn"`, `"maca_xcore1000"`, `"musa_mp31"`). -/
  name : String
  /-- Hardware warp/wavefront lane count (32 on CUDA/MUSA/Metal, 64 on HIP/MACA). -/
  warpLanes : Nat
  /-- Optional per-workgroup SMEM/LDS capacity cap in bytes (`none` = unbounded model). -/
  maxSmemBytes : Option Nat := none
  /-- Optional head-dimension alignment divisor (e.g. `8` on MTT S5000 `torch_musa#199`). -/
  headDimAlign : Nat := 1
  /-- Whether `barrier` requires `pendingMem == 0` beforehand (AMDGCN `s_waitcnt lgkmcnt(0)`). -/
  requireMemZeroAtBarrier : Bool := false
  /-- Whether `colStrideLoop` requires `pendingMem == 0` beforehand. -/
  requireMemZeroAtLoop : Bool := true
  /-- Optional NPU DMA alignment requirement in bytes (e.g. `32` on Huawei Ascend DaVinci). -/
  dmaAlignBytes : Nat := 1
  /-- Optional Cube:Vector core ratio for heterogeneous NPU architectures (`2` on Ascend 910B/910C/950). -/
  cubeVecRatio : Nat := 1
  /-- Whether hardware supports native MXFP8 / E8M0 block-scaled tensors (Ascend 950 / A5, Blackwell). -/
  supportsMxfp8 : Bool := false
  deriving DecidableEq, Repr

/-- Check whether `bytes` fits within the profile's optional SMEM/LDS/UB cap. -/
def HardwareProfile.smemFits (hw : HardwareProfile) (bytes : Nat) : Bool :=
  match hw.maxSmemBytes with
  | none => true
  | some cap => decide (bytes ≤ cap)

/-- Check whether `bytes` satisfies the profile's DMA alignment constraint. -/
def HardwareProfile.dmaAligned (hw : HardwareProfile) (bytes : Nat) : Bool :=
  hw.dmaAlignBytes == 0 || bytes % hw.dmaAlignBytes == 0

/-- Check whether `threads` is a positive multiple of `hw.warpLanes`. -/
def HardwareProfile.warpAligned (hw : HardwareProfile) (threads : Nat) : Bool :=
  decide (0 < threads) && (threads % hw.warpLanes == 0)

/-- AMD ROCm / Hygon BW1101 (`gfx938`/`gfx942`) AMDGCN wave64 hardware profile. -/
def hipAmdgcnProfile : HardwareProfile := {
  name := "hip_amdgcn"
  warpLanes := 64
  maxSmemBytes := none
  headDimAlign := 1
  requireMemZeroAtBarrier := true
  requireMemZeroAtLoop := false
}

/-- MetaX C500 (`maca` / `xcore1000`) wave64 hardware profile with 64 KiB LDS cap. -/
def macaXcore1000Profile : HardwareProfile := {
  name := "maca_xcore1000"
  warpLanes := 64
  maxSmemBytes := some 65536
  headDimAlign := 1
  requireMemZeroAtBarrier := false
  requireMemZeroAtLoop := true
}

/-- Moore Threads MTT S5000 (`musa` / `mp_31`) warp32 hardware profile with 192 KiB SMEM cap
and `headDim % 8 == 0` SDPA alignment (`torch_musa#199`). -/
def musaMp31Profile : HardwareProfile := {
  name := "musa_mp31"
  warpLanes := 32
  maxSmemBytes := some 196608
  headDimAlign := 8
  requireMemZeroAtBarrier := false
  requireMemZeroAtLoop := true
}

/-- NVIDIA CUDA PTX (`sm_80` / `sm_90` / `sm_100`) warp32 hardware profile. -/
def cudaPtxProfile : HardwareProfile := {
  name := "cuda_ptx"
  warpLanes := 32
  maxSmemBytes := some 232448
  headDimAlign := 1
  requireMemZeroAtBarrier := false
  requireMemZeroAtLoop := true
}

/-- Apple Silicon Metal AIR64 (`simdgroup` 32-lane) hardware profile (32 KiB threadgroup mem). -/
def metalAirProfile : HardwareProfile := {
  name := "metal_air64"
  warpLanes := 32
  maxSmemBytes := some 32768
  headDimAlign := 1
  requireMemZeroAtBarrier := false
  requireMemZeroAtLoop := true
}

/-- Huawei Ascend 910B / A2 (`arch22` / `dav-c220`) DaVinci NPU profile:
    192 KiB Unified Buffer (UB) per AIV core, 32-byte DMA alignment, 1:2 AIC:AIV MIX ratio. -/
def ascend910bProfile : HardwareProfile := {
  name := "ascend_910b_a2"
  warpLanes := 1
  maxSmemBytes := some 196608
  headDimAlign := 16
  requireMemZeroAtBarrier := true
  requireMemZeroAtLoop := true
  dmaAlignBytes := 32
  cubeVecRatio := 2
  supportsMxfp8 := false
}

/-- Huawei Ascend 910C / A3 (`arch22` / `dav-2201`, `Ascend 910C`) DaVinci NPU profile:
    192 KiB UB per AIV core, 32-byte DMA alignment, 1:2 AIC:AIV MIX ratio. -/
def ascend910cProfile : HardwareProfile := {
  name := "ascend_910c_a3"
  warpLanes := 1
  maxSmemBytes := some 196608
  headDimAlign := 16
  requireMemZeroAtBarrier := true
  requireMemZeroAtLoop := true
  dmaAlignBytes := 32
  cubeVecRatio := 2
  supportsMxfp8 := false
}

/-- Huawei Ascend 950 / A5 (`arch35`) DaVinci NPU profile:
    256 KiB UB per AIV core, 32-byte DMA alignment, 1:2 AIC:AIV MIX ratio, native MXFP8/E8M0. -/
def ascend950Profile : HardwareProfile := {
  name := "ascend_950_a5"
  warpLanes := 1
  maxSmemBytes := some 262144
  headDimAlign := 16
  requireMemZeroAtBarrier := true
  requireMemZeroAtLoop := true
  dmaAlignBytes := 32
  cubeVecRatio := 2
  supportsMxfp8 := true
}

end VerInf.Backend.Generic
