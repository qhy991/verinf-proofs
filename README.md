# VerInf Proofs — Machine-Checked Lean 4.19 Proof Library

[![Lean 4.19](https://img.shields.io/badge/Lean-4.19.0-blue.svg)](https://lean-lang.org/)
[![Theorems](https://img.shields.io/badge/Theorems-400-007A5E.svg)](#included-proof-modules)
[![Zero Sorry](https://img.shields.io/badge/sorry%20%2F%20native__decide-0-brightgreen.svg)](#quick-verification)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-lightgrey.svg)](LICENSE)

**Authors:** Haiyan Qin, Fengming Zhu, Minxi Jin

This repository contains the **self-contained, zero-dependency Lean 4.19 formal proof library** accompanying the **VerInf** technical report ([*VerInf: Full-Lifecycle Formal Verification for Heterogeneous AI Kernels — From Agentic Coding to Production Sign-Off*](https://qhy991.github.io/research/verinf/)).

Every module compiles directly on stock Lean `4.19.0` (no Mathlib download required) in ~15 seconds with:
- **400 machine-checked theorems** across 35 files (~11,200 LOC)
- **Zero `sorry`**, **zero `admit`**, **zero `native_decide`**, and **zero custom axioms**
- Strictly Lean 4.19 standard core axioms only (`propext`, `Classical.choice`, `Quot.sound`)

> **Scope Note**: This repository open-sources the standalone Lean 4.19 mathematical specifications, generic execution machines, weak-memory consistency models, and hardware/system contracts for immediate community inspection and independent replay. The full automated VerInf verification harness, multi-backend IR lifters, and `AIKernel-BugBench` suite are maintained separately and scheduled for subsequent release.

---

## Highlights: Frontier Attention Specs (KDA / DSA / CSA) & Multi-Chip NPU/GPU Proofs

| Pillar | Flagship Modules | Key Machine-Checked Guarantees |
|---|---|---|
| **KDA (Kimi Delta Attention)** | [`VerInf/Spec/KdaGeneral.lean`](VerInf/Spec/KdaGeneral.lean) | Arbitrary chunk-size `BT` WY block-update equivalence (`chunkWY_state_eq_seq`, `chunkWY_out_eq_seq`, `runMultiChunk_eq_seq`), contractive multi-step quantization error bound (`kda_multistep_err_bound`), and bug refutations (scalar vs. channel decay, omitted intra-chunk Gram). |
| **DSA (Dynamic Sparse Attention)** | [`VerInf/Spec/DsaEndToEnd.lean`](VerInf/Spec/DsaEndToEnd.lean), [`VerInf/Dsa.lean`](VerInf/Dsa.lean) | Multi-head Lightning Indexer quantization error bound (`indexer_quant_err_bound`), margin-preserving Top-K invariance (`quantized_topk_set_preserved`), and zero-oracle raw-bits Sparse MLA `EndToEndLaunch` (`raw_sparse_mla_endToEnd_of_exactlyOnce`). |
| **CSA (Compressed Sparse Attention)** | [`VerInf/Spec/Csa.lean`](VerInf/Spec/Csa.lean) | 2× compressed ring/pool addressing & shift invariance (`c2_pool_shift_invariant`), exact inverse-RoPE cancellation (`invRopeVec_fwdRopeVec_cancel`), causal visibility monotonicity, and Dual-Stream online-attention equivalence (`csa_dual_stream_online_eq_joint`). |
| **Generic NPU Machine & Ascend DaVinci** | [`VerInf/Backend/Generic/NpuPipeMachine.lean`](VerInf/Backend/Generic/NpuPipeMachine.lean), [`VerInf/Backend/AscendC/DaVinci/NpuPipeInstantiation.lean`](VerInf/Backend/AscendC/DaVinci/NpuPipeInstantiation.lean), [`VerInf/AscendProtocol.lean`](VerInf/AscendProtocol.lean) | Backend-agnostic explicit-DMA / multi-pipe NPU machine (`npu_launch_hasEndToEnd`), fail-closed 32B DMA alignment & `PipeBarrier(PIPE_V)` hazard proofs, multi-generation Ascend profiles (910B/A2, 910C/A3 192 KiB UB vs. 950/A5 256 KiB UB), and unbounded `∀K` 1:2 MIX Cube-Vector & AIC pipeline invariants. |
| **Multi-Chip Weak Memory (MCM)** | [`VerInf/Backend/Generic/AxiomaticMemoryModel.lean`](VerInf/Backend/Generic/AxiomaticMemoryModel.lean) | Parameterized axiomatic memory model spanning **PTX 9.4 (sm100)**, **MUSA mp_31 (S5000)**, **Ascend 910C (1:2 MIX Cube-Vector)**, and **HIP/MACA**: proves `red` never forms acquire edges, `st.async`/`mbarrier` byte conservation, MUSA `sysFenceNoFlush`/`__ldg` boundaries, and Ascend Cube-Vector GM handoff race freedom. |
| **sm100 PTX & Triton Lowering** | [`VerInf/Backend/Cuda/Ptx/OfficialPtxSemantics.lean`](VerInf/Backend/Cuda/Ptx/OfficialPtxSemantics.lean), [`VerInf/Backend/Triton/Ttir/LoweringPreservation.lean`](VerInf/Backend/Triton/Ttir/LoweringPreservation.lean) | Executable `sm100` PTX operational semantics for PDL `griddepcontrol.wait` dominance, odd-stride vector load misalignment, 32-bit `mul.lo.s32`/`shl.b32` backward OOB wraparound, and 3-stage Triton lowering preservation (`TTIR → TTGIR → Target IR`). |
| **System & Host-Kernel Contracts** | [`VerInf/SystemContracts.lean`](VerInf/SystemContracts.lean), [`VerInf/HostContractSoundness.lean`](VerInf/HostContractSoundness.lean) | Formal proofs of failures beyond single-kernel PTX: SPMD multi-rank collective deadlocks, CUDA/HIP Graph cache key collisions, CTA occupancy starvation, must-init dataflow, non-unit stride corruption, and warp-shuffle `blockDim` divisibility. |

---

## Included Proof Modules

| Module | Theorems | Scope |
|---|---:|---|
| [`VerInf/Backend/Contract.lean`](VerInf/Backend/Contract.lean) | 8 | Frozen cross-backend theorem boundary (`OutputWrite`, `ExactlyOnce`, `EndToEndLaunch`, `HasEndToEndLaunch`). |
| [`VerInf/Backend/Generic/HardwareProfile.lean`](VerInf/Backend/Generic/HardwareProfile.lean) | — | Parameterized GPU/NPU hardware profiles (CUDA PTX, HIP/AMDGCN, MACA, MUSA, Metal, Ascend 910B/910C/950). |
| [`VerInf/Backend/Generic/NpuPipeMachine.lean`](VerInf/Backend/Generic/NpuPipeMachine.lean) | 12 | Generic explicit-DMA / multi-pipe NPU execution & symbolic verification machine (`O(Backends + Operators)`). |
| [`VerInf/Backend/AscendC/DaVinci/NpuPipeInstantiation.lean`](VerInf/Backend/AscendC/DaVinci/NpuPipeInstantiation.lean) | 7 | Thin Ascend DaVinci opcode lowering & A3 (192 KiB) vs. A5 (256 KiB) UB separation certificates. |
| [`VerInf/AscendProtocol.lean`](VerInf/AscendProtocol.lean) | 32 | Unbounded 1:2 MIX CrossCore epochs, DaVinci MTE2/V/MTE3 & AIC Cube pipelines, UB/32B alignment bounds. |
| [`VerInf/Spec/KdaGeneral.lean`](VerInf/Spec/KdaGeneral.lean) | 19 | General arbitrary-chunk-size Kimi Delta Attention (KDA) WY equivalence & multi-step error contraction. |
| [`VerInf/Spec/DsaEndToEnd.lean`](VerInf/Spec/DsaEndToEnd.lean) + [`VerInf/Dsa.lean`](VerInf/Dsa.lean) | 49 | Dynamic Sparse Attention (DSA) Lightning Indexer quantization, Top-K stability & raw-bits Sparse MLA. |
| [`VerInf/Spec/Csa.lean`](VerInf/Spec/Csa.lean) | 29 | Compressed Sparse Attention (CSA) ring/pool invariants, inverse-RoPE cancellation & dual-stream attention. |
| [`VerInf/Spec/OnlineAttention.lean`](VerInf/Spec/OnlineAttention.lean) + [`VerInf/Spec/TopkSelection.lean`](VerInf/Spec/TopkSelection.lean) | 12 | Exact tiled online softmax equivalence (`online_eq_dense`) & Top-K `-inf` tail-padding exclusion contract. |
| [`VerInf/Backend/Generic/AxiomaticMemoryModel.lean`](VerInf/Backend/Generic/AxiomaticMemoryModel.lean) | 16 | Multi-chip parameterized weak-memory consistency model (`po/rf/sw/hb`) across PTX, MUSA, Ascend, HIP/MACA. |
| [`VerInf/Backend/Cuda/Ptx/OfficialPtxSemantics.lean`](VerInf/Backend/Cuda/Ptx/OfficialPtxSemantics.lean) | 24 | Executable `sm100` PTX hardware safety (PDL dominance, odd-stride vector loads, 32-bit shift/mul wraparound). |
| [`VerInf/Backend/Triton/Ttir/LoweringPreservation.lean`](VerInf/Backend/Triton/Ttir/LoweringPreservation.lean) | 5 | Three-stage Triton lowering preservation (`TTIR → TTGIR → Target IR`). |
| [`VerInf/SystemContracts.lean`](VerInf/SystemContracts.lean) + [`VerInf/HostContractSoundness.lean`](VerInf/HostContractSoundness.lean) | 27 | Multi-rank collective deadlocks, Graph cache keys, occupancy starvation, and host–kernel launch geometry. |
| Supporting numeric & operator foundations (`VerInf/Numeric/*`, `VerInf/Spec/*`, `VerInf/InductivePipeline.lean`, etc.) | 160 | IEEE-754 binary/interval arithmetic, exponential intervals, GEMM/Softmax/RMSNorm/FlashAttention specs. |

---

## Quick Verification

Requires [elan / Lean `v4.19.0`](https://github.com/leanprover/elan) (automatically selected via `lean-toolchain`):

```bash
# 1. Build all 35 Lean 4.19 proof modules (~15 seconds, zero external dependencies)
lake build

# 2. Verify 0 sorry, 0 admit, 0 native_decide, privacy hygiene, and #print axioms for 43 flagship theorems
python3 scripts/check_hygiene.py
```

Or inspect axioms directly with Lean:

```bash
lake env lean scripts/verify_axioms.lean
```

---

## Upstream Open-Source Bug Fixes Backed by These Specs

Selected public PRs whose root causes and fixes correspond directly to theorems in this repository:
- [`deepseek-ai/DeepInfer#421`](https://github.com/deepseek-ai/DeepInfer/pull/421) — PDL `T.pdl_sync()` ordering before global loads (`OfficialPtxSemantics.lean`)
- [`deepseek-ai/DeepSelect#43`](https://github.com/deepseek-ai/DeepSelect/pull/43) — Top-K `-inf` padded tail-slot exclusion (`TopkSelection.lean`)
- [`deepseek-ai/FlashMLA#270`](https://github.com/deepseek-ai/FlashMLA/pull/270) — `sm100` odd-stride `int2` vector load alignment (`OfficialPtxSemantics.lean`)
- [`deepseek-ai/FlashMLA#271`](https://github.com/deepseek-ai/FlashMLA/pull/271) — 32-bit pointer offset widening in split-KV combine (`OfficialPtxSemantics.lean`)
- [`vllm-project/vllm-ascend#27821`](https://github.com/vllm-project/vllm-ascend/pull/27821) — KDA Triton `p_gk` tail OOB mask & 4D state `h` int64 offset widening (`KdaGeneral.lean`, `AscendProtocol.lean`)
- [`vllm-project/vllm-ascend#27822`](https://github.com/vllm-project/vllm-ascend/pull/27822) — AscendC sparse attention `InitOutputSingleCore` uint64 underflow across `arch22`/`arch32`/`arch35` (`NpuPipeMachine.lean`, `AscendProtocol.lean`)
- [`vllm-project/vllm-ascend#27829`](https://github.com/vllm-project/vllm-ascend/pull/27829) — Triton-Ascend Engram Gate int64 token offset widening (`AscendProtocol.lean`)

---

## Citation

If you find VerInf or these Lean 4.19 proof artifacts useful in your research or engineering, please cite our technical report / blog post:

```bibtex
@misc{qin2026verinf,
  title        = {VerInf: Full-Lifecycle Formal Verification for Heterogeneous AI Kernels -- From Agentic Coding to Production Sign-Off},
  author       = {Qin, Haiyan and Zhu, Fengming and Jin, Minxi},
  year         = {2026},
  month        = {December},
  howpublished = {Technical Report / Blog},
  note         = {Proof library: \url{https://github.com/qhy991/verinf-proofs}},
  url          = {https://qhy991.github.io/research/verinf/}
}
```

---

## Acknowledgments & Key References

- **NVLitmus & NVIDIA PTX Memory Consistency Model**: [`NVlabs/NVLitmus`](https://github.com/NVlabs/NVLitmus); Daniel Lustig, Sameer Sahasrabuddhe, and Olivier Giroux, *A Formal Analysis of the NVIDIA PTX Memory Consistency Model* (ASPLOS '19, [`NVlabs/ptxmemorymodel`](https://github.com/NVlabs/ptxmemorymodel)); Daniel Lustig, Simon Cooksey, and Olivier Giroux, *Mixed-Proxy Extensions for the NVIDIA PTX Memory Consistency Model* (ISCA '22, [`NVlabs/mixedproxy`](https://github.com/NVlabs/mixedproxy)).
- **Frontier Attention Specs**: Kimi Linear / KDA ([arXiv:2510.26692](https://arxiv.org/abs/2510.26692)), DeepSeek-V3.2 / DSA ([arXiv:2512.02556](https://arxiv.org/abs/2512.02556)), FlashAttention-3 ([arXiv:2407.08608](https://arxiv.org/abs/2407.08608)).
- **Formal Verification Engines**: Lean 4 (de Moura & Ullrich, CADE '21), Z3 (de Moura & Bjørner, TACAS '08), and Z3 SPACER (Komuravelli, Gurfinkel & Chaki, CAV '14).

---

## License

Licensed under the [Apache License 2.0](LICENSE).
