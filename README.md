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

# 2. Verify 0 sorry, the findings catalog, privacy hygiene, and #print axioms for 43 flagship theorems
python3 scripts/check_hygiene.py
```

Or inspect axioms directly with Lean:

```bash
lake env lean scripts/verify_axioms.lean
```

---

## Public findings

Status below was recorded on 2026-12-24. Seven pull requests were open. sglang#56264 and flash-linear-attention#2289 were closed and had not been merged. `scripts/check_hygiene.py` checks the recorded words and the theorem names. It does not query GitHub, and a passing check does not mean the pull-request diff was parsed or proved equivalent to the model.

`model-refutation` and `model-fix` name one Lean declaration about an abstracted step, collector, or address expression. `source-patch` means the upstream diff is public and this repository has no theorem for it. `KdaGeneral.lean` is not a certificate for the KDA mask, and `gm_i32_stride_overflow_witness` is not cited: it only restates its hypothesis.

<!-- findings-digest: rows=14 theorems=12 source-patch=2 refutations=9 fixes=3 -->

| ID | Upstream | Pin | Claim | Theorem |
|---|---|---|---|---|
| F-421-bug | [DeepInfer#421](https://github.com/deepseek-ai/DeepInfer/pull/421) | [`9b1201de`](https://github.com/deepseek-ai/DeepInfer/commit/9b1201de15faae697db4419bef0554aa04861919) `get_kv_index.py` | model-refutation | `stepPtx_ldGlobal_before_pdl_wait_violates` |
| F-421-fix | [DeepInfer#421](https://github.com/deepseek-ai/DeepInfer/pull/421) | same pin | model-fix | `execPtxSlice_gridDepWait_first_pdl_safe` |
| F-43-bug | [DeepSelect#43](https://github.com/deepseek-ai/DeepSelect/pull/43) | [`375d5bf0`](https://github.com/deepseek-ai/DeepSelect/commit/375d5bf053464635a5744785a193627dd6a845e5) `topk_select.cuh` | model-refutation | `unmasked_padded_slot_emits_oob` |
| F-43-fix | [DeepSelect#43](https://github.com/deepseek-ai/DeepSelect/pull/43) | same pin | model-fix | `masked_collector_exact_topk` |
| F-270-bug | [FlashMLA#270](https://github.com/deepseek-ai/FlashMLA/pull/270) | [`6cb9589a`](https://github.com/deepseek-ai/FlashMLA/commit/6cb9589a3829a75eef53fde9493adeeaaefe989f) `phase1.cuh` | model-refutation | `ptxVecLoad_odd_stride_misaligns` |
| F-270-fix | [FlashMLA#270](https://github.com/deepseek-ai/FlashMLA/pull/270) | same pin | model-fix | `ptxScalarLoad_always_aligned` |
| F-271-class | [FlashMLA#271](https://github.com/deepseek-ai/FlashMLA/pull/271) | [`932dcea5`](https://github.com/deepseek-ai/FlashMLA/commit/932dcea5aa7e81e086f9ac9125a471c1d095d767) `combine.cu` | model-refutation | `ptxMulLoS32_then_madWideS32_backward_oob` |
| F-27821-patch | [vllm-ascend#27821](https://github.com/vllm-project/vllm-ascend/pull/27821) | [`f0ebfd2b`](https://github.com/vllm-project/vllm-ascend/commit/f0ebfd2bab7805d4828d268338257d15bc52fe4c) `kda/*.py` | source-patch | none |
| F-27822-tail | [vllm-ascend#27822](https://github.com/vllm-project/vllm-ascend/pull/27822) | [`ec106c15`](https://github.com/vllm-project/vllm-ascend/commit/ec106c15f10bd8798ceb418ae768ab40dc747834) | model-refutation | `uint64_tail_underflow_oob_witness` |
| F-27822-invert | [vllm-ascend#27822](https://github.com/vllm-project/vllm-ascend/pull/27822) | same pin | model-refutation | `inverted_zero_size_copyout_corrupts` |
| F-27822-balance | [vllm-ascend#27822](https://github.com/vllm-project/vllm-ascend/pull/27822) | same pin | model-refutation | `uint32_ceildiv_mul_overflow_witness` |
| F-27829-patch | [vllm-ascend#27829](https://github.com/vllm-project/vllm-ascend/pull/27829) | [`d0bed3c5`](https://github.com/vllm-project/vllm-ascend/commit/d0bed3c5f464478ed0af524e40530bc1c89f678a) `engram_gate.py` | source-patch | none |
| F-56264-bug | [sglang#56264](https://github.com/sgl-project/sglang/pull/56264) | [`027bf80f`](https://github.com/sgl-project/sglang/commit/027bf80f4f6cb3fc8f8f05b633e536fc97cc1fb6) `pos_enc.cu` | model-refutation | `nonunit_inner_stride_corrupts` |
| F-2289-bug | [flash-linear-attention#2289](https://github.com/fla-org/flash-linear-attention/pull/2289) | [`1e20f7a2`](https://github.com/fla-org/flash-linear-attention/commit/1e20f7a2c959907525db1665428822d0f7a3b5e8) `fused_recurrent.py` | model-refutation | `nonunit_inner_stride_corrupts` |

The machine-readable copy is [`findings.json`](findings.json). Each `statement` field there is the property the named theorem actually has.

F-271-class is the 32-bit product class. The pull request casts factors to `int64_t` in `combine.cu` and `head64/kernel.cuh`. The theorem is about PTX `mul.lo.s32` followed by `mad.wide.s32`, and its comment also names another PTX file. F-27822-tail, F-27822-invert, and F-27822-balance are the `InitOutputSingleCore` wrap, the inverted `actualSingleProcessSInnerSize == 0` copy, and the `ProcessBalance` uint32 `CeilDiv`. The file lists are in `findings.json`. None of those rows parses the fifteen headers. F-270-bug assumes an odd row index and an odd stride. The patch replaces an `int2` load at a possibly odd `extra_abs_pos` with two scalar loads, which is the alignment fact in F-270-fix. F-56264-bug and F-2289-bug cite `nonunit_inner_stride_corrupts`: when the innermost stride is not 1 and there are at least two columns, `row * s0 + col` and `row * s0 + col * s1` disagree at element `(0, 1)`. sglang#56264 rejects `stride(-1) != 1` in `rotary_embedding`. flash-linear-attention#2289 multiplies the token index by `stride_indices_tok`. Those rows do not parse the diffs. `unit_inner_stride_homomorphic` is not cited, because it only equates the two formulas when the stride is already 1.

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
