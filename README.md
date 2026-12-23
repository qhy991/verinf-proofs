# VerInf Proofs — Machine-Checked Lean 4.19 Proof Showcase

[![Lean 4.19](https://img.shields.io/badge/Lean-4.19.0-blue.svg)](https://lean-lang.org/)
[![Zero Sorry](https://img.shields.io/badge/sorry%20%2F%20native__decide-0-brightgreen.svg)](#quick-verification)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-lightgrey.svg)](LICENSE)

This repository contains a **self-contained, zero-dependency Lean 4.19 proof showcase** from the **VerInf** formal verification framework for AI-agent-generated and production GPU/NPU kernels.

Every module compiles directly on stock Lean `4.19.0` (no Mathlib download required) in a few seconds with:
- **89 machine-checked theorems** across 8 core modules (~2,700 LOC)
- **Zero `sorry`**, **zero `admit`**, **zero `native_decide`**, and **zero custom axioms**
- Strictly Lean 4.19 standard core axioms only (`propext`, `Classical.choice`, `Quot.sound`)

> **Release Roadmap**: This repository publishes selected standalone mathematical specifications, operational semantics, weak-memory consistency models, and system-level contracts for immediate community inspection. The full automated VerInf verifier pipeline, multi-backend IR lifters, `AIKernel-BugBench`, and the full technical report are **Coming Soon**.

---

## Included Proof Modules

| Module | Theorems | What It Formalizes |
|---|---:|---|
| [`VerInf/Backend/Contract.lean`](VerInf/Backend/Contract.lean) | 8 | Frozen cross-backend verification boundary (`OutputWrite`, `ExactlyOnce`, `EndToEndLaunch`, `HasEndToEndLaunch`) shared across heterogeneous hardware backends. |
| [`VerInf/Spec/OnlineAttention.lean`](VerInf/Spec/OnlineAttention.lean) | 7 | Backend-agnostic exact algebraic equivalence of tiled online softmax / FlashAttention (`online_eq_dense`) without assuming floating-point associativity. |
| [`VerInf/Spec/TopkSelection.lean`](VerInf/Spec/TopkSelection.lean) | 5 | Backend-agnostic Top-K tail-padding exclusion contract (formalizing [`deepseek-ai/DeepSelect#43`](https://github.com/deepseek-ai/DeepSelect/pull/43)): proves unmasked `-inf` padding steals `cntEq` quota and emits OOB indices, while masking yields exact cardinality `K` with zero OOB. |
| [`VerInf/Backend/Generic/AxiomaticMemoryModel.lean`](VerInf/Backend/Generic/AxiomaticMemoryModel.lean) | 13 | Parameterized multi-chip weak-memory consistency model (`PTX 9.4 sm100`, `MUSA mp_31`, `Ascend 910C`, `HIP/MACA`): proves `red` never forms acquire edges, `st.async`/`mbarrier` byte conservation & double-init illegality, non-MCA IRIW permissibility under `fence.sc`, and MUSA `sysFenceNoFlush`/`__ldg` ordering boundaries. |
| [`VerInf/Backend/Triton/Ttir/LoweringPreservation.lean`](VerInf/Backend/Triton/Ttir/LoweringPreservation.lean) | 5 | Three-stage Triton lowering preservation contracts (`TTIR → TTGIR → Target IR`) distinguishing source truncation, compiler-injected truncation, and dropped tail masks. |
| [`VerInf/Backend/Cuda/Ptx/OfficialPtxSemantics.lean`](VerInf/Backend/Cuda/Ptx/OfficialPtxSemantics.lean) | 24 | Executable `sm100` PTX 9.x operational semantics covering PDL `griddepcontrol.wait` ordering (formalizing [`deepseek-ai/DeepInfer#421`](https://github.com/deepseek-ai/DeepInfer/pull/421)), odd-stride vector global load misalignment (formalizing [`deepseek-ai/FlashMLA#270`](https://github.com/deepseek-ai/FlashMLA/pull/270)), and 32-bit `mul.lo.s32` / `shl.b32` backward OOB wraparound. |
| [`VerInf/SystemContracts.lean`](VerInf/SystemContracts.lean) | 15 | Machine-checked system contracts beyond single-kernel PTX: **L7a** SPMD multi-rank collective deadlocks, **L6c** CUDA/HIP Graph cache key collisions, **L2i** non-preemptive CTA occupancy starvation, and **L1b** must-initialization dataflow. |
| [`VerInf/HostContractSoundness.lean`](VerInf/HostContractSoundness.lean) | 12 | Host–kernel launch geometry & tensor view contracts: unit inner-stride homomorphism, zero-extent division & `K=0` TMA pipeline balance, idle-CTA tile scheduler soundness, and warp-shuffle `blockDim` divisibility. |

---

## Quick Verification

Requires [elan / Lean `v4.19.0`](https://github.com/leanprover/elan) (automatically selected via `lean-toolchain`):

```bash
# 1. Build all 8 Lean 4.19 proof modules (~5–10 seconds, zero external dependencies)
lake build

# 2. Verify 0 sorry, 0 admit, 0 native_decide, and print axioms for flagship theorems
python3 scripts/check_hygiene.py
```

Or inspect axioms directly with Lean:

```bash
lake env lean scripts/verify_axioms.lean
```

---

## Upstream Open-Source Bug Fixes Backed by These Specs

Selected open-source PRs whose root causes and fixes correspond directly to theorems in this repository:
- [`deepseek-ai/DeepInfer#421`](https://github.com/deepseek-ai/DeepInfer/pull/421) — PDL `T.pdl_sync()` ordering before global loads (`OfficialPtxSemantics.lean`)
- [`deepseek-ai/DeepSelect#43`](https://github.com/deepseek-ai/DeepSelect/pull/43) — Top-K `-inf` padded tail-slot exclusion (`TopkSelection.lean`)
- [`deepseek-ai/FlashMLA#270`](https://github.com/deepseek-ai/FlashMLA/pull/270) — `sm100` odd-stride `int2` vector load alignment (`OfficialPtxSemantics.lean`)
- [`deepseek-ai/FlashMLA#271`](https://github.com/deepseek-ai/FlashMLA/pull/271) — 32-bit pointer offset widening in split-KV combine (`OfficialPtxSemantics.lean`)

---

## License

Licensed under the [Apache License 2.0](LICENSE).
