import VerInf

-- 1. Unified Cross-Backend Contract
#print axioms VerInf.Backend.Contract.ExactlyOnce.unique_writer
#print axioms VerInf.Backend.Contract.exactlyOnce_of_map

-- 2. Backend-Agnostic Operator Specs (Attention, Top-K, KDA, DSA, CSA)
#print axioms VerInf.Spec.OnlineAttention.online_eq_dense
#print axioms VerInf.Spec.TopkSelection.masked_collector_exact_topk
#print axioms VerInf.Spec.TopkSelection.unmasked_padded_slot_emits_oob
#print axioms VerInf.Spec.KdaGeneral.chunkWY_state_eq_seq
#print axioms VerInf.Spec.KdaGeneral.chunkWY_out_eq_seq
#print axioms VerInf.Spec.KdaGeneral.runMultiChunk_eq_seq
#print axioms VerInf.Spec.KdaGeneral.kda_multistep_err_bound
#print axioms VerInf.Spec.DsaEndToEnd.indexer_quant_err_bound
#print axioms VerInf.Spec.DsaEndToEnd.quantized_topk_set_preserved
#print axioms VerInf.Spec.DsaEndToEnd.raw_sparse_mla_endToEnd_of_exactlyOnce
#print axioms VerInf.Spec.Csa.c2_pool_shift_invariant
#print axioms VerInf.Spec.Csa.invRopeVec_fwdRopeVec_cancel
#print axioms VerInf.Spec.Csa.csa_dual_stream_online_eq_joint

-- 3. Multi-Chip Parameterized Axiomatic Weak-Memory Model (PTX / MUSA / Ascend / HIP)
#print axioms VerInf.Backend.Generic.AxiomaticMemoryModel.red_never_sync_acquire
#print axioms VerInf.Backend.Generic.AxiomaticMemoryModel.mbar_double_init_illegal
#print axioms VerInf.Backend.Generic.AxiomaticMemoryModel.mbar_tx_mismatch_illegal
#print axioms VerInf.Backend.Generic.AxiomaticMemoryModel.musa_noflush_cannot_release
#print axioms VerInf.Backend.Generic.AxiomaticMemoryModel.musa_ldg_cannot_acquire
#print axioms VerInf.Backend.Generic.AxiomaticMemoryModel.cert_mp_gpu_safe
#print axioms VerInf.Backend.Generic.AxiomaticMemoryModel.cert_sb_fence_sc_forbids_zero_zero
#print axioms VerInf.Backend.Generic.AxiomaticMemoryModel.cert_iriw_weak_fencesc_permitted
#print axioms VerInf.Backend.Generic.AxiomaticMemoryModel.cert_ascend_cube_vec_safe
#print axioms VerInf.Backend.Generic.AxiomaticMemoryModel.cert_ascend_cube_vec_missing_wait_racy
#print axioms VerInf.Backend.Generic.AxiomaticMemoryModel.cert_ascend_cube_vec_stale_forbidden

-- 4. Generic Explicit-DMA NPU Pipe Machine & Ascend DaVinci (A2/A3/A5) Instantiation
#print axioms VerInf.Backend.Generic.NpuPipeMachine.npu_launch_hasEndToEnd
#print axioms VerInf.Backend.Generic.NpuPipeMachine.pipeBarrier_does_not_clear_mte2_hazard
#print axioms VerInf.Backend.AscendC.DaVinci.NpuPipeInstantiation.ascend_npu_endToEnd
#print axioms VerInf.Backend.AscendC.DaVinci.NpuPipeInstantiation.ascend950_large_ub_passes_a5_rejects_a3
#print axioms VerInf.AscendProtocol.mixEpoch_unbounded_safe
#print axioms VerInf.AscendProtocol.davinciPipe_unbounded_safe
#print axioms VerInf.AscendProtocol.cubePipe_unbounded_safe

-- 5. Triton 3-Stage Lowering Preservation & sm100 PTX Hardware Safety
#print axioms VerInf.Backend.Triton.Ttir.safePreserved_sound
#print axioms VerInf.Backend.Cuda.Ptx.Official.ptxMulLoS32_then_madWideS32_backward_oob
#print axioms VerInf.Backend.Cuda.Ptx.Official.ptxVecLoad_odd_stride_misaligns
#print axioms VerInf.Backend.Cuda.Ptx.Official.execPtxSlice_gridDepWait_first_pdl_safe
#print axioms VerInf.Backend.Cuda.Ptx.Official.stepPtx_ldGlobal_before_pdl_wait_violates
#print axioms VerInf.Backend.Cuda.Ptx.Official.cleanHardwareSafety_implies_all_zero

-- 6. System-Level & Host-Kernel Contracts
#print axioms VerInf.SystemContracts.MultiRankCollective.spmd_collective_skip_deadlocks
#print axioms VerInf.SystemContracts.GraphCacheReplay.graph_cache_key_collision_corrupts_replay
#print axioms VerInf.HostContractSoundness.nonunit_inner_stride_corrupts
#print axioms VerInf.HostContractSoundness.odd_blockdim_breaks_pair_shfl
