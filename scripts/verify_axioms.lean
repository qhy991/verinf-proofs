import VerInf

-- 1. Unified Cross-Backend Contract
#print axioms VerInf.Backend.Contract.ExactlyOnce.unique_writer
#print axioms VerInf.Backend.Contract.exactlyOnce_of_map

-- 2. Backend-Agnostic Operator Specs
#print axioms VerInf.Spec.OnlineAttention.online_eq_dense
#print axioms VerInf.Spec.TopkSelection.masked_collector_exact_topk
#print axioms VerInf.Spec.TopkSelection.unmasked_padded_slot_emits_oob

-- 3. Multi-Chip Parameterized Axiomatic Weak-Memory Model
#print axioms VerInf.Backend.Generic.AxiomaticMemoryModel.red_never_sync_acquire
#print axioms VerInf.Backend.Generic.AxiomaticMemoryModel.mbar_double_init_illegal
#print axioms VerInf.Backend.Generic.AxiomaticMemoryModel.mbar_tx_mismatch_illegal
#print axioms VerInf.Backend.Generic.AxiomaticMemoryModel.musa_noflush_cannot_release
#print axioms VerInf.Backend.Generic.AxiomaticMemoryModel.musa_ldg_cannot_acquire
#print axioms VerInf.Backend.Generic.AxiomaticMemoryModel.cert_mp_gpu_safe
#print axioms VerInf.Backend.Generic.AxiomaticMemoryModel.cert_sb_fence_sc_forbids_zero_zero
#print axioms VerInf.Backend.Generic.AxiomaticMemoryModel.cert_iriw_weak_fencesc_permitted

-- 4. Triton 3-Stage Lowering Preservation & sm100 PTX Hardware Safety
#print axioms VerInf.Backend.Triton.Ttir.safePreserved_sound
#print axioms VerInf.Backend.Cuda.Ptx.Official.ptxMulLoS32_then_madWideS32_backward_oob
#print axioms VerInf.Backend.Cuda.Ptx.Official.ptxVecLoad_odd_stride_misaligns
#print axioms VerInf.Backend.Cuda.Ptx.Official.execPtxSlice_gridDepWait_first_pdl_safe
#print axioms VerInf.Backend.Cuda.Ptx.Official.stepPtx_ldGlobal_before_pdl_wait_violates
#print axioms VerInf.Backend.Cuda.Ptx.Official.cleanHardwareSafety_implies_all_zero

-- 5. System-Level & Host-Kernel Contracts
#print axioms VerInf.SystemContracts.MultiRankCollective.spmd_collective_skip_deadlocks
#print axioms VerInf.SystemContracts.GraphCacheReplay.graph_cache_key_collision_corrupts_replay
#print axioms VerInf.HostContractSoundness.nonunit_inner_stride_corrupts
#print axioms VerInf.HostContractSoundness.odd_blockdim_breaks_pair_shfl
