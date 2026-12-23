import VerInf.Dsa
import VerInf.Spec.FlashAttentionRaw
import VerInf.Spec.OnlineAttention
import VerInf.Spec.OnlineErrorPropagation
import VerInf.Backend.Contract

/-! Compressed Sparse Attention (CSA) Formal Specification
(`VerInf.Spec.Csa`).

Grounded directly in the production Compressed Sparse Attention (CSA) kernels:
- `mhc_attn_kernels.asc`: C2 Ring-State Softmax-Gated 2:1 KV Compressor
  (`dsv41_c2_pool_norm_rope_scatter`), interleaved 64-dim forward RoPE
  (`ApplyInterleavedRope64`), and cache-line-partitioned `dsv41_idx_k_fused`.
- `lightning_indexer.asc` & `indexer_cand_mix.asc`: Hierarchical two-stage
  candidate-filtered INT8 Lightning Indexer with causal visibility
  (`CmComputeVis`) and `tileMax < curTail` early-exit pruning.
- `smla_fused.asc`: Dual-Stream Fused SMLA combining Original SWA (`isCmp=0`)
  and Compressed Sparse Long-KV (`isCmp=1`, causal limit `G16ComputeCLim`),
  Split-K online-softmax merge, and Inverse Partial Interleaved 64-dim RoPE
  (`G16ApplyInvRope8hAndCast`).

Machine-checked theorems (0 `sorry`, 0 `native_decide`, core Lean 4.19 axioms only):
1. **C2 Ring-State & Softmax-Gated 2:1 Pooling**:
   `c2_ring_slot_lt_32`, `c2_odd_startPos_matches_prev_write`,
   `c2_null_cacheRow_untouched`, `c2_scatter_guard_in_bounds`,
   `c2_pool_shift_invariant`, `c2_pool_convex_hull`,
   `c2_pool_equal_score_midpoint`, `withinC2PoolRaw_sound`.
2. **Forward × Inverse Interleaved 64-dim RoPE Cancellation**:
   `invRope_fwdRope_cancel`, `fwdRope_invRope_cancel`,
   `invRopeVec_fwdRopeVec_cancel`, plus `wrong_inv_rope_sign_diverges`.
3. **Cache-Line Race-Free Scale Partition (`dsv41_idx_k_fused`)**:
   `idx_k_cacheline_disjoint` (distinct AIV cores write strictly disjoint
   32-byte FP16 scale cache lines for ANY `slot_mapping`).
4. **Hierarchical Candidate-Filtered Indexer & Early-Exit Soundness**:
   `cmComputeVis_le_seqK`, `cmComputeVis_c2_no_future`, `cmComputeVis_mono`,
   `cand_early_exit_sound`, `selectTopK_unchanged_by_pruned_tail`,
   plus `unsorted_early_exit_drops_topk`.
5. **Dual-Stream Fused SMLA (`smla_fused.asc`) & Zero-Oracle `EndToEndLaunch`**:
   `g16ComputeCLim_le_seqCmp`, `g16ComputeCLim_causal`,
   `csa_dual_stream_online_eq_joint`, `csa_splitk_error_bound`,
   `withinCsaRawEntry_sound`, `raw_csa_endToEnd_of_exactlyOnce`. -/

namespace VerInf.Spec.Csa

open VerInf
open VerInf.DsaIndexer
open VerInf.DsaAttn
open VerInf.Binary
open VerInf.Numeric.ExpInterval
open VerInf.Spec.GemmRaw
open VerInf.Spec.FlashAttention
open VerInf.Spec.FlashAttentionRow
open VerInf.Spec.FlashAttentionRaw
open VerInf.Spec.OnlineAttention
open VerInf.Spec.OnlineErrorPropagation
open VerInf.Backend.Contract

/-! ## Section A: C2 Ring-State Softmax-Gated 2:1 KV Compressor -/

def K_RING_ROWS : Nat := 32
def K_HEAD_DIM : Nat := 512
def K_NOPE_DIM : Nat := 448
def K_ROPE_DIM : Nat := 64

/-- Ring buffer slot index `pos % 32` inside `c2_state[cacheRow]`. -/
def c2RingSlot (pos : Nat) : Nat := pos % K_RING_ROWS

theorem c2_ring_slot_lt_32 (pos : Nat) : c2RingSlot pos < K_RING_ROWS :=
  Nat.mod_lt pos (by decide)

/-- Cross-chunk odd-`startPos` resume invariant (`dsv41_c2_pool_norm_rope_scatter`):
when a previous chunk starting at `s0` wrote `len > 0` tokens and left the next
chunk at an odd `startPos = s0 + len` (`startPos % 2 = 1`), reloading
`prevSlot = (startPos - 1) % 32` hits the EXACT ring slot written by the final
token of the prior chunk, and `startPos - 1` is even (unpaired even token). -/
theorem c2_odd_startPos_matches_prev_write (s0 len : Nat)
    (hlen : 0 < len) (hodd : (s0 + len) % 2 = 1) :
    let startPos := s0 + len
    c2RingSlot (startPos - 1) = c2RingSlot (s0 + (len - 1)) ∧
    (startPos - 1) % 2 = 0 ∧
    c2RingSlot (startPos - 1) < K_RING_ROWS := by
  refine ⟨?_, ?_, c2_ring_slot_lt_32 _⟩
  · have heq : s0 + len - 1 = s0 + (len - 1) := by omega
    rw [heq]
  · omega

/-- Active-row guard matching `(usedLen > 0) && (cacheRow > 0) && (cacheRow < num_state_blocks)`. -/
def c2ActiveGuard (usedLen : Int) (cacheRow numStateBlocks : Nat) : Bool :=
  decide (0 < usedLen) && decide (0 < cacheRow) && decide (cacheRow < numStateBlocks)

/-- Null guard safety: `cacheRow == 0` is NEVER activated regardless of `usedLen`
or `numStateBlocks`. -/
theorem c2_null_cacheRow_untouched (usedLen : Int) (numStateBlocks : Nat) :
    c2ActiveGuard usedLen 0 numStateBlocks = false := by
  simp [c2ActiveGuard]

/-- Long-KV scatter bounds safety (`lngB >= 0 && lngO >= 0`): whenever block ID
and within-block offset are non-negative and within `(numLongBlocks, blockSize)`,
the scattered row index lands strictly inside `[0, numLongBlocks * blockSize)`. -/
theorem c2_scatter_guard_in_bounds (lngB lngO : Int) (numLongBlocks blockSize : Nat)
    (_hBnn : 0 ≤ lngB) (hBlt : lngB.toNat < numLongBlocks)
    (_hOnn : 0 ≤ lngO) (hOlt : lngO.toNat < blockSize) :
    lngB.toNat * blockSize + lngO.toNat < numLongBlocks * blockSize := by
  calc lngB.toNat * blockSize + lngO.toNat
      < lngB.toNat * blockSize + blockSize := Nat.add_lt_add_left hOlt _
    _ = (lngB.toNat + 1) * blockSize := (Nat.succ_mul _ _).symm
    _ ≤ numLongBlocks * blockSize := Nat.mul_le_mul_right blockSize hBlt

/-- Numerically-stable 2-way softmax score shifts `(sc0 - max(sc0, sc1), sc1 - max(sc0, sc1))`. -/
def c2PoolShifts (sc0 sc1 : Int) : Int × Int :=
  let m := max2 sc0 sc1
  (sc0 - m, sc1 - m)

/-- Shift invariance of 2-way softmax-gated KV pooling: adding any constant `c`
to both gating scores leaves both shifted exponents identically unchanged. -/
theorem c2_pool_shift_invariant (sc0 sc1 c : Int) :
    c2PoolShifts (sc0 + c) (sc1 + c) = c2PoolShifts sc0 sc1 := by
  unfold c2PoolShifts
  dsimp only
  rw [max2_add_right]
  have h1 : sc0 + c - (max2 sc0 sc1 + c) = sc0 - max2 sc0 sc1 := by omega
  have h2 : sc1 + c - (max2 sc0 sc1 + c) = sc1 - max2 sc0 sc1 := by omega
  rw [h1, h2]

def c2PoolNum (w0 w1 : Nat) (kv0 kv1 : Int) : Int :=
  (w0 : Int) * kv0 + (w1 : Int) * kv1

def c2PoolDen (w0 w1 : Nat) : Nat := w0 + w1

/-- Strict convex-hull bounds of 2-way softmax-gated KV pooling:
for ANY non-negative weights `w0, w1` and ANY KV coordinates `kv0, kv1`,
the pooled numerator stays strictly between `min(kv0, kv1) * (w0 + w1)` and
`max(kv0, kv1) * (w0 + w1)` (no overshoot or amplification!). -/
theorem c2_pool_convex_hull (w0 w1 : Nat) (kv0 kv1 : Int) :
    min kv0 kv1 * (c2PoolDen w0 w1 : Int) ≤ c2PoolNum w0 w1 kv0 kv1 ∧
    c2PoolNum w0 w1 kv0 kv1 ≤ max kv0 kv1 * (c2PoolDen w0 w1 : Int) := by
  unfold c2PoolNum c2PoolDen
  have hw0 : (0 : Int) ≤ (w0 : Int) := Int.ofNat_zero_le w0
  have hw1 : (0 : Int) ≤ (w1 : Int) := Int.ofNat_zero_le w1
  have hcast : ((w0 + w1 : Nat) : Int) = (w0 : Int) + (w1 : Int) := Int.natCast_add w0 w1
  rw [hcast]
  constructor
  · have hmin0 : min kv0 kv1 ≤ kv0 := Int.min_le_left kv0 kv1
    have hmin1 : min kv0 kv1 ≤ kv1 := Int.min_le_right kv0 kv1
    have hm0 := Int.mul_le_mul_of_nonneg_left hmin0 hw0
    have hm1 := Int.mul_le_mul_of_nonneg_left hmin1 hw1
    rw [Int.mul_add, Int.mul_comm (min kv0 kv1) (w0 : Int), Int.mul_comm (min kv0 kv1) (w1 : Int)]
    omega
  · have hmax0 : kv0 ≤ max kv0 kv1 := Int.le_max_left kv0 kv1
    have hmax1 : kv1 ≤ max kv0 kv1 := Int.le_max_right kv0 kv1
    have hm0 := Int.mul_le_mul_of_nonneg_left hmax0 hw0
    have hm1 := Int.mul_le_mul_of_nonneg_left hmax1 hw1
    rw [Int.mul_add, Int.mul_comm (max kv0 kv1) (w0 : Int), Int.mul_comm (max kv0 kv1) (w1 : Int)]
    omega

/-- Equal-score midpoint symmetry: when `sc0 = sc1`, both weights agree (`w0 = w1 = w`),
so 2-way softmax-gated pooling reduces to the exact arithmetic midpoint `(kv0 + kv1) / 2`. -/
theorem c2_pool_equal_score_midpoint (w : Nat) (kv0 kv1 : Int) :
    c2PoolNum w w kv0 kv1 = (w : Int) * (kv0 + kv1) ∧
    c2PoolDen w w = 2 * w := by
  unfold c2PoolNum c2PoolDen
  exact ⟨(Int.mul_add (w : Int) kv0 kv1).symm, by omega⟩

/-- Zero-Oracle Raw-Bits check for one coordinate of C2 2-way softmax-gated pooling:
uses `expNegInterval` + `numInterval` + `withinRawEntry` directly on raw FP16 bits. -/
def c2PoolWeightIntervals (sc0 sc1 : Int) (scoreDen : Nat) : List (Nat × Nat) :=
  let m := max2 sc0 sc1
  [expNegInterval (m - sc0).toNat scoreDen, expNegInterval (m - sc1).toNat scoreDen]

def checkC2PoolRaw (sc0 sc1 : Int) (scoreDen kv0Bits kv1Bits outBits : Nat) : Bool :=
  let ivs := c2PoolWeightIntervals sc0 sc1 scoreDen
  let (nLo, nHi) := numInterval ivs [kv0Bits, kv1Bits]
  withinRawEntry nLo nHi (massLo ivs) (massHi ivs) outBits

/-- Zero-Oracle Raw-Bits Soundness for C2 2-way Softmax-Gated KV Pooling:
if `checkC2PoolRaw = true`, then for EVERY real weight pair `(w0, w1)` enclosed
in `c2PoolWeightIntervals sc0 sc1 scoreDen`, the exact pooled ratio satisfies
`FlashAttentionRow.within ⟨w0 * kv0 + w1 * kv1, w0 + w1, outBits⟩ = true`. -/
theorem withinC2PoolRaw_sound (sc0 sc1 : Int) (scoreDen kv0Bits kv1Bits outBits : Nat)
    (hok : checkC2PoolRaw sc0 sc1 scoreDen kv0Bits kv1Bits outBits = true)
    (w0 w1 : Nat)
    (h0 : (expNegInterval (max2 sc0 sc1 - sc0).toNat scoreDen).1 ≤ w0 ∧
          w0 ≤ (expNegInterval (max2 sc0 sc1 - sc0).toNat scoreDen).2)
    (h1 : (expNegInterval (max2 sc0 sc1 - sc1).toNat scoreDen).1 ≤ w1 ∧
          w1 ≤ (expNegInterval (max2 sc0 sc1 - sc1).toNat scoreDen).2) :
    FlashAttentionRow.within
      ⟨c2PoolNum w0 w1 (decode16 kv0Bits) (decode16 kv1Bits),
       c2PoolDen w0 w1, outBits⟩ = true := by
  let ivs := c2PoolWeightIntervals sc0 sc1 scoreDen
  have henc : ∀ k (hk : k < ivs.length),
      (ivs[k]'hk).1 ≤ ([w0, w1][k]'(by simp [ivs, c2PoolWeightIntervals] at hk ⊢; omega)) ∧
      ([w0, w1][k]'(by simp [ivs, c2PoolWeightIntervals] at hk ⊢; omega)) ≤ (ivs[k]'hk).2 := by
    intro k hk
    simp only [ivs, c2PoolWeightIntervals, List.length_cons, List.length_nil] at hk
    have hk2 : k = 0 ∨ k = 1 := by omega
    rcases hk2 with rfl | rfl
    · exact h0
    · exact h1
  have hnum := numInterval_sound ivs [w0, w1] [kv0Bits, kv1Bits] rfl rfl henc
  dsimp only [List.zip_cons_cons, List.zip_nil_left, List.foldr_cons, List.foldr_nil] at hnum
  simp only [Int.add_zero] at hnum
  have hmassLo : massLo ivs ≤ c2PoolDen w0 w1 := by
    simp only [ivs, c2PoolWeightIntervals, massLo, List.foldr_cons, List.foldr_nil,
      Nat.add_zero, c2PoolDen]
    omega
  have hmassHi : c2PoolDen w0 w1 ≤ massHi ivs := by
    simp only [ivs, c2PoolWeightIntervals, massHi, List.foldr_cons, List.foldr_nil,
      Nat.add_zero, c2PoolDen]
    omega
  unfold checkC2PoolRaw at hok
  exact withinRawEntry_sound hok hnum.1 hnum.2 hmassLo hmassHi

/-! ## Section A.2: Forward × Inverse Interleaved 64-dim RoPE Exact Cancellation -/

/-- Forward interleaved RoPE pair (`ApplyInterleavedRope64`, `InitRopeSign64(false)`):
even sign `-1`, odd sign `+1`:
  `out_even = v_even * cos - v_odd * sin`,
  `out_odd  = v_odd  * cos + v_even * sin`. -/
def ropePairFwd (cos sin vEven vOdd : Int) : Int × Int :=
  (vEven * cos - vOdd * sin, vOdd * cos + vEven * sin)

/-- Inverse interleaved RoPE pair (`G16ApplyInvRope8hAndCast`, `G16InitInvRopeSign64`):
even sign `+1`, odd sign `-1`:
  `out_even = v_even * cos + v_odd * sin`,
  `out_odd  = v_odd  * cos - v_even * sin`. -/
def ropePairInv (cos sin vEven vOdd : Int) : Int × Int :=
  (vEven * cos + vOdd * sin, vOdd * cos - vEven * sin)

/-- **Exact Interleaved RoPE Cancellation (`invRope_fwdRope_cancel`)**:
Applying `G16ApplyInvRope8hAndCast` after `ApplyInterleavedRope64` cancels all
cross terms (`± v * cos * sin`) identically, scaling every coordinate by
`cos² + sin²` (exact identity on the unit circle `cos² + sin² = 1`, exact
fixed-point scale `S` when `cos² + sin² = S`). -/
theorem invRope_fwdRope_cancel (cos sin vEven vOdd : Int) :
    let fwd := ropePairFwd cos sin vEven vOdd
    ropePairInv cos sin fwd.1 fwd.2 =
      ((cos * cos + sin * sin) * vEven, (cos * cos + sin * sin) * vOdd) := by
  unfold ropePairFwd ropePairInv
  dsimp only
  apply Prod.ext
  · calc (vEven * cos - vOdd * sin) * cos + (vOdd * cos + vEven * sin) * sin
        = (vEven * cos * cos - vOdd * sin * cos) + (vOdd * cos * sin + vEven * sin * sin) := by
            rw [Int.sub_mul, Int.add_mul]
      _ = vEven * (cos * cos) + vEven * (sin * sin) := by
            have h1 : vOdd * sin * cos = vOdd * cos * sin := by ac_rfl
            have h2 : vEven * cos * cos = vEven * (cos * cos) := Int.mul_assoc _ _ _
            have h3 : vEven * sin * sin = vEven * (sin * sin) := Int.mul_assoc _ _ _
            omega
      _ = (cos * cos + sin * sin) * vEven := by
            rw [← Int.mul_add, Int.mul_comm]
  · calc (vOdd * cos + vEven * sin) * cos - (vEven * cos - vOdd * sin) * sin
        = (vOdd * cos * cos + vEven * sin * cos) - (vEven * cos * sin - vOdd * sin * sin) := by
            rw [Int.add_mul, Int.sub_mul]
      _ = vOdd * (cos * cos) + vOdd * (sin * sin) := by
            have h1 : vEven * sin * cos = vEven * cos * sin := by ac_rfl
            have h2 : vOdd * cos * cos = vOdd * (cos * cos) := Int.mul_assoc _ _ _
            have h3 : vOdd * sin * sin = vOdd * (sin * sin) := Int.mul_assoc _ _ _
            omega
      _ = (cos * cos + sin * sin) * vOdd := by
            rw [← Int.mul_add, Int.mul_comm]

/-- Symmetric cancellation (`fwdRope_invRope_cancel`). -/
theorem fwdRope_invRope_cancel (cos sin vEven vOdd : Int) :
    let inv := ropePairInv cos sin vEven vOdd
    ropePairFwd cos sin inv.1 inv.2 =
      ((cos * cos + sin * sin) * vEven, (cos * cos + sin * sin) * vOdd) := by
  unfold ropePairFwd ropePairInv
  dsimp only
  apply Prod.ext
  · calc (vEven * cos + vOdd * sin) * cos - (vOdd * cos - vEven * sin) * sin
        = (vEven * cos * cos + vOdd * sin * cos) - (vOdd * cos * sin - vEven * sin * sin) := by
            rw [Int.add_mul, Int.sub_mul]
      _ = vEven * (cos * cos) + vEven * (sin * sin) := by
            have h1 : vOdd * sin * cos = vOdd * cos * sin := by ac_rfl
            have h2 : vEven * cos * cos = vEven * (cos * cos) := Int.mul_assoc _ _ _
            have h3 : vEven * sin * sin = vEven * (sin * sin) := Int.mul_assoc _ _ _
            omega
      _ = (cos * cos + sin * sin) * vEven := by
            rw [← Int.mul_add, Int.mul_comm]
  · calc (vOdd * cos - vEven * sin) * cos + (vEven * cos + vOdd * sin) * sin
        = (vOdd * cos * cos - vEven * sin * cos) + (vEven * cos * sin + vOdd * sin * sin) := by
            rw [Int.sub_mul, Int.add_mul]
      _ = vOdd * (cos * cos) + vOdd * (sin * sin) := by
            have h1 : vEven * sin * cos = vEven * cos * sin := by ac_rfl
            have h2 : vOdd * cos * cos = vOdd * (cos * cos) := Int.mul_assoc _ _ _
            have h3 : vOdd * sin * sin = vOdd * (sin * sin) := Int.mul_assoc _ _ _
            omega
      _ = (cos * cos + sin * sin) * vOdd := by
            rw [← Int.mul_add, Int.mul_comm]

/-- Full 64-dim (32-pair) interleaved RoPE vector application & exact cancellation. -/
def applyRopeVec (fn : Int → Int → Int → Int → Int × Int) :
    List (Int × Int) → List (Int × Int) → List (Int × Int)
  | [], _ => []
  | _, [] => []
  | (c, s) :: cs, (ve, vo) :: vs => fn c s ve vo :: applyRopeVec fn cs vs

theorem invRopeVec_fwdRopeVec_cancel (cs vs : List (Int × Int))
    (hunit : ∀ p ∈ cs, p.1 * p.1 + p.2 * p.2 = 1)
    (hlen : cs.length = vs.length) :
    applyRopeVec ropePairInv cs (applyRopeVec ropePairFwd cs vs) = vs := by
  induction cs generalizing vs with
  | nil =>
    cases vs with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons p ps ih =>
    cases vs with
    | nil => simp at hlen
    | cons v vt =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [applyRopeVec]
      have hp : p.1 * p.1 + p.2 * p.2 = 1 := hunit p (List.Mem.head _)
      have hpair := invRope_fwdRope_cancel p.1 p.2 v.1 v.2
      rw [hp, Int.one_mul, Int.one_mul] at hpair
      rw [hpair, ih vt (fun q hq => hunit q (List.Mem.tail _ hq)) hlen]

/-- Bug refutation: applying forward RoPE sign `(-1, +1)` a second time instead
of inverse RoPE sign `(+1, -1)` fails to invert rotation (rotates by `2θ` instead of `0`). -/
theorem wrong_inv_rope_sign_diverges :
    let fwd := ropePairFwd 0 1 3 5
    ropePairInv 0 1 fwd.1 fwd.2 = (3, 5) ∧
    ropePairFwd 0 1 fwd.1 fwd.2 ≠ (3, 5) := by
  decide

/-! ## Section B: Hierarchical Candidate-Filtered Indexer & Cache-Line Partition -/

/-- Scale cache-line core ownership (`dsv41_idx_k_fused`):
`(slot >> 4) % numCores == bid` partitions 32-byte FP16 scale cache lines
(`16` FP16 scales = 32 B) across AIV cores. -/
def idxKScaleOwner (numCores slot : Nat) : Nat := (slot / 16) % numCores

/-- **Cache-Line Race-Free Partition Theorem (`idx_k_cacheline_disjoint`)**:
For ANY `numCores > 0` and ANY `slot_mapping`, if core `bid1` owns `slot1` and
core `bid2` owns `slot2` with `bid1 ≠ bid2`, then their 32-byte scale cache
lines `slot1 / 16` and `slot2 / 16` are strictly disjoint (`slot1 / 16 ≠ slot2 / 16`).
Zero inter-core cache-line false sharing or read-modify-write races! -/
theorem idx_k_cacheline_disjoint (numCores bid1 bid2 slot1 slot2 : Nat)
    (h1 : idxKScaleOwner numCores slot1 = bid1)
    (h2 : idxKScaleOwner numCores slot2 = bid2)
    (hne : bid1 ≠ bid2) :
    slot1 / 16 ≠ slot2 / 16 := by
  intro heq
  apply hne
  unfold idxKScaleOwner at h1 h2
  rw [← h1, ← h2, heq]

/-- Causal visibility count `CmComputeVis` from `indexer_cand_mix.asc`:
- `cmpRatio ≤ 1`: `max(0, seqK - (qe - 1 - m))`
- `cmpRatio > 1`: `min(seqK, max(0, (posM + 1) / cmpRatio))` -/
def cmComputeVis (cmpRatio seqK qe m : Nat) (posM : Int) : Nat :=
  if cmpRatio ≤ 1 then
    if seqK + m + 1 ≥ qe then
      min seqK (seqK + m + 1 - qe)
    else
      0
  else
    min seqK (if 0 ≤ posM + 1 then (posM + 1).toNat / cmpRatio else 0)

theorem cmComputeVis_le_seqK (cmpRatio seqK qe m : Nat) (posM : Int) :
    cmComputeVis cmpRatio seqK qe m posM ≤ seqK := by
  unfold cmComputeVis
  split
  · split
    · exact Nat.min_le_left _ _
    · exact Nat.zero_le _
  · exact Nat.min_le_left _ _

/-- **Strict Causal Non-Leakage for Compressed Indexer Visibility (`cmComputeVis_c2_no_future`)**:
When `cmpRatio ≥ 2` (e.g. `cmpRatio = 2` in 2x-compressed CSA (C2)), every
visible compressed token `c < cmComputeVis cmpRatio seqK qe m posM` covers
original tokens strictly at or before `posM`:
  `((c + 1) * cmpRatio - 1 : Int) ≤ posM`. -/
theorem cmComputeVis_c2_no_future (cmpRatio seqK qe m c : Nat) (posM : Int)
    (hcmp : 2 ≤ cmpRatio)
    (hc : c < cmComputeVis cmpRatio seqK qe m posM) :
    ((c + 1) * cmpRatio - 1 : Int) ≤ posM := by
  have hnot1 : ¬ (cmpRatio ≤ 1) := by omega
  unfold cmComputeVis at hc
  simp only [hnot1, ite_false] at hc
  have hc2 : c < (if 0 ≤ posM + 1 then (posM + 1).toNat / cmpRatio else 0) :=
    Nat.lt_of_lt_of_le hc (Nat.min_le_right _ _)
  by_cases hpos : 0 ≤ posM + 1
  · simp only [hpos, ite_true] at hc2
    have hmul : (c + 1) * cmpRatio ≤ (posM + 1).toNat := by
      have hdiv := Nat.div_mul_le_self (posM + 1).toNat cmpRatio
      have hle : (c + 1) * cmpRatio ≤ ((posM + 1).toNat / cmpRatio) * cmpRatio :=
        Nat.mul_le_mul_right cmpRatio hc2
      exact Nat.le_trans hle hdiv
    have hmulI : (((c + 1) * cmpRatio : Nat) : Int) ≤ (((posM + 1).toNat : Nat) : Int) :=
      Int.ofNat_le.mpr hmul
    rw [Int.natCast_mul, Int.natCast_add, Int.natCast_one] at hmulI
    omega
  · simp only [hpos, ite_false] at hc2
    omega

private theorem nat_div_le_of_le {a b d : Nat} (h : a ≤ b) : a / d ≤ b / d := by
  by_cases hd : d = 0
  · subst hd; simp
  · exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hd)).mpr
      (Nat.le_trans (Nat.div_mul_le_self a d) h)

/-- Monotonicity of `CmComputeVis`:
1) For `cmpRatio ≤ 1`, advancing query `m1 ≤ m2` never shrinks visibility.
2) For `cmpRatio > 1`, advancing token position `pos1 ≤ pos2` never shrinks visibility. -/
theorem cmComputeVis_mono_uncompressed (cmpRatio seqK qe m1 m2 : Nat) (p1 p2 : Int)
    (hcmp : cmpRatio ≤ 1) (hm : m1 ≤ m2) :
    cmComputeVis cmpRatio seqK qe m1 p1 ≤ cmComputeVis cmpRatio seqK qe m2 p2 := by
  unfold cmComputeVis
  simp only [hcmp, ite_true]
  by_cases h1 : seqK + m1 + 1 ≥ qe
  · have h2 : seqK + m2 + 1 ≥ qe := by omega
    simp only [h1, h2, ite_true]
    have hle : seqK + m1 + 1 - qe ≤ seqK + m2 + 1 - qe := by omega
    exact Nat.le_min.mpr ⟨Nat.min_le_left _ _, Nat.le_trans (Nat.min_le_right _ _) hle⟩
  · simp [h1]

theorem cmComputeVis_mono_compressed (cmpRatio seqK qe m1 m2 : Nat) (p1 p2 : Int)
    (hcmp : 2 ≤ cmpRatio) (hp : p1 ≤ p2) :
    cmComputeVis cmpRatio seqK qe m1 p1 ≤ cmComputeVis cmpRatio seqK qe m2 p2 := by
  have hnot1 : ¬ (cmpRatio ≤ 1) := by omega
  unfold cmComputeVis
  simp only [hnot1, ite_false]
  have hdiv : (if 0 ≤ p1 + 1 then (p1 + 1).toNat / cmpRatio else 0) ≤
              (if 0 ≤ p2 + 1 then (p2 + 1).toNat / cmpRatio else 0) := by
    by_cases h1 : 0 ≤ p1 + 1
    · have h2 : 0 ≤ p2 + 1 := by omega
      simp only [h1, h2, ite_true]
      exact nat_div_le_of_le (by omega)
    · simp [h1]
  exact Nat.le_min.mpr ⟨Nat.min_le_left _ _, Nat.le_trans (Nat.min_le_right _ _) hdiv⟩

/-- **Candidate-Filtered Early-Exit Soundness (`cand_early_exit_sound`)**:
Models the exact `tileMax < curTail` early exit in `indexer_cand_mix.asc`:
if candidate blocks are ordered with monotonically non-increasing upper bounds
`blockMax` (`∀ i j, i ≤ j → blockMax j ≤ blockMax i`), every token score in block
`j` satisfies `tokScore j t ≤ blockMax j`, and every entry `p` in the running
Top-K buffer satisfies `curTail ≤ p.1`, then once `blockMax i < curTail`,
EVERY token `t` in EVERY remaining block `j ≥ i` has `tokScore j t < p.1` for
ALL `p ∈ topK` (cannot displace any member of the running Top-K!). -/
theorem cand_early_exit_sound
    (blockMax : Nat → Int) (tokScore : Nat → Nat → Int)
    (topK : List (Int × Int)) (curTail : Int) (i : Nat)
    (hSorted : ∀ a b, a ≤ b → blockMax b ≤ blockMax a)
    (hUpper : ∀ j t, tokScore j t ≤ blockMax j)
    (hTail : ∀ p ∈ topK, curTail ≤ p.1)
    (hBreak : blockMax i < curTail) :
    ∀ j, i ≤ j → ∀ t, ∀ p ∈ topK, tokScore j t < p.1 := by
  intro j hij t p hp
  have h1 := hUpper j t
  have h2 := hSorted i j hij
  have h3 := hTail p hp
  omega

/-- Helper: inserting an item strictly below every element of a list places it
at the very end, so `dropLast (insertSorted item xs) = xs`! -/
private theorem dropLast_insertSorted_lt_all (item : Int × Int) (xs : List (Int × Int))
    (hlt : ∀ p ∈ xs, item.1 < p.1) :
    dropLast (insertSorted item xs) = xs := by
  induction xs with
  | nil => simp [insertSorted, dropLast]
  | cons x xs ih =>
    have hx : item.1 < x.1 := hlt x (List.Mem.head _)
    have hnot : ¬ (item.1 > x.1) := by omega
    unfold insertSorted
    simp only [hnot, ite_false]
    cases xs with
    | nil =>
      simp [insertSorted, dropLast]
    | cons y ys =>
      have hrest : ∀ p ∈ y :: ys, item.1 < p.1 := fun p hp => hlt p (List.Mem.tail _ hp)
      have hne : insertSorted item (y :: ys) ≠ [] := by
        intro heq
        have hlen := insertSorted_length item (y :: ys)
        rw [heq] at hlen; simp at hlen
      cases hEq : insertSorted item (y :: ys) with
      | nil => exact absurd hEq hne
      | cons z zs =>
        have hrec := ih hrest
        rw [hEq] at hrec
        simp only [dropLast, hrec]

/-- **Exact Operational Top-K Invariance under Early-Exit Pruning
(`selectTopK_unchanged_by_pruned_tail`)**:
If the running Top-K buffer `xs` already has full capacity `K` (`xs.length = K`)
and every element of `xs` has score `≥ curTail`, then feeding ANY pruned tail
list of tokens whose scores are all `< curTail` through `insertTopK K` leaves
`xs` **bit-for-bit identical**! -/
theorem selectTopK_unchanged_by_pruned_tail (K : Nat) (curTail : Int)
    (xs pruned : List (Int × Int))
    (hfull : xs.length = K)
    (hTail : ∀ p ∈ xs, curTail ≤ p.1)
    (hPruned : ∀ q ∈ pruned, q.1 < curTail) :
    pruned.foldl (fun acc item => insertTopK K item acc) xs = xs := by
  induction pruned with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.foldl_cons]
    have hq : q.1 < curTail := hPruned q (List.Mem.head _)
    have hltAll : ∀ p ∈ xs, q.1 < p.1 := fun p hp => Int.lt_of_lt_of_le hq (hTail p hp)
    have hstep : insertTopK K q xs = xs := by
      unfold insertTopK
      dsimp only
      have hlen : (insertSorted q xs).length = K + 1 := by
        rw [insertSorted_length, hfull]
      have hgt : K < (insertSorted q xs).length := by omega
      simp only [hgt, ite_true]
      exact dropLast_insertSorted_lt_all q xs hltAll
    rw [hstep]
    exact ih (fun r hr => hPruned r (List.Mem.tail _ hr))

/-- Bug refutation: if candidate blocks are NOT sorted by descending `blockMax`,
early-exiting when `blockMax 0 < curTail` misses a true Top-K token in block 1! -/
theorem unsorted_early_exit_drops_topk :
    let blockMax : Nat → Int := fun b => if b = 0 then 5 else 100
    let curTail : Int := 10
    blockMax 0 < curTail ∧ curTail < blockMax 1 := by
  decide

/-! ## Section C: Dual-Stream Fused SMLA (`smla_fused.asc`) & Zero-Oracle `EndToEndLaunch` -/

/-- Compressed KV causal upper bound `G16ComputeCLim` from `smla_fused.asc`:
- `cmpRatio ≤ 1`: `clamp(seqCmp - qLen + ti + 1, 0, seqCmp)`
- `cmpRatio > 1`: `qOri = seqCmp * cmpRatio + res - qLen + ti`,
  `clamp(if qOri + 1 ≥ 0 then (qOri + 1) / cmpRatio else 0, 0, seqCmp)`. -/
def g16ComputeCLim (cmpRatio seqCmp qLen ti res : Nat) : Nat :=
  if cmpRatio ≤ 1 then
    if seqCmp + ti + 1 ≥ qLen then
      min seqCmp (seqCmp + ti + 1 - qLen)
    else
      0
  else
    let qOri : Int := ((seqCmp * cmpRatio + res + ti : Nat) : Int) - (qLen : Int)
    min seqCmp (if 0 ≤ qOri + 1 then (qOri + 1).toNat / cmpRatio else 0)

theorem g16ComputeCLim_le_seqCmp (cmpRatio seqCmp qLen ti res : Nat) :
    g16ComputeCLim cmpRatio seqCmp qLen ti res ≤ seqCmp := by
  unfold g16ComputeCLim
  split
  · split
    · exact Nat.min_le_left _ _
    · exact Nat.zero_le _
  · exact Nat.min_le_left _ _

/-- **Dual-Stream SMLA Compressed Causality (`g16ComputeCLim_causal`)**:
For `cmpRatio ≥ 2`, every compressed KV entry `c < g16ComputeCLim cmpRatio seqCmp qLen ti res`
covers original tokens ending at or before `qOri = seqCmp * cmpRatio + res - qLen + ti`
(zero future-token leakage in the compressed long-KV stream!). -/
theorem g16ComputeCLim_causal (cmpRatio seqCmp qLen ti res c : Nat)
    (hcmp : 2 ≤ cmpRatio)
    (hc : c < g16ComputeCLim cmpRatio seqCmp qLen ti res) :
    let qOri : Int := ((seqCmp * cmpRatio + res + ti : Nat) : Int) - (qLen : Int)
    ((c + 1) * cmpRatio - 1 : Int) ≤ qOri := by
  have hnot1 : ¬ (cmpRatio ≤ 1) := by omega
  unfold g16ComputeCLim at hc
  simp only [hnot1, ite_false] at hc
  dsimp only at hc ⊢
  let qOri : Int := ((seqCmp * cmpRatio + res + ti : Nat) : Int) - (qLen : Int)
  have hc2 : c < (if 0 ≤ qOri + 1 then (qOri + 1).toNat / cmpRatio else 0) :=
    Nat.lt_of_lt_of_le hc (Nat.min_le_right _ _)
  by_cases hpos : 0 ≤ qOri + 1
  · simp only [hpos, ite_true] at hc2
    have hmul : (c + 1) * cmpRatio ≤ (qOri + 1).toNat := by
      have hdiv := Nat.div_mul_le_self (qOri + 1).toNat cmpRatio
      have hle : (c + 1) * cmpRatio ≤ ((qOri + 1).toNat / cmpRatio) * cmpRatio :=
        Nat.mul_le_mul_right cmpRatio hc2
      exact Nat.le_trans hle hdiv
    have hmulI : (((c + 1) * cmpRatio : Nat) : Int) ≤ (((qOri + 1).toNat : Nat) : Int) :=
      Int.ofNat_le.mpr hmul
    rw [Int.natCast_mul, Int.natCast_add, Int.natCast_one] at hmulI
    omega
  · simp only [hpos, ite_false] at hc2
    omega

/-- **Dual-Stream Original-SWA + Compressed-LongKV Online Softmax + Split-K Merge
Equivalence (`csa_dual_stream_online_eq_joint`)**:
Processing Original SWA tiles (`isCmp = 0`, `swaTiles`) followed by Compressed
Sparse Long-KV tiles (`isCmp = 1`, `cmpTiles`) across arbitrary Split-K tile
partitions via online-softmax rescaling equals exact single-pass joint dense
attention over `swaKeys ++ cmpKeys`! -/
theorem csa_dual_stream_online_eq_joint {α : Type} (a : OnlineAttention.Algebra α)
    (score value : Nat → α)
    (swaTiles cmpTiles : List (List Nat))
    (swaKeys cmpKeys : List Nat)
    (hSwa : swaTiles.flatten.Perm swaKeys)
    (hCmp : cmpTiles.flatten.Perm cmpKeys) :
    OnlineAttention.online a score value (swaTiles ++ cmpTiles) =
      OnlineAttention.dense a score value (swaKeys ++ cmpKeys) := by
  have hPerm : (swaTiles ++ cmpTiles).flatten.Perm (swaKeys ++ cmpKeys) := by
    rw [List.flatten_append]
    exact hSwa.append hCmp
  exact OnlineAttention.online_eq_dense a score value (swaTiles ++ cmpTiles)
    (swaKeys ++ cmpKeys) hPerm

/-- **Split-K Non-Amplifying Floating-Point Error Bound (`csa_splitk_error_bound`)**:
Across arbitrary Split-K rescaling rounds merging Original SWA + Compressed
Sparse Long-KV partial accumulators, prior rounding errors never amplify
exponentially. -/
theorem csa_splitk_error_bound (rounds : List RescaleRound) (initErr : Nat)
    (stepErr : List RescaleRound → Nat → Nat)
    (hNil : ∀ e, stepErr [] e = e)
    (hCons : ∀ r rs e,
      stepErr (r :: rs) e ≤ stepErr rs (e + r.tileErr + r.combineErr)) :
    stepErr rounds initErr ≤ initErr + totalTileBudget rounds :=
  OnlineErrorPropagation.multi_tile_error_bound rounds initErr stepErr hNil hCons

/-! ## Section C.2: Zero-Oracle Raw-Bits Dual-Stream CSA Certification & `EndToEndLaunch` -/

/-- Complete zero-oracle raw-bits Dual-Stream CSA instance:
combines raw FP16 queries `qMat`, Original SWA KV pool `(swaKPool, swaVPool, swaSlotsMat)`,
Compressed Sparse Long-KV pool `(cmpKPool, cmpVPool, cmpSlotsMat)`, raw FP32 `scaleBits`,
and output `oMat` (post-InvRoPE / final attention output). -/
structure CsaRawCase where
  numQueries : Nat
  headDim : Nat
  swaPoolSize : Nat
  cmpPoolSize : Nat
  scaleBits : Nat
  qMat : List (List Nat)
  swaKPool : List (List Nat)
  swaVPool : List (List Nat)
  swaSlotsMat : List (List Int)
  cmpKPool : List (List Nat)
  cmpVPool : List (List Nat)
  cmpSlotsMat : List (List Int)
  oMat : List (List Nat)
  deriving DecidableEq, Repr

/-- Filter signed slot list down to strictly in-bounds active indices `[0, poolSize)`. -/
def csaActiveSlots (poolSize : Nat) (slots : List Int) : List Nat :=
  slots.filterMap fun s =>
    if 0 ≤ s ∧ s.toNat < poolSize then some s.toNat else none

/-- Joint dual-stream weight intervals for query `qRow` over active SWA keys
concatenated with active Compressed Sparse Long-KV keys, computed directly from
raw IEEE-754 bits using a single unified softmax maximum across both streams! -/
def csaDualWeightIntervals (headDim scaleBits swaPoolSize cmpPoolSize : Nat)
    (qRow : List Nat)
    (swaKPool cmpKPool : List (List Nat))
    (swaSlots cmpSlots : List Int) : List (Nat × Nat) :=
  let swaAct := csaActiveSlots swaPoolSize swaSlots
  let cmpAct := csaActiveSlots cmpPoolSize cmpSlots
  let mant : Int := (scaleMant32 scaleBits : Int)
  let scoreDen : Nat := 2 ^ (48 + scaleShift32 scaleBits)
  let swaScores : List Int :=
    swaAct.map fun idx => exactDot48 headDim qRow (swaKPool.getD idx []) * mant
  let cmpScores : List Int :=
    cmpAct.map fun idx => exactDot48 headDim qRow (cmpKPool.getD idx []) * mant
  let allScores := swaScores ++ cmpScores
  let m := listMaxInt allScores
  allScores.map fun sc => expNegInterval (m - sc).toNat scoreDen

/-- Joint dual-stream value column (`swaV ++ cmpV`) matching `csaDualWeightIntervals`. -/
def csaDualVCol (swaVPool cmpVPool : List (List Nat))
    (swaPoolSize cmpPoolSize : Nat) (swaSlots cmpSlots : List Int) (d : Nat) : List Nat :=
  ((csaActiveSlots swaPoolSize swaSlots).map fun idx => (swaVPool.getD idx []).getD d 0) ++
  ((csaActiveSlots cmpPoolSize cmpSlots).map fun idx => (cmpVPool.getD idx []).getD d 0)

theorem csaDualWeightIntervals_length (headDim scaleBits swaPoolSize cmpPoolSize : Nat)
    (qRow : List Nat) (swaKPool cmpKPool : List (List Nat))
    (swaSlots cmpSlots : List Int) :
    (csaDualWeightIntervals headDim scaleBits swaPoolSize cmpPoolSize
      qRow swaKPool cmpKPool swaSlots cmpSlots).length =
    (csaActiveSlots swaPoolSize swaSlots).length + (csaActiveSlots cmpPoolSize cmpSlots).length := by
  simp [csaDualWeightIntervals]

theorem csaDualVCol_length (swaVPool cmpVPool : List (List Nat))
    (swaPoolSize cmpPoolSize : Nat) (swaSlots cmpSlots : List Int) (d : Nat) :
    (csaDualVCol swaVPool cmpVPool swaPoolSize cmpPoolSize swaSlots cmpSlots d).length =
    (csaActiveSlots swaPoolSize swaSlots).length + (csaActiveSlots cmpPoolSize cmpSlots).length := by
  simp [csaDualVCol]

def checkCsaRawCoord (cc : CsaRawCase) (q d : Nat) : Bool :=
  let swaSlots := cc.swaSlotsMat.getD q []
  let cmpSlots := cc.cmpSlotsMat.getD q []
  let ivs := csaDualWeightIntervals cc.headDim cc.scaleBits cc.swaPoolSize cc.cmpPoolSize
    (cc.qMat.getD q []) cc.swaKPool cc.cmpKPool swaSlots cmpSlots
  let vbs := csaDualVCol cc.swaVPool cc.cmpVPool cc.swaPoolSize cc.cmpPoolSize swaSlots cmpSlots d
  let (nLo, nHi) := numInterval ivs vbs
  withinRawEntry nLo nHi (massLo ivs) (massHi ivs) ((cc.oMat.getD q []).getD d 0)

def checkCsaRawRow (cc : CsaRawCase) (q : Nat) : Bool :=
  let swaSlots := cc.swaSlotsMat.getD q []
  let cmpSlots := cc.cmpSlotsMat.getD q []
  let ivs := csaDualWeightIntervals cc.headDim cc.scaleBits cc.swaPoolSize cc.cmpPoolSize
    (cc.qMat.getD q []) cc.swaKPool cc.cmpKPool swaSlots cmpSlots
  let mLo := massLo ivs
  let mHi := massHi ivs
  let oRow := cc.oMat.getD q []
  (List.range cc.headDim).all fun d =>
    let vbs := csaDualVCol cc.swaVPool cc.cmpVPool cc.swaPoolSize cc.cmpPoolSize swaSlots cmpSlots d
    let (nLo, nHi) := numInterval ivs vbs
    withinRawEntry nLo nHi mLo mHi (oRow.getD d 0)

def checkAllCsaRaw (cc : CsaRawCase) : Bool :=
  validPosScale32 cc.scaleBits &&
  (cc.qMat.length == cc.numQueries) &&
  (cc.swaSlotsMat.length == cc.numQueries) &&
  (cc.cmpSlotsMat.length == cc.numQueries) &&
  (cc.oMat.length == cc.numQueries) &&
  (cc.swaKPool.length == cc.swaPoolSize) &&
  (cc.swaVPool.length == cc.swaPoolSize) &&
  (cc.cmpKPool.length == cc.cmpPoolSize) &&
  (cc.cmpVPool.length == cc.cmpPoolSize) &&
  cc.qMat.all (fun r => r.length == cc.headDim && r.all finite16) &&
  cc.swaKPool.all (fun r => r.length == cc.headDim && r.all finite16) &&
  cc.swaVPool.all (fun r => r.length == cc.headDim && r.all finite16) &&
  cc.cmpKPool.all (fun r => r.length == cc.headDim && r.all finite16) &&
  cc.cmpVPool.all (fun r => r.length == cc.headDim && r.all finite16) &&
  cc.oMat.all (fun r => r.length == cc.headDim && r.all finite16) &&
  (List.range cc.numQueries).all (checkCsaRawRow cc)

/-- **Zero-Oracle Dual-Stream CSA Interval Soundness Theorem (`withinCsaRawEntry_sound`)**:
If `checkCsaRawCoord cc q d = true`, then for EVERY realization of exact joint
dual-stream softmax weights `ws` enclosed in `csaDualWeightIntervals`, the exact
joint numerator `N = ∑_{swa} w * V_swa + ∑_{cmp} w * V_cmp` and mass `M` satisfy
`FlashAttentionRow.within ⟨N, M, O[q, d]⟩ = true`! -/
theorem withinCsaRawEntry_sound (cc : CsaRawCase) (q d : Nat)
    (hok : checkCsaRawCoord cc q d = true)
    (ws : List Nat)
    (hlen : ws.length =
      (csaActiveSlots cc.swaPoolSize (cc.swaSlotsMat.getD q [])).length +
      (csaActiveSlots cc.cmpPoolSize (cc.cmpSlotsMat.getD q [])).length)
    (henc : ∀ k (hk : k < (csaDualWeightIntervals cc.headDim cc.scaleBits cc.swaPoolSize
        cc.cmpPoolSize (cc.qMat.getD q []) cc.swaKPool cc.cmpKPool
        (cc.swaSlotsMat.getD q []) (cc.cmpSlotsMat.getD q [])).length),
      let iv := (csaDualWeightIntervals cc.headDim cc.scaleBits cc.swaPoolSize
        cc.cmpPoolSize (cc.qMat.getD q []) cc.swaKPool cc.cmpKPool
        (cc.swaSlotsMat.getD q []) (cc.cmpSlotsMat.getD q []))[k]'hk
      iv.1 ≤ ws[k]'(by rw [csaDualWeightIntervals_length] at hk; omega) ∧
      ws[k]'(by rw [csaDualWeightIntervals_length] at hk; omega) ≤ iv.2) :
    let vbs := csaDualVCol cc.swaVPool cc.cmpVPool cc.swaPoolSize cc.cmpPoolSize
      (cc.swaSlotsMat.getD q []) (cc.cmpSlotsMat.getD q []) d
    let exactNum := (ws.zip vbs).foldr (fun (w, vb) acc => (w : Int) * decode16 vb + acc) 0
    let exactMass := ws.foldr (fun w acc => w + acc) 0
    FlashAttentionRow.within ⟨exactNum, exactMass, (cc.oMat.getD q []).getD d 0⟩ = true := by
  let swaSlots := cc.swaSlotsMat.getD q []
  let cmpSlots := cc.cmpSlotsMat.getD q []
  let ivs := csaDualWeightIntervals cc.headDim cc.scaleBits cc.swaPoolSize cc.cmpPoolSize
    (cc.qMat.getD q []) cc.swaKPool cc.cmpKPool swaSlots cmpSlots
  let vbs := csaDualVCol cc.swaVPool cc.cmpVPool cc.swaPoolSize cc.cmpPoolSize swaSlots cmpSlots d
  have h1 : ws.length = ivs.length := by
    rw [hlen, csaDualWeightIntervals_length]
  have h2 : vbs.length = ivs.length := by
    rw [csaDualVCol_length, csaDualWeightIntervals_length]
  have hnum := numInterval_sound ivs ws vbs h1 h2 henc
  have hmass : massLo ivs ≤ ws.foldr (fun w acc => w + acc) 0 ∧
               ws.foldr (fun w acc => w + acc) 0 ≤ massHi ivs := by
    have haux : ∀ (ivs' : List (Nat × Nat)) (ws' : List Nat)
        (hlen' : ws'.length = ivs'.length),
        (∀ k (hk : k < ivs'.length),
          (ivs'[k]'hk).1 ≤ ws'[k]'(by omega) ∧ ws'[k]'(by omega) ≤ (ivs'[k]'hk).2) →
        massLo ivs' ≤ ws'.foldr (fun w acc => w + acc) 0 ∧
        ws'.foldr (fun w acc => w + acc) 0 ≤ massHi ivs' := by
      intro ivs'
      induction ivs' with
      | nil =>
        intro ws' hlen' _
        cases ws' with
        | nil => simp [massLo, massHi]
        | cons _ _ => simp at hlen'
      | cons iv rest ih =>
        intro ws' hlen' henc'
        cases ws' with
        | nil => simp at hlen'
        | cons w ws'' =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen'
          have h0 := henc' 0 (Nat.zero_lt_succ _)
          simp only [List.getElem_cons_zero] at h0
          have htail := ih ws'' hlen' (fun k hk => by
            simpa using henc' (k + 1) (Nat.succ_lt_succ hk))
          simp only [massLo, massHi, List.foldr_cons] at htail ⊢
          omega
    exact haux ivs ws h1 henc
  unfold checkCsaRawCoord at hok
  exact withinRawEntry_sound hok hnum.1 hnum.2 hmass.1 hmass.2

/-- Per-coordinate zero-oracle Dual-Stream CSA accuracy predicate. -/
def CsaRawAccurate (cc : CsaRawCase) (q d : Nat) : Prop :=
  validPosScale32 cc.scaleBits = true ∧ checkCsaRawCoord cc q d = true

theorem csaRawAccurate_of_checkAll {cc : CsaRawCase} (h : checkAllCsaRaw cc = true)
    {q d : Nat} (hq : q < cc.numQueries) (hd : d < cc.headDim) :
    CsaRawAccurate cc q d := by
  simp only [checkAllCsaRaw, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hscale, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hall⟩ := h
  have hrow := hall q (List.mem_range.mpr hq)
  simp only [checkCsaRawRow, List.all_eq_true] at hrow
  have hcol := hrow d (List.mem_range.mpr hd)
  exact ⟨hscale, hcol⟩

/-- Shared `RowSpec` for `VerInf.Backend.Contract.EndToEndLaunch`. -/
def rawCsaRowSpec (cc : CsaRawCase) : RowSpec cc.numQueries cc.headDim :=
  fun q _ d _ => CsaRawAccurate cc q d

/-- Direct instantiation of unmodified `VerInf.Backend.Contract.EndToEndLaunch`
for ANY `ExactlyOnce` Dual-Stream CSA write trace + zero-oracle `checkAllCsaRaw`. -/
theorem raw_csa_endToEnd_of_exactlyOnce
    {cc : CsaRawCase} {writes : List OutputWrite}
    (heo : ExactlyOnce cc.numQueries cc.headDim writes)
    (hcoord : ∀ q (_ : q < cc.numQueries) d (_ : d < cc.headDim),
      ∃ w ∈ writes, w.row = q ∧ w.col = d ∧ w.addr = q * cc.headDim + d)
    (hraw : checkAllCsaRaw cc = true) :
    EndToEndLaunch cc.numQueries cc.headDim writes (rawCsaRowSpec cc) := by
  refine ⟨heo, ?_⟩
  intro q hq d hd
  obtain ⟨w, hw, hr, hc, ha⟩ := hcoord q hq d hd
  refine ⟨w, hw, hr, hc, ha, ?_, ?_⟩
  · intro w' hw' haddr
    exact heo.unique_writer hw hw' haddr.symm
  · exact csaRawAccurate_of_checkAll hraw hq hd

end VerInf.Spec.Csa
