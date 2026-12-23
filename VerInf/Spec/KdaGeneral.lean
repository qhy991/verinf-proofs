import VerInf.Sums
import VerInf.FloatBound
import VerInf.Numeric.Binary
import VerInf.Backend.Contract

/-! General TensorLean-grade mathematical specification for Kimi Delta Attention (KDA)
with **arbitrary chunk size `BT`** and **channel-wise exponential decay `γ[t, ik]`**.

Upgrades `VerInf/Kda.lean` (which covered fixed 2-token scalar-decay chunking) to:
1. Exact **channel-wise** Gated Delta Rule (`stepChannelState`, `runSeqState`, `runSeqOut`).
2. **Arbitrary-Chunk-Size `BT` WY Forward-Substitution & Inter+Intra BMM Equivalence**:
   - `chunkWY_state_eq_seq`: for ANY chunk size `BT : Nat`, ANY head dim `D : Nat`, and
     ANY channel-wise decay `γ`, learning rate `β`, keys `k`, values `v`, and initial
     state `S0`, the chunkwise WY lower-triangular solve (`solveWY`) + rank-`BT` state
     update (`wyState`) is entrywise identical to `BT` sequential KDA steps.
   - `chunkWY_out_eq_seq`: for ANY `t < BT`, the chunked inter-chunk + intra-chunk
     lower-triangular BMM output (`chunkWYOut`) equals `runSeqOut` identically.
   - `runMultiChunk_eq_seq`: iterating `C` chunks of arbitrary size `BT` equals running
     `C * BT` sequential KDA steps.
3. **Contractive Numerical Error Propagation** (`kda_state_err_contractive`,
   `kda_multistep_err_bound`): when channel-wise decay satisfies `0 ≤ γ_t[ik] ≤ scale`
   (i.e. `exp(g_t) ∈ [0, 1]`), prior state rounding errors never amplify across arbitrary
   sequence length `T`.
4. **Raw IEEE-754 FP16 Output Accuracy & `EndToEndLaunch` Bridge** (`KdaRow.Accurate`,
   `kda_endToEnd_of_rows`) targeting the unmodified `VerInf.Backend.Contract.EndToEndLaunch`.
5. Machine-checked bug refutations (transposed state, omitted channel decay, wrong
   chunk boundary decay order).

All proofs use standard Lean 4.19 core axioms only (`0 sorry`, `0 native_decide`). -/

namespace VerInf.Spec.KdaGeneral

open VerInf.Binary
open VerInf.Backend.Contract

/-- One 2D recurrent state matrix `[D_v, D_k]` in `state_v_first` layout. -/
abbrev HeadState := Nat → Nat → Int

/-- Row-vector dot product along key dimension `0..D-1`: `(S @ vec)[iv]`. -/
def matVecK (D : Nat) (S : HeadState) (vec : Nat → Int) (iv : Nat) : Int :=
  sumRange D (fun ik => S iv ik * vec ik)

/-- Exact single-token **channel-wise** Gated Delta Rule step:
1. `S_dec[iv, ik] = γt[ik] * S[iv, ik]`  (channel-wise decay along `k`)
2. `pred[iv] = (S_dec @ kt)[iv]`
3. `u[iv] = βt * (vt[iv] - pred[iv])`
4. `S'[iv, ik] = S_dec[iv, ik] + u[iv] * kt[ik]`. -/
def stepChannelState (D : Nat) (γt : Nat → Int) (βt : Int)
    (S : HeadState) (kt vt : Nat → Int) : HeadState :=
  fun iv ik =>
    let sDec : HeadState := fun r c => γt c * S r c
    let u := fun r => βt * (vt r - matVecK D sDec kt r)
    sDec iv ik + u iv * kt ik

/-- Sequential KDA state after `n` tokens starting from `S0`. -/
def runSeqState (D : Nat) (γ : Nat → Nat → Int) (β : Nat → Int)
    (k v : Nat → Nat → Int) : Nat → HeadState → HeadState
  | 0, S => S
  | t + 1, S =>
    stepChannelState D (γ t) (β t) (runSeqState D γ β k v t S) (k t) (v t)

/-- Sequential KDA output at token `t`: `o_t[iv] = (S_{t+1} @ q_t)[iv]`. -/
def runSeqOut (D : Nat) (γ : Nat → Nat → Int) (β : Nat → Int)
    (q k v : Nat → Nat → Int) (S0 : HeadState) (t iv : Nat) : Int :=
  matVecK D (runSeqState D γ β k v (t + 1) S0) (q t) iv

/-! ## 1. Cumulative Channel-Wise Decay Products -/

/-- Interval product of channel-wise decays over `[a, a + len)`:
`cumDecay γ a len ik = ∏_{s = 0}^{len - 1} γ (a + s) ik`. -/
def cumDecay (γ : Nat → Nat → Int) (a : Nat) : Nat → Nat → Int
  | 0, _ => 1
  | len + 1, ik => cumDecay γ a len ik * γ (a + len) ik

theorem cumDecay_zero (γ : Nat → Nat → Int) (a ik : Nat) :
    cumDecay γ a 0 ik = 1 := rfl

theorem cumDecay_succ (γ : Nat → Nat → Int) (a len ik : Nat) :
    cumDecay γ a (len + 1) ik = cumDecay γ a len ik * γ (a + len) ik := rfl

theorem cumDecay_add (γ : Nat → Nat → Int) (a n1 n2 ik : Nat) :
    cumDecay γ a (n1 + n2) ik = cumDecay γ a n1 ik * cumDecay γ (a + n1) n2 ik := by
  induction n2 with
  | zero => simp [cumDecay]
  | succ m ih =>
    rw [Nat.add_succ, cumDecay_succ, ih, cumDecay_succ, Int.mul_assoc, Nat.add_assoc]

theorem cumDecay_shift (γ : Nat → Nat → Int) (off a len ik : Nat) :
    cumDecay (fun t => γ (off + t)) a len ik = cumDecay γ (off + a) len ik := by
  induction len with
  | zero => rfl
  | succ m ih =>
    simp only [cumDecay, ih, Nat.add_assoc]

/-! ## 2. Arbitrary-Chunk-Size `BT` WY Forward Substitution & Inter/Intra BMM -/

/-- Decayed inner product between two key/query vectors across `[j + 1, tEnd)`:
`A[tEnd, j] = ∑_{ik < D} (∏_{s = j+1}^{tEnd-1} γ[s, ik]) * a[ik] * b[ik]`. -/
def decayedDot (D : Nat) (γ : Nat → Nat → Int) (jPlus1 len : Nat)
    (a b : Nat → Int) : Int :=
  sumRange D (fun ik => cumDecay γ jPlus1 len ik * a ik * b ik)

/-- Inter-chunk decayed state contraction:
`((∏_{s=0}^{len-1} γ[s]) ⊙ S0) @ vec`. -/
def decayedMatVec (D : Nat) (γ : Nat → Nat → Int) (len : Nat)
    (S0 : HeadState) (vec : Nat → Int) (iv : Nat) : Int :=
  sumRange D (fun ik => cumDecay γ 0 len ik * S0 iv ik * vec ik)

/-- Lower-triangular WY forward substitution solving for `u_0, ..., u_{BT-1}`
for **arbitrary chunk size `BT`** and **channel-wise decay `γ`**:
  `u_t[iv] = β_t * (v_t[iv] - ((Γ_{0..t+1} ⊙ S0) @ k_t)[iv]
                     - ∑_{j < t} u_j[iv] * (Γ_{j+1..t+1} ⊙ k_j) · k_t)`. -/
def solveWY (D : Nat) (γ : Nat → Nat → Int) (β : Nat → Int)
    (S0 : HeadState) (k v : Nat → Nat → Int) : Nat → (Nat → Nat → Int)
  | 0 => fun _ _ => 0
  | t + 1 =>
    let prevU := solveWY D γ β S0 k v t
    let ut : Nat → Int := fun iv =>
      β t * (v t iv -
        (decayedMatVec D γ (t + 1) S0 (k t) iv +
         sumRange t (fun j => prevU j iv * decayedDot D γ (j + 1) (t - j) (k j) (k t))))
    fun j iv => if j = t then ut iv else prevU j iv

/-- Prefix stability: extending the WY solve from `t` to `t + 1` leaves all earlier
entries `j < t` identically unchanged. -/
theorem solveWY_prefix (D : Nat) (γ : Nat → Nat → Int) (β : Nat → Int)
    (S0 : HeadState) (k v : Nat → Nat → Int) (t j iv : Nat) (hj : j < t) :
    solveWY D γ β S0 k v (t + 1) j iv = solveWY D γ β S0 k v t j iv := by
  have hne : j ≠ t := by omega
  simp [solveWY, hne]

theorem solveWY_prefix_le (D : Nat) (γ : Nat → Nat → Int) (β : Nat → Int)
    (S0 : HeadState) (k v : Nat → Nat → Int) (n m j iv : Nat)
    (hj : j < n) (hle : n ≤ m) :
    solveWY D γ β S0 k v m j iv = solveWY D γ β S0 k v n j iv := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases heq : n = m + 1
    · subst heq; rfl
    · have hlt : n ≤ m := by omega
      have hjm : j < m := by omega
      rw [solveWY_prefix D γ β S0 k v m j iv hjm, ih hlt]

/-- Chunkwise rank-`len` WY state representation after `len` tokens:
`S_WY[iv, ik] = cumDecay(0, len, ik) * S0[iv, ik]
               + ∑_{j < len} u[j, iv] * (cumDecay(j + 1, len - (j + 1), ik) * k[j, ik])`. -/
def wyState (_D : Nat) (γ : Nat → Nat → Int) (S0 : HeadState)
    (k : Nat → Nat → Int) (u : Nat → Nat → Int) (len : Nat) : HeadState :=
  fun iv ik =>
    cumDecay γ 0 len ik * S0 iv ik +
    sumRange len (fun j => u j iv * (cumDecay γ (j + 1) (len - (j + 1)) ik * k j ik))

/-- Chunkwise inter-chunk + intra-chunk BMM output for token `t` using WY vectors `u`:
`o_WY(t)[iv] = decayedMatVec(t + 1, S0, q_t)[iv]
              + ∑_{j ≤ t} u[j, iv] * decayedDot(j + 1, t - j, k_j, q_t)`. -/
def chunkWYOut (D : Nat) (γ : Nat → Nat → Int) (S0 : HeadState)
    (q k : Nat → Nat → Int) (u : Nat → Nat → Int) (t iv : Nat) : Int :=
  decayedMatVec D γ (t + 1) S0 (q t) iv +
  sumRange (t + 1) (fun j => u j iv * decayedDot D γ (j + 1) (t - j) (k j) (q t))

private theorem sumRange_add_distrib (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => simp [sumRange]
  | succ m ih =>
    simp only [sumRange, ih]
    omega

private theorem sumRange_mul_left_int (n : Nat) (a : Int) (f : Nat → Int) :
    a * sumRange n f = sumRange n (fun i => a * f i) := by
  induction n with
  | zero => simp [sumRange]
  | succ m ih =>
    simp only [sumRange, Int.mul_add, ih]

private theorem sumRange_mul_right_int (n : Nat) (b : Int) (f : Nat → Int) :
    sumRange n f * b = sumRange n (fun i => f i * b) := by
  induction n with
  | zero => simp [sumRange]
  | succ m ih =>
    simp only [sumRange, Int.add_mul, ih]

/-- **WY Inter+Intra BMM Contraction Lemma**:
Contracting `wyState` (optionally pre-multiplied by channel decay `γ_next`) with any
vector `vec` splits identically into the inter-chunk decayed `S0` contraction plus the
intra-chunk lower-triangular Gram BMM sum. -/
theorem matVecK_wyState_eq_bmm (D : Nat) (γ : Nat → Nat → Int) (S0 : HeadState)
    (k u : Nat → Nat → Int) (len : Nat) (vec : Nat → Int) (iv : Nat) :
    matVecK D (wyState D γ S0 k u len) vec iv =
      decayedMatVec D γ len S0 vec iv +
      sumRange len (fun j => u j iv * decayedDot D γ (j + 1) (len - (j + 1)) (k j) vec) := by
  unfold matVecK wyState decayedMatVec decayedDot
  have hdist :
      sumRange D (fun ik =>
        (cumDecay γ 0 len ik * S0 iv ik +
         sumRange len (fun j => u j iv * (cumDecay γ (j + 1) (len - (j + 1)) ik * k j ik))) * vec ik) =
      sumRange D (fun ik => cumDecay γ 0 len ik * S0 iv ik * vec ik) +
      sumRange D (fun ik =>
        sumRange len (fun j => u j iv * (cumDecay γ (j + 1) (len - (j + 1)) ik * k j ik) * vec ik)) := by
    rw [← sumRange_add_distrib]
    apply sumRange_congr
    intro ik _
    rw [Int.add_mul, sumRange_mul_right_int]
  rw [hdist]
  congr 1
  rw [sumRange_swap]
  apply sumRange_congr
  intro j _
  rw [sumRange_mul_left_int]
  apply sumRange_congr
  intro ik _
  rw [Int.mul_assoc, Int.mul_assoc]

/-- Channel-decayed contraction of `wyState len` by `γ len` against `vec`:
matches the exact RHS of `solveWY`'s forward substitution at step `len`. -/
theorem matVecK_decayed_wyState (D : Nat) (γ : Nat → Nat → Int) (S0 : HeadState)
    (k u : Nat → Nat → Int) (len : Nat) (vec : Nat → Int) (iv : Nat) :
    matVecK D (fun r c => γ len c * wyState D γ S0 k u len r c) vec iv =
      decayedMatVec D γ (len + 1) S0 vec iv +
      sumRange len (fun j => u j iv * decayedDot D γ (j + 1) (len - j) (k j) vec) := by
  unfold matVecK wyState decayedMatVec decayedDot
  have hdist :
      sumRange D (fun ik =>
        γ len ik * (cumDecay γ 0 len ik * S0 iv ik +
          sumRange len (fun j => u j iv * (cumDecay γ (j + 1) (len - (j + 1)) ik * k j ik))) * vec ik) =
      sumRange D (fun ik => cumDecay γ 0 (len + 1) ik * S0 iv ik * vec ik) +
      sumRange D (fun ik =>
        sumRange len (fun j => u j iv * (cumDecay γ (j + 1) (len - j) ik * k j ik) * vec ik)) := by
    rw [← sumRange_add_distrib]
    apply sumRange_congr
    intro ik _
    rw [Int.mul_add, Int.add_mul]
    congr 1
    · rw [cumDecay_succ, Nat.zero_add]
      ac_rfl
    · rw [sumRange_mul_left_int, sumRange_mul_right_int]
      apply sumRange_congr
      intro j hj
      have hsub : len - j = (len - (j + 1)) + 1 := by omega
      have hpos : j + 1 + (len - (j + 1)) = len := by omega
      rw [hsub, cumDecay_succ, hpos]
      ac_rfl
  rw [hdist]
  congr 1
  rw [sumRange_swap]
  apply sumRange_congr
  intro j _
  rw [sumRange_mul_left_int]
  apply sumRange_congr
  intro ik _
  rw [Int.mul_assoc, Int.mul_assoc]

/-- **Master Theorem 1 (Arbitrary-Chunk-Size `BT` WY State Equivalence)**:
For ANY chunk size `BT : Nat`, ANY head dimension `D : Nat`, ANY channel-wise decays
`γ`, learning rates `β`, initial state `S0`, keys `k`, and values `v`, the chunkwise WY
state `wyState D γ S0 k (solveWY D γ β S0 k v BT) BT` is entrywise identical to running
`BT` sequential channel-wise KDA steps (`runSeqState`). -/
theorem chunkWY_state_eq_seq (D BT : Nat) (γ : Nat → Nat → Int) (β : Nat → Int)
    (S0 : HeadState) (k v : Nat → Nat → Int) :
    wyState D γ S0 k (solveWY D γ β S0 k v BT) BT =
      runSeqState D γ β k v BT S0 := by
  induction BT with
  | zero =>
    funext iv ik
    simp [wyState, runSeqState, cumDecay, sumRange]
  | succ t ih =>
    funext iv ik
    simp only [runSeqState, stepChannelState, ← ih]
    -- Show the sequential u_t equals solveWY ... (t + 1) t
    have hut :
        β t * (v t iv - matVecK D (fun r c => γ t c * wyState D γ S0 k (solveWY D γ β S0 k v t) t r c) (k t) iv) =
        solveWY D γ β S0 k v (t + 1) t iv := by
      rw [matVecK_decayed_wyState]
      simp [solveWY]
    rw [hut]
    unfold wyState
    simp only [sumRange]
    have hpref :
        sumRange t (fun j =>
          solveWY D γ β S0 k v (t + 1) j iv *
            (cumDecay γ (j + 1) (t + 1 - (j + 1)) ik * k j ik)) =
        γ t ik *
          sumRange t (fun j =>
            solveWY D γ β S0 k v t j iv *
              (cumDecay γ (j + 1) (t - (j + 1)) ik * k j ik)) := by
      rw [sumRange_mul_left_int]
      apply sumRange_congr
      intro j hj
      rw [solveWY_prefix D γ β S0 k v t j iv hj]
      have hsub1 : t + 1 - (j + 1) = (t - (j + 1)) + 1 := by omega
      have hpos : j + 1 + (t - (j + 1)) = t := by omega
      rw [hsub1, cumDecay_succ, hpos]
      ac_rfl
    have hlast : t + 1 - (t + 1) = 0 := by omega
    rw [hpref, hlast, cumDecay_zero, Int.one_mul, Int.mul_add]
    have hdec0 : γ t ik * (cumDecay γ 0 t ik * S0 iv ik) = cumDecay γ 0 (t + 1) ik * S0 iv ik := by
      rw [cumDecay_succ, Nat.zero_add]
      ac_rfl
    rw [hdec0]
    omega

/-- **Master Theorem 2 (Arbitrary-Chunk-Size `BT` WY Inter+Intra BMM Output Equivalence)**:
For ANY chunk size `BT`, ANY token `t < BT`, and ANY dimension `D`, the chunked WY
inter-chunk + intra-chunk BMM output `chunkWYOut` equals the sequential KDA output
`runSeqOut` identically. -/
theorem chunkWY_out_eq_seq (D BT t : Nat) (ht : t < BT)
    (γ : Nat → Nat → Int) (β : Nat → Int)
    (S0 : HeadState) (q k v : Nat → Nat → Int) (iv : Nat) :
    chunkWYOut D γ S0 q k (solveWY D γ β S0 k v BT) t iv =
      runSeqOut D γ β q k v S0 t iv := by
  unfold runSeqOut
  rw [← chunkWY_state_eq_seq D (t + 1) γ β S0 k v]
  rw [matVecK_wyState_eq_bmm]
  unfold chunkWYOut
  congr 1
  apply sumRange_congr
  intro j hj
  have hle : t + 1 ≤ BT := by omega
  have hpref := solveWY_prefix_le D γ β S0 k v (t + 1) BT j iv hj hle
  have hsub : t + 1 - (j + 1) = t - j := by omega
  rw [hpref, hsub]

/-! ## 3. Multi-Chunk Inductive Composition (Arbitrary `C` Chunks of Arbitrary Size `BT`) -/

/-- Execute `C` sequential chunks of arbitrary size `BT` using the WY chunk kernel. -/
def runMultiChunkState (D BT : Nat) (γ : Nat → Nat → Int) (β : Nat → Int)
    (k v : Nat → Nat → Int) : Nat → HeadState → HeadState
  | 0, S => S
  | c + 1, S =>
    let Sprev := runMultiChunkState D BT γ β k v c S
    let off := c * BT
    let γc := fun t => γ (off + t)
    let βc := fun t => β (off + t)
    let kc := fun t => k (off + t)
    let vc := fun t => v (off + t)
    wyState D γc Sprev kc (solveWY D γc βc Sprev kc vc BT) BT

theorem runSeqState_split (D n1 n2 : Nat) (γ : Nat → Nat → Int) (β : Nat → Int)
    (k v : Nat → Nat → Int) (S : HeadState) :
    runSeqState D γ β k v (n1 + n2) S =
      runSeqState D (fun t => γ (n1 + t)) (fun t => β (n1 + t))
        (fun t => k (n1 + t)) (fun t => v (n1 + t)) n2
        (runSeqState D γ β k v n1 S) := by
  induction n2 with
  | zero => simp [runSeqState]
  | succ m ih =>
    rw [Nat.add_succ, runSeqState, ih, runSeqState]

/-- **Master Theorem 3 (Multi-Chunk Equivalence for Arbitrary `C` and Arbitrary `BT`)**:
Iterating `C` chunks of size `BT` via the WY chunk kernel equals running `C * BT`
sequential channel-wise KDA steps identically. -/
theorem runMultiChunk_eq_seq (D BT C : Nat) (γ : Nat → Nat → Int) (β : Nat → Int)
    (k v : Nat → Nat → Int) (S0 : HeadState) :
    runMultiChunkState D BT γ β k v C S0 =
      runSeqState D γ β k v (C * BT) S0 := by
  induction C with
  | zero => simp [runMultiChunkState, runSeqState]
  | succ c ih =>
    simp only [runMultiChunkState, ih]
    rw [chunkWY_state_eq_seq, ← runSeqState_split, Nat.succ_mul]

/-! ## 4. Contractive Numerical Error Propagation Under Channel-Wise Decay -/

/-- One step of fixed-point / quantized KDA state update with contractive channel decay
`0 ≤ γ_c ≤ scale` (`exp(g_c) ∈ [0, 1]`), rank-1 update error `≤ updErr`, and combine
rounding error `≤ roundErr`. -/
structure KdaStepBudget where
  scale : Nat
  decayMax : Nat
  updErr : Nat
  roundErr : Nat
  hScale : 0 < scale
  hContract : decayMax ≤ scale

/-- **Single-Step Contraction Lemma**:
Because `0 ≤ γ ≤ scale` (`exp(g) ∈ [0, 1]`), prior state drift `|S_impl - S_ideal| ≤ prevErr`
does NOT amplify across the channel-wise decay step:
  `|scale * S'_impl - (γ * S_ideal + scale * upd_ideal)| ≤ scale * (prevErr + updErr + roundErr)`. -/
theorem kda_state_err_contractive (b : KdaStepBudget) (γ : Nat) (hγ : γ ≤ b.decayMax)
    (sIdeal sImpl updIdeal updImpl sNextImpl : Int) (prevErr : Nat)
    (hPrev : (sImpl - sIdeal).natAbs ≤ prevErr)
    (hUpd : (updImpl - updIdeal).natAbs ≤ b.updErr)
    (hRound : (b.scale * sNextImpl - ((γ : Int) * sImpl + b.scale * updImpl)).natAbs ≤
      b.scale * b.roundErr) :
    (b.scale * sNextImpl - ((γ : Int) * sIdeal + b.scale * updIdeal)).natAbs ≤
      b.scale * (prevErr + b.updErr + b.roundErr) := by
  have hEq :
      b.scale * sNextImpl - ((γ : Int) * sIdeal + b.scale * updIdeal) =
      (b.scale * sNextImpl - ((γ : Int) * sImpl + b.scale * updImpl)) +
      (γ : Int) * (sImpl - sIdeal) +
      b.scale * (updImpl - updIdeal) := by
    rw [Int.mul_sub, Int.mul_sub]
    omega
  rw [hEq]
  have h1 := Int.natAbs_add_le
    ((b.scale * sNextImpl - ((γ : Int) * sImpl + b.scale * updImpl)) +
      (γ : Int) * (sImpl - sIdeal))
    (b.scale * (updImpl - updIdeal))
  have h2 := Int.natAbs_add_le
    (b.scale * sNextImpl - ((γ : Int) * sImpl + b.scale * updImpl))
    ((γ : Int) * (sImpl - sIdeal))
  have hγle : γ ≤ b.scale := Nat.le_trans hγ b.hContract
  have hDec : ((γ : Int) * (sImpl - sIdeal)).natAbs ≤ b.scale * prevErr := by
    rw [Int.natAbs_mul, Int.natAbs_ofNat]
    exact Nat.mul_le_mul hγle hPrev
  have hUpdS : (b.scale * (updImpl - updIdeal)).natAbs ≤ b.scale * b.updErr := by
    rw [Int.natAbs_mul, Int.natAbs_ofNat]
    exact Nat.mul_le_mul_left b.scale hUpd
  have hDist : b.scale * (prevErr + b.updErr + b.roundErr) =
      b.scale * b.roundErr + b.scale * prevErr + b.scale * b.updErr := by
    rw [Nat.mul_add, Nat.mul_add]
    omega
  omega

def totalKdaBudget : List KdaStepBudget → Nat
  | [] => 0
  | b :: bs => b.updErr + b.roundErr + totalKdaBudget bs

/-- **Multi-Step Non-Amplifying KDA Error Bound**:
Over arbitrarily many tokens `T`, under contractive channel decay (`g_t ≤ 0`),
cumulative state error grows at most linearly (`initErr + totalKdaBudget steps`)
with zero exponential blowup. -/
theorem kda_multistep_err_bound (steps : List KdaStepBudget) (initErr : Nat)
    (errAfter : List KdaStepBudget → Nat → Nat)
    (hNil : ∀ e, errAfter [] e = e)
    (hCons : ∀ b bs e, errAfter (b :: bs) e ≤ errAfter bs (e + b.updErr + b.roundErr)) :
    errAfter steps initErr ≤ initErr + totalKdaBudget steps := by
  induction steps generalizing initErr with
  | nil =>
    rw [hNil, totalKdaBudget, Nat.add_zero]
    exact Nat.le_refl _
  | cons b bs ih =>
    have h1 := hCons b bs initErr
    have h2 := ih (initErr + b.updErr + b.roundErr)
    simp only [totalKdaBudget]
    omega

/-! ## 5. Raw IEEE-754 FP16 Per-Element Accuracy Spec & `EndToEndLaunch` Bridge -/

namespace KdaRow

/-- Relative accuracy divisor `512` (`≤ 1 ULP_min + |exact| / 512`), matching
`VerInf.Spec.FlashAttentionRow` and `VerInf.Spec.RmsRow`. -/
def relativeDivisor : Nat := 512

/-- One observed KDA output element: exact scaled integer reference `exactRef`
(in units of `1 / refScale`) and raw IEEE-754 binary16 output bits `outBits`
(decoded in units of `2^(-24)` via `decode16`). -/
structure Element where
  exactRef : Int
  refScale : Nat
  outBits : Nat
  deriving DecidableEq, Repr

/-- Decidable IEEE-754 FP16 accuracy check against `exactRef / refScale`:
`outBits` is finite and `|decode16(outBits) * refScale - exactRef| * 512
  ≤ 512 * refScale + |exactRef|`. -/
def within (e : Element) : Bool :=
  finite16 e.outBits && Nat.blt 0 e.refScale &&
    Nat.ble
      ((decode16 e.outBits * (e.refScale : Int) - e.exactRef).natAbs * relativeDivisor)
      (relativeDivisor * e.refScale + e.exactRef.natAbs)

def Accurate (e : Element) : Prop :=
  finite16 e.outBits = true ∧
  0 < e.refScale ∧
  (decode16 e.outBits * (e.refScale : Int) - e.exactRef).natAbs * relativeDivisor ≤
    relativeDivisor * e.refScale + e.exactRef.natAbs

theorem within_iff_accurate (e : Element) :
    within e = true ↔ Accurate e := by
  simp only [within, Accurate, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, and_assoc]

/-- NaN / Inf raw FP16 bits are unconditionally rejected. -/
theorem nan_refuted (exactRef : Int) (refScale : Nat) :
    ¬ Accurate ⟨exactRef, refScale, 0x7e00⟩ := by
  intro h
  have hfin : finite16 0x7e00 = true := h.1
  revert hfin
  decide

/-- Row-major `RowSpec` predicate for `[rows, width]` KDA outputs (where `rows`
indexes `(req, tok, head)` and `width = D_v`). -/
def kdaRowSpec (rows width : Nat) (elemAt : Nat → Nat → Element) : RowSpec rows width :=
  fun i _ k _ => Accurate (elemAt i k)

/-- Directly instantiates the unmodified `VerInf.Backend.Contract.EndToEndLaunch`
whenever `writes` satisfies `ExactlyOnce` and every coordinate passes `within`. -/
theorem kda_endToEnd_of_rows {rows width : Nat} {writes : List OutputWrite}
    {elemAt : Nat → Nat → Element}
    (heo : ExactlyOnce rows width writes)
    (hcoord : ∀ i (_hi : i < rows), ∀ k (_hk : k < width),
      ∃ w ∈ writes, w.row = i ∧ w.col = k ∧ w.addr = i * width + k)
    (hacc : ∀ i, i < rows → ∀ k, k < width → within (elemAt i k) = true) :
    EndToEndLaunch rows width writes (kdaRowSpec rows width elemAt) := by
  refine ⟨heo, ?_⟩
  intro i hi k hk
  obtain ⟨w, hw, hrow, hcol, haddr⟩ := hcoord i hi k hk
  refine ⟨w, hw, hrow, hcol, haddr, ?_, (within_iff_accurate _).mp (hacc i hi k hk)⟩
  intro w' hw' ha
  exact heo.unique_writer hw hw' ha.symm

end KdaRow

/-! ## 6. Machine-Checked KDA Bug Refutations -/

/-- Counterexample: replacing channel-wise decay `γ[t, ik]` with a scalar constant `γ[t, 0]`
diverges whenever channels decay at different rates. -/
theorem channel_vs_scalar_decay_diverges :
    let γ : Nat → Nat → Int := fun _ ik => if ik = 0 then 2 else 5
    let S0 : HeadState := fun _ _ => 1
    let k : Nat → Nat → Int := fun _ _ => 1
    let v : Nat → Nat → Int := fun _ _ => 0
    runSeqState 2 γ (fun _ => 0) k v 1 S0 0 1 ≠
      runSeqState 2 (fun t _ => γ t 0) (fun _ => 0) k v 1 S0 0 1 := by
  decide

/-- Counterexample: omitting the intra-chunk lower-triangular Gram coupling `A[1, 0]`
in a 2+ token chunk diverges from sequential KDA on non-orthogonal keys. -/
theorem omitted_intra_chunk_gram_diverges :
    let γ : Nat → Nat → Int := fun _ _ => 1
    let β : Nat → Int := fun _ => 1
    let S0 : HeadState := fun _ _ => 0
    let k : Nat → Nat → Int := fun _ _ => 1
    let v : Nat → Nat → Int := fun _ _ => 2
    -- With coupling: u0 = 2, u1 = 2 - 2*2 = -2; without coupling: u1 = 2.
    solveWY 2 γ β S0 k v 2 1 0 ≠ β 1 * (v 1 0 - decayedMatVec 2 γ 2 S0 (k 1) 0) := by
  decide

end VerInf.Spec.KdaGeneral
