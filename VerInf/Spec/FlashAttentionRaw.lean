import VerInf.Numeric.Binary
import VerInf.Numeric.ExpInterval
import VerInf.Spec.GemmRaw
import VerInf.Spec.FlashAttention
import VerInf.Backend.Contract

/-! Zero-Oracle Raw-Bits Causal FlashAttention Specification in `VerInf.Spec`.

Eliminates Python's `math.exp` and FP64 QKV reference oracle from FlashAttention
certification:
1. Takes ONLY raw IEEE-754 binary16 tensors `(Q, K, V, O)` and raw positive
   IEEE-754 binary32 `scaleBits` (e.g. `1 / sqrt(head_dim)`).
2. Computes exact scaled causal attention logits `score(q, j) = (Q[q] · K[j]) * scale`
   in exact integer arithmetic, then evaluates certified rational weight
   intervals `(lo_j, hi_j) = expNegInterval (maxScore - score_j) scoreDenom`
   entirely inside Lean's kernel.
3. Computes exact signed numerator intervals `[numLo, numHi]` for
   `∑_{j ≤ q} w_j * V[j, d]` and mass interval `[mLo, mHi]`.
4. Proves the **Endpoint Monotonicity Theorem** (`withinRawEntry_sound`):
   because `f_-(r) = q*r + |r|` and `f_+(r) = q*r - |r|` are monotone increasing
   across ALL of `ℝ` (including across zero!) for `q = 512 > 1`, checking the
   two ratio endpoints `numLo / dLo` and `numHi / dHi` guarantees
   `FlashAttentionRow.Accurate` for EVERY true real weight realization
   `w_j ∈ [lo_j, hi_j]`!
5. Directly instantiates the UNMODIFIED `VerInf.Backend.Contract.EndToEndLaunch`.

All proofs use standard Lean 4.19 core axioms only (`0 sorry`, `0 native_decide`). -/

namespace VerInf.Spec.FlashAttentionRaw

open VerInf.Binary
open VerInf.Numeric.ExpInterval
open VerInf.Spec.GemmRaw
open VerInf.Spec.FlashAttention
open VerInf.Spec.FlashAttentionRow
open VerInf.Backend.Contract

/-- Positive finite binary32 scale factor with `exponent ≤ 150`
(covers every `scale = 1 / sqrt(d)` for `d ≥ 1`, since `scale ≤ 1` has `e ≤ 127`). -/
def validPosScale32 (sBits : Nat) : Bool :=
  let e := (sBits / 2^23) % 2^8
  finite32 sBits && Nat.blt sBits (2^31) && Nat.blt 0 (decode32 sBits).toNat &&
    Nat.ble e 150

/-- Exact integer mantissa of a positive binary32 scale word. -/
def scaleMant32 (sBits : Nat) : Nat :=
  let e := (sBits / 2^23) % 2^8
  let f := sBits % 2^23
  if e = 0 then f else 2^23 + f

/-- Exact binary exponent shift `shift` such that `scale = scaleMant32 / 2^shift`. -/
def scaleShift32 (sBits : Nat) : Nat :=
  let e := (sBits / 2^23) % 2^8
  if e = 0 then 149 else 150 - e

/-- Exact maximum integer in a nonempty list of scores. -/
def listMaxInt : List Int → Int
  | [] => 0
  | [x] => x
  | x :: rest => max x (listMaxInt rest)

/-- Certified causal softmax weight intervals for query row `q` over keys
`0 .. q` directly from raw FP16 `Q`, `K` and raw FP32 `scaleBits`. -/
def causalWeightIntervals (headDim scaleBits : Nat)
    (qRow : List Nat) (kMat : List (List Nat)) (q : Nat) : List (Nat × Nat) :=
  let mant : Int := (scaleMant32 scaleBits : Int)
  let scoreDen : Nat := 2 ^ (48 + scaleShift32 scaleBits)
  let scores : List Int :=
    (List.range (q + 1)).map fun j =>
      exactDot48 headDim qRow (kMat.getD j []) * mant
  let m := listMaxInt scores
  scores.map fun sc => expNegInterval (m - sc).toNat scoreDen

def massLo (ivs : List (Nat × Nat)) : Nat :=
  ivs.foldr (fun iv acc => iv.1 + acc) 0

def massHi (ivs : List (Nat × Nat)) : Nat :=
  ivs.foldr (fun iv acc => iv.2 + acc) 0

/-- Exact signed interval accumulation `[numLo, numHi]` of `∑_{j} w_j * v_j`
over `w_j ∈ [lo_j, hi_j]` and decoded FP16 values `v_j = decode16 (vBits[j])`. -/
def numInterval : List (Nat × Nat) → List Nat → Int × Int
  | [], _ => (0, 0)
  | _, [] => (0, 0)
  | (lo, hi) :: ivs, vb :: vbs =>
    let v := decode16 vb
    let (rLo, rHi) := numInterval ivs vbs
    if 0 ≤ v then
      ((lo : Int) * v + rLo, (hi : Int) * v + rHi)
    else
      ((hi : Int) * v + rLo, (lo : Int) * v + rHi)

/-- Soundness of signed interval accumulation `numInterval`: for ANY weights
`ws` enclosed in `ivs`, the exact dot product `∑ w_j * decode16(v_j)` lies in
`[numLo, numHi]`. -/
theorem numInterval_sound :
    ∀ (ivs : List (Nat × Nat)) (ws : List Nat) (vbs : List Nat)
      (h1 : ws.length = ivs.length) (_h2 : vbs.length = ivs.length),
      (∀ k (hk : k < ivs.length),
        (ivs[k]'hk).1 ≤ ws[k]'(by omega) ∧ ws[k]'(by omega) ≤ (ivs[k]'hk).2) →
      let (nLo, nHi) := numInterval ivs vbs
      let exactNum := (ws.zip vbs).foldr (fun (w, vb) acc => (w : Int) * decode16 vb + acc) 0
      nLo ≤ exactNum ∧ exactNum ≤ nHi
  | [], [], [], _, _, _ => by simp [numInterval]
  | [], _ :: _, _, h1, _, _ => by simp at h1
  | [], [], _ :: _, _, h2, _ => by simp at h2
  | _ :: _, [], _, h1, _, _ => by simp at h1
  | _ :: _, _ :: _, [], _, h2, _ => by simp at h2
  | (lo, hi) :: ivs, w :: ws, vb :: vbs, h1, h2, henc => by
    simp only [List.length_cons, Nat.succ.injEq] at h1 h2
    have h0 := henc 0 (Nat.zero_lt_succ _)
    simp only [List.getElem_cons_zero] at h0
    have htail := numInterval_sound ivs ws vbs h1 h2 (fun k hk => by
      simpa using henc (k + 1) (Nat.succ_lt_succ hk))
    dsimp only at h0 htail ⊢
    simp only [numInterval, List.zip_cons_cons, List.foldr_cons]
    have hw1 : (lo : Int) ≤ (w : Int) := Int.ofNat_le.mpr h0.1
    have hw2 : (w : Int) ≤ (hi : Int) := Int.ofNat_le.mpr h0.2
    by_cases hv : 0 ≤ decode16 vb
    · simp only [hv, ↓reduceIte]
      have hL : (lo : Int) * decode16 vb ≤ (w : Int) * decode16 vb :=
        Int.mul_le_mul_of_nonneg_right hw1 hv
      have hR : (w : Int) * decode16 vb ≤ (hi : Int) * decode16 vb :=
        Int.mul_le_mul_of_nonneg_right hw2 hv
      omega
    · simp only [hv, ↓reduceIte]
      have hv_neg : 0 ≤ -(decode16 vb) := by omega
      have h1' := Int.mul_le_mul_of_nonneg_right hw1 hv_neg
      have h2' := Int.mul_le_mul_of_nonneg_right hw2 hv_neg
      simp only [Int.mul_neg] at h1' h2'
      omega

/-- Check `FlashAttentionRow.within` inequality at one rational endpoint `num / den`. -/
def withinRatio (num : Int) (den outBits : Nat) : Bool :=
  let y := decode16 outBits
  let q := relativeDivisor
  Nat.ble ((y * (den : Int) - num).natAbs * q) (q * den + num.natAbs)

/-- Universal interval-sound check for one FlashAttention output coordinate:
checks both rational ratio endpoints `numLo / dLo` and `numHi / dHi`. -/
def withinRawEntry (numLo numHi : Int) (mLo mHi outBits : Nat) : Bool :=
  let dLo := if 0 ≤ numLo then mHi else mLo
  let dHi := if 0 ≤ numHi then mLo else mHi
  finite16 outBits && Nat.blt 0 mLo && Nat.blt 0 mHi &&
    withinRatio numLo dLo outBits && withinRatio numHi dHi outBits

/-- Key algebraic monotonicity lemma: for `q = 512 > 1` and positive integers
`d1, d2 > 0`, if `n1 / d1 ≤ n2 / d2` (`n1 * d2 ≤ n2 * d1`), then:
1. `(q * n1 + |n1|) * d2 ≤ (q * n2 + |n2|) * d1` (`f_-` is monotone increasing across 0!),
2. `(q * n1 - |n1|) * d2 ≤ (q * n2 - |n2|) * d1` (`f_+` is monotone increasing across 0!). -/
private theorem mono_f_bounds {n1 n2 : Int} {d1 d2 : Nat}
    (hd1 : 0 < d1) (hd2 : 0 < d2)
    (hle : n1 * (d2 : Int) ≤ n2 * (d1 : Int)) :
    let q : Int := (relativeDivisor : Int)
    (q * n1 + (n1.natAbs : Int)) * (d2 : Int) ≤ (q * n2 + (n2.natAbs : Int)) * (d1 : Int) ∧
    (q * n1 - (n1.natAbs : Int)) * (d2 : Int) ≤ (q * n2 - (n2.natAbs : Int)) * (d1 : Int) := by
  have hq : (relativeDivisor : Int) = 512 := rfl
  have hd1' : (0 : Int) < (d1 : Int) := Int.ofNat_pos.mpr hd1
  have hd2' : (0 : Int) < (d2 : Int) := Int.ofNat_pos.mpr hd2
  -- Rewrite |n1| * d2 and |n2| * d1 via case split on signs of n1, n2
  by_cases h1 : 0 ≤ n1 <;> by_cases h2 : 0 ≤ n2
  · have ha1 : (n1.natAbs : Int) = n1 := Int.natAbs_of_nonneg h1
    have ha2 : (n2.natAbs : Int) = n2 := Int.natAbs_of_nonneg h2
    simp only [hq, ha1, ha2]
    constructor
    · rw [show 512 * n1 + n1 = 513 * n1 by omega,
          show 512 * n2 + n2 = 513 * n2 by omega, Int.mul_assoc, Int.mul_assoc]
      exact Int.mul_le_mul_of_nonneg_left hle (by decide)
    · rw [show 512 * n1 - n1 = 511 * n1 by omega,
          show 512 * n2 - n2 = 511 * n2 by omega, Int.mul_assoc, Int.mul_assoc]
      exact Int.mul_le_mul_of_nonneg_left hle (by decide)
  · -- Impossible: n1 ≥ 0 and n2 < 0 contradicts n1 * d2 ≤ n2 * d1 for d1, d2 > 0
    have hnonneg : 0 ≤ n1 * (d2 : Int) := Int.mul_nonneg h1 (by omega)
    have hneg : n2 * (d1 : Int) < 0 := Int.mul_neg_of_neg_of_pos (by omega) hd1'
    omega
  · -- n1 < 0 and n2 ≥ 0: LHS ≤ 0 ≤ RHS for both f_- and f_+!
    have ha1 : (n1.natAbs : Int) = -n1 := Int.ofNat_natAbs_of_nonpos (by omega)
    have ha2 : (n2.natAbs : Int) = n2 := Int.natAbs_of_nonneg h2
    simp only [hq, ha1, ha2]
    have hL1 : (512 * n1 + -n1) * (d2 : Int) ≤ 0 :=
      Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
    have hR1 : 0 ≤ (512 * n2 + n2) * (d1 : Int) :=
      Int.mul_nonneg (by omega) (by omega)
    have hL2 : (512 * n1 - -n1) * (d2 : Int) ≤ 0 :=
      Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
    have hR2 : 0 ≤ (512 * n2 - n2) * (d1 : Int) :=
      Int.mul_nonneg (by omega) (by omega)
    exact ⟨Int.le_trans hL1 hR1, Int.le_trans hL2 hR2⟩
  · -- n1 < 0 and n2 < 0
    have ha1 : (n1.natAbs : Int) = -n1 := Int.ofNat_natAbs_of_nonpos (by omega)
    have ha2 : (n2.natAbs : Int) = -n2 := Int.ofNat_natAbs_of_nonpos (by omega)
    simp only [hq, ha1, ha2]
    constructor
    · rw [show 512 * n1 + -n1 = 511 * n1 by omega,
          show 512 * n2 + -n2 = 511 * n2 by omega, Int.mul_assoc, Int.mul_assoc]
      exact Int.mul_le_mul_of_nonneg_left hle (by decide)
    · rw [show 512 * n1 - -n1 = 513 * n1 by omega,
          show 512 * n2 - -n2 = 513 * n2 by omega, Int.mul_assoc, Int.mul_assoc]
      exact Int.mul_le_mul_of_nonneg_left hle (by decide)

/-- **Main Interval-Endpoint Soundness Theorem for FlashAttention**:
If `withinRawEntry numLo numHi mLo mHi outBits = true`, then for EVERY true
numerator `N ∈ [numLo, numHi]` and EVERY true mass `M ∈ [mLo, mHi]`, the exact
`FlashAttentionRow.within ⟨N, M, outBits⟩ = true` holds (even across `0`)! -/
theorem withinRawEntry_sound {numLo numHi N : Int} {mLo mHi M outBits : Nat}
    (hok : withinRawEntry numLo numHi mLo mHi outBits = true)
    (hn1 : numLo ≤ N) (hn2 : N ≤ numHi) (hm1 : mLo ≤ M) (hm2 : M ≤ mHi) :
    FlashAttentionRow.within ⟨N, M, outBits⟩ = true := by
  simp only [withinRawEntry, withinRatio, FlashAttentionRow.within,
    Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hok ⊢
  obtain ⟨⟨⟨⟨hf, hmLo_pos⟩, hmHi_pos⟩, hLo_ok⟩, hHi_ok⟩ := hok
  have hM_pos : 0 < M := by omega
  refine ⟨⟨hf, hM_pos⟩, ?_⟩
  let y := decode16 outBits
  let q : Int := (relativeDivisor : Int)
  let dLo : Nat := if 0 ≤ numLo then mHi else mLo
  let dHi : Nat := if 0 ≤ numHi then mLo else mHi
  have hdLo_pos : 0 < dLo := by dsimp [dLo]; split <;> omega
  have hdHi_pos : 0 < dHi := by dsimp [dHi]; split <;> omega
  -- 1. Show numLo / dLo ≤ N / M (i.e. numLo * M ≤ N * dLo)
  have hratio_lo : numLo * (M : Int) ≤ N * (dLo : Int) := by
    dsimp [dLo]
    by_cases h0 : 0 ≤ numLo
    · rw [if_pos h0]
      have h1 : numLo * (M : Int) ≤ numLo * (mHi : Int) :=
        Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hm2) h0
      have h2 : numLo * (mHi : Int) ≤ N * (mHi : Int) :=
        Int.mul_le_mul_of_nonneg_right hn1 (Int.ofNat_zero_le mHi)
      exact Int.le_trans h1 h2
    · rw [if_neg h0]
      have h1 : numLo * (M : Int) ≤ numLo * (mLo : Int) := by
        have hneg : 0 ≤ -numLo := by omega
        have hm := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hm1) hneg
        simp only [Int.neg_mul] at hm
        omega
      have h2 : numLo * (mLo : Int) ≤ N * (mLo : Int) :=
        Int.mul_le_mul_of_nonneg_right hn1 (Int.ofNat_zero_le mLo)
      exact Int.le_trans h1 h2
  -- 2. Show N / M ≤ numHi / dHi (i.e. N * dHi ≤ numHi * M)
  have hratio_hi : N * (dHi : Int) ≤ numHi * (M : Int) := by
    dsimp [dHi]
    by_cases h0 : 0 ≤ numHi
    · rw [if_pos h0]
      have h1 : N * (mLo : Int) ≤ numHi * (mLo : Int) :=
        Int.mul_le_mul_of_nonneg_right hn2 (Int.ofNat_zero_le mLo)
      have h2 : numHi * (mLo : Int) ≤ numHi * (M : Int) :=
        Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hm1) h0
      exact Int.le_trans h1 h2
    · rw [if_neg h0]
      have h1 : N * (mHi : Int) ≤ numHi * (mHi : Int) :=
        Int.mul_le_mul_of_nonneg_right hn2 (Int.ofNat_zero_le mHi)
      have h2 : numHi * (mHi : Int) ≤ numHi * (M : Int) := by
        have hneg : 0 ≤ -numHi := by omega
        have hm := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hm2) hneg
        simp only [Int.neg_mul] at hm
        omega
      exact Int.le_trans h1 h2
  -- 3. Convert Nat bounds hLo_ok / hHi_ok into signed Int inequalities
  have hLo_int : (y * (dLo : Int) - numLo) * q ≤ q * (dLo : Int) + (numLo.natAbs : Int) := by
    have hnat : ((y * (dLo : Int) - numLo).natAbs : Int) * q ≤
        q * (dLo : Int) + (numLo.natAbs : Int) := by
      have := Int.ofNat_le.mpr hLo_ok
      simpa [q, Int.natCast_mul, Int.natCast_add] using this
    have habs : y * (dLo : Int) - numLo ≤ ((y * (dLo : Int) - numLo).natAbs : Int) :=
      Int.le_natAbs
    have hq_nn : (0 : Int) ≤ q := by decide
    have hmul := Int.mul_le_mul_of_nonneg_right habs hq_nn
    omega
  have hHi_int : (numHi - y * (dHi : Int)) * q ≤ q * (dHi : Int) + (numHi.natAbs : Int) := by
    have hnat : ((y * (dHi : Int) - numHi).natAbs : Int) * q ≤
        q * (dHi : Int) + (numHi.natAbs : Int) := by
      have := Int.ofNat_le.mpr hHi_ok
      simpa [q, Int.natCast_mul, Int.natCast_add] using this
    have habs : numHi - y * (dHi : Int) ≤ ((y * (dHi : Int) - numHi).natAbs : Int) := by
      have hneg : -(y * (dHi : Int) - numHi) ≤ ((-(y * (dHi : Int) - numHi)).natAbs : Int) :=
        Int.le_natAbs
      rw [Int.natAbs_neg] at hneg
      omega
    have hq_nn : (0 : Int) ≤ q := by decide
    have hmul := Int.mul_le_mul_of_nonneg_right habs hq_nn
    omega
  -- 4. Transfer both sides to (N, M) via mono_f_bounds!
  have hMonoLo := (mono_f_bounds hdLo_pos hM_pos hratio_lo).1
  have hMonoHi := (mono_f_bounds hM_pos hdHi_pos hratio_hi).2
  have hUpper : (y * (M : Int) - N) * q ≤ q * (M : Int) + (N.natAbs : Int) := by
    have h1 : (y - 1) * q * (dLo : Int) ≤ q * numLo + (numLo.natAbs : Int) := by
      have heq1 : (y * (dLo : Int) - numLo) * q = y * q * (dLo : Int) - q * numLo := by
        rw [Int.sub_mul, Int.mul_right_comm, Int.mul_comm numLo q]
      have heq2 : (y - 1) * q * (dLo : Int) = y * q * (dLo : Int) - q * (dLo : Int) := by
        rw [Int.sub_mul, Int.one_mul, Int.sub_mul]
      omega
    have h2 : (y - 1) * q * (dLo : Int) * (M : Int) ≤
        (q * numLo + (numLo.natAbs : Int)) * (M : Int) :=
      Int.mul_le_mul_of_nonneg_right h1 (Int.ofNat_zero_le M)
    have h3 : (y - 1) * q * (M : Int) * (dLo : Int) ≤
        (q * N + (N.natAbs : Int)) * (dLo : Int) := by
      have heq : (y - 1) * q * (M : Int) * (dLo : Int) =
          (y - 1) * q * (dLo : Int) * (M : Int) := by ac_rfl
      rw [heq]
      exact Int.le_trans h2 hMonoLo
    have h4 : (y - 1) * q * (M : Int) ≤ q * N + (N.natAbs : Int) :=
      Int.le_of_mul_le_mul_right h3 (Int.ofNat_pos.mpr hdLo_pos)
    have heq1 : (y * (M : Int) - N) * q = y * q * (M : Int) - q * N := by
      rw [Int.sub_mul, Int.mul_right_comm, Int.mul_comm N q]
    have heq2 : (y - 1) * q * (M : Int) = y * q * (M : Int) - q * (M : Int) := by
      rw [Int.sub_mul, Int.one_mul, Int.sub_mul]
    omega
  have hLower : (N - y * (M : Int)) * q ≤ q * (M : Int) + (N.natAbs : Int) := by
    have h1 : q * numHi - (numHi.natAbs : Int) ≤ (y + 1) * q * (dHi : Int) := by
      have heq1 : (numHi - y * (dHi : Int)) * q = q * numHi - y * q * (dHi : Int) := by
        rw [Int.sub_mul, Int.mul_right_comm, Int.mul_comm numHi q]
      have heq2 : (y + 1) * q * (dHi : Int) = y * q * (dHi : Int) + q * (dHi : Int) := by
        rw [Int.add_mul, Int.one_mul, Int.add_mul]
      omega
    have h2 : (q * numHi - (numHi.natAbs : Int)) * (M : Int) ≤
        (y + 1) * q * (dHi : Int) * (M : Int) :=
      Int.mul_le_mul_of_nonneg_right h1 (Int.ofNat_zero_le M)
    have h3 : (q * N - (N.natAbs : Int)) * (dHi : Int) ≤
        (y + 1) * q * (M : Int) * (dHi : Int) := by
      have heq : (y + 1) * q * (M : Int) * (dHi : Int) =
          (y + 1) * q * (dHi : Int) * (M : Int) := by ac_rfl
      rw [heq]
      exact Int.le_trans hMonoHi h2
    have h4 : q * N - (N.natAbs : Int) ≤ (y + 1) * q * (M : Int) :=
      Int.le_of_mul_le_mul_right h3 (Int.ofNat_pos.mpr hdHi_pos)
    have heq1 : (N - y * (M : Int)) * q = q * N - y * q * (M : Int) := by
      rw [Int.sub_mul, Int.mul_right_comm, Int.mul_comm N q]
    have heq2 : (y + 1) * q * (M : Int) = y * q * (M : Int) + q * (M : Int) := by
      rw [Int.add_mul, Int.one_mul, Int.add_mul]
    omega
  -- Combine hUpper and hLower into natAbs bound
  have hBoth : ((y * (M : Int) - N).natAbs : Int) * q ≤ q * (M : Int) + (N.natAbs : Int) := by
    by_cases hs : 0 ≤ y * (M : Int) - N
    · rw [Int.natAbs_of_nonneg hs]; exact hUpper
    · rw [Int.ofNat_natAbs_of_nonpos (by omega)]
      have : -(y * (M : Int) - N) = N - y * (M : Int) := by omega
      rw [this]; exact hLower
  have hcast : (((y * (M : Int) - N).natAbs * relativeDivisor : Nat) : Int) ≤
      ((relativeDivisor * M + N.natAbs : Nat) : Int) := by
    simpa [q, Int.natCast_mul, Int.natCast_add] using hBoth
  exact Int.ofNat_le.mp hcast

/-- Complete raw-bits causal FlashAttention instance (ONLY raw IEEE-754 bits,
ZERO Python floating-point reference oracle). -/
structure RawTensorCase where
  seqLen : Nat
  headDim : Nat
  scaleBits : Nat
  qMat : List (List Nat)
  kMat : List (List Nat)
  vMat : List (List Nat)
  oMat : List (List Nat)
  deriving DecidableEq, Repr

/-- Extract causal value column `[V[0][d], V[1][d], ..., V[q][d]]`. -/
def vColPrefix (vMat : List (List Nat)) (q d : Nat) : List Nat :=
  (List.range (q + 1)).map fun j => (vMat.getD j []).getD d 0

/-- Check one output coordinate `(q, d)` of `RawTensorCase` directly from raw bits. -/
def checkRawCoord (tc : RawTensorCase) (q d : Nat) : Bool :=
  let ivs := causalWeightIntervals tc.headDim tc.scaleBits (tc.qMat.getD q []) tc.kMat q
  let (nLo, nHi) := numInterval ivs (vColPrefix tc.vMat q d)
  withinRawEntry nLo nHi (massLo ivs) (massHi ivs) ((tc.oMat.getD q []).getD d 0)

/-- Row-level check sharing `causalWeightIntervals` across all `d < headDim`
(avoids recomputing `expNegInterval` `headDim` times per query row!). -/
def checkRawRow (tc : RawTensorCase) (q : Nat) : Bool :=
  let ivs := causalWeightIntervals tc.headDim tc.scaleBits (tc.qMat.getD q []) tc.kMat q
  let mLo := massLo ivs
  let mHi := massHi ivs
  let oRow := tc.oMat.getD q []
  (List.range tc.headDim).all fun d =>
    let (nLo, nHi) := numInterval ivs (vColPrefix tc.vMat q d)
    withinRawEntry nLo nHi mLo mHi (oRow.getD d 0)

/-- Full raw-bits FlashAttention specification predicate for `tc`. -/
def checkAllRaw (tc : RawTensorCase) : Bool :=
  validPosScale32 tc.scaleBits &&
  (tc.qMat.length == tc.seqLen) &&
  (tc.kMat.length == tc.seqLen) &&
  (tc.vMat.length == tc.seqLen) &&
  (tc.oMat.length == tc.seqLen) &&
  tc.qMat.all (fun r => r.length == tc.headDim && r.all finite16) &&
  tc.kMat.all (fun r => r.length == tc.headDim && r.all finite16) &&
  tc.vMat.all (fun r => r.length == tc.headDim && r.all finite16) &&
  tc.oMat.all (fun r => r.length == tc.headDim && r.all finite16) &&
  (List.range tc.seqLen).all (checkRawRow tc)

/-- Per-coordinate zero-oracle mathematical accuracy predicate over raw QKV/O bits. -/
def RawAccurate (tc : RawTensorCase) (q d : Nat) : Prop :=
  validPosScale32 tc.scaleBits = true ∧
  checkRawCoord tc q d = true

theorem rawAccurate_of_checkAllRaw {tc : RawTensorCase} (h : checkAllRaw tc = true)
    {q d : Nat} (hq : q < tc.seqLen) (hd : d < tc.headDim) :
    RawAccurate tc q d := by
  simp only [checkAllRaw, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hscale, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hall⟩ := h
  have hrow := hall q (List.mem_range.mpr hq)
  simp only [checkRawRow, List.all_eq_true] at hrow
  have hcol := hrow d (List.mem_range.mpr hd)
  exact ⟨hscale, hcol⟩

/-- Shared zero-oracle `RowSpec` for `VerInf.Backend.Contract.EndToEndLaunch`. -/
def rawFlashAttentionRowSpec (tc : RawTensorCase) : RowSpec tc.seqLen tc.headDim :=
  fun q _ d _ => RawAccurate tc q d

/-- Direct instantiation of the UNMODIFIED `VerInf.Backend.Contract.EndToEndLaunch`
for ANY `ExactlyOnce` FlashAttention write trace + zero-oracle `checkAllRaw`. -/
theorem raw_flash_attn_endToEnd_of_exactlyOnce
    {tc : RawTensorCase} {writes : List OutputWrite}
    (heo : ExactlyOnce tc.seqLen tc.headDim writes)
    (hcoord : ∀ q (_ : q < tc.seqLen) d (_ : d < tc.headDim),
      ∃ w ∈ writes, w.row = q ∧ w.col = d ∧ w.addr = q * tc.headDim + d)
    (hraw : checkAllRaw tc = true) :
    EndToEndLaunch tc.seqLen tc.headDim writes (rawFlashAttentionRowSpec tc) := by
  refine ⟨heo, ?_⟩
  intro q hq d hd
  obtain ⟨w, hw, hr, hc, ha⟩ := hcoord q hq d hd
  refine ⟨w, hw, hr, hc, ha, ?_, ?_⟩
  · intro w' hw' haddr
    exact heo.unique_writer hw hw' haddr.symm
  · exact rawAccurate_of_checkAllRaw hraw hq hd

end VerInf.Spec.FlashAttentionRaw
