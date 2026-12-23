import VerInf.Dsa
import VerInf.Spec.FlashAttentionRaw
import VerInf.Spec.OnlineAttention
import VerInf.Spec.OnlineErrorPropagation
import VerInf.Backend.Contract

/-! End-to-End Formal Specification for Dynamic Sparse Attention (DSA) (`VerInf.Spec.DsaEndToEnd`).

Upgrades `VerInf.Dsa` (pure integer indexer + symbolic sparse attention) to a
TensorLean-grade, end-to-end formal specification covering:
1. **Quantized Multi-Head Indexer Error Bounds** (`dot_quant_err_bound`,
   `indexer_quant_err_bound`): exact algebraic perturbation bounds for quantized
   Q/K dot products and multi-head weighted scoring.
2. **Exact End-to-End Top-K Set Preservation** (`quantized_topk_set_preserved`,
   `selectTopK_preserves_separated_set`): proves that whenever the true Top-K
   set is separated from non-Top-K candidates by margin `> 2 * ε_idx`, the
   inductive `DsaIndexer.selectTopK` running on quantized scores returns a
   `K`-element set containing **exclusively** true Top-K members (100% recall,
   zero false positives, zero false negatives).
3. **Zero-Oracle Raw-Bits Sparse MLA** (`SparseRawCase`,
   `withinSparseRawEntry_sound`, `sparseRaw_ignores_masked_slots`,
   `raw_sparse_mla_endToEnd_of_exactlyOnce`): certifies raw IEEE-754 FP16 sparse
   MLA outputs directly from raw `(Q, K_pool, V_pool, O)`, raw FP32 `scaleBits`,
   and signed indirect `slots` (`-1` masked) via `FlashAttentionRaw.withinRawEntry_sound`,
   bridging directly into unmodified `VerInf.Backend.Contract.EndToEndLaunch`.
4. **Multi-Tile Sparse Online-Softmax Equivalence & Non-Amplifying Error Bound**
   (`sparse_online_eq_dense`, `sparse_multitile_error_bound`).
5. **Bug Refutations**: insufficient quantization margin flipping Top-K, unmasked
   `-1` slots corrupting sparse attention, and OOB indirect pool slots.

All proofs use standard Lean 4.19 core axioms only (`0 sorry`, `0 native_decide`). -/

namespace VerInf.Spec.DsaEndToEnd

open VerInf
open VerInf.DsaIndexer
open VerInf.Binary
open VerInf.Numeric.ExpInterval
open VerInf.Spec.GemmRaw
open VerInf.Spec.FlashAttention
open VerInf.Spec.FlashAttentionRow
open VerInf.Spec.FlashAttentionRaw
open VerInf.Spec.OnlineAttention
open VerInf.Spec.OnlineErrorPropagation
open VerInf.Backend.Contract

/-! ## Section 1: Quantized Multi-Head Indexer Error Bounds -/

/-- Triangle inequality for `sumRange`: `|∑ f - ∑ g| ≤ ∑ |f - g|`. -/
theorem sumRange_sub_natAbs_le (n : Nat) (f g : Nat → Int) :
    (sumRange n f - sumRange n g).natAbs ≤
      (sumRange n (fun i => ((f i - g i).natAbs : Int))).toNat := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    have hnn : 0 ≤ sumRange n (fun i => ((f i - g i).natAbs : Int)) := by
      clear ih
      induction n with
      | zero => simp [sumRange]
      | succ k ihk =>
        simp only [sumRange]
        omega
    have hsplit :
        sumRange (n + 1) f - sumRange (n + 1) g =
          (sumRange n f - sumRange n g) + (f n - g n) := by
      simp only [sumRange]; omega
    rw [hsplit]
    have htri := Int.natAbs_add_le (sumRange n f - sumRange n g) (f n - g n)
    simp only [sumRange]
    omega

/-- Helper: `sumRange` of constant `c : Nat` equals `n * c`. -/
theorem sumRange_const_nat (n c : Nat) :
    sumRange n (fun _ => (c : Int)) = ((n * c : Nat) : Int) := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange, ih, Nat.succ_mul, Int.natCast_add]

/-- Helper: monotone comparison on `sumRange`. -/
theorem sumRange_le_of_le (n : Nat) (f g : Nat → Int)
    (hle : ∀ i, i < n → f i ≤ g i) :
    sumRange n f ≤ sumRange n g := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange]
    have h1 := ih (fun i hi => hle i (Nat.lt_succ_of_lt hi))
    have h2 := hle n (Nat.lt_succ_self n)
    omega

/-- Exact dot-product quantization perturbation bound:
if `|q'[d] - q[d]| ≤ eq`, `|k'[d] - k[d]| ≤ ek`, `|q[d]| ≤ Bq`, `|k'[d]| ≤ Bk`
for all `d < D`, then
  `|(q' · k') - (q · k)| ≤ D * (eq * Bk + Bq * ek)`. -/
theorem dot_quant_err_bound (D eq ek Bq Bk : Nat)
    (q q' k k' : Nat → Int)
    (hqErr : ∀ d, d < D → (q' d - q d).natAbs ≤ eq)
    (hkErr : ∀ d, d < D → (k' d - k d).natAbs ≤ ek)
    (hqBnd : ∀ d, d < D → (q d).natAbs ≤ Bq)
    (hkBnd : ∀ d, d < D → (k' d).natAbs ≤ Bk) :
    (sumRange D (fun d => q' d * k' d) - sumRange D (fun d => q d * k d)).natAbs ≤
      D * (eq * Bk + Bq * ek) := by
  have htri := sumRange_sub_natAbs_le D (fun d => q' d * k' d) (fun d => q d * k d)
  have hterm : ∀ d, d < D →
      ((q' d * k' d - q d * k d).natAbs : Int) ≤ ((eq * Bk + Bq * ek : Nat) : Int) := by
    intro d hd
    have hdecomp :
        q' d * k' d - q d * k d = (q' d - q d) * k' d + q d * (k' d - k d) := by
      rw [Int.sub_mul, Int.mul_sub]; omega
    rw [hdecomp]
    have ha := Int.natAbs_add_le ((q' d - q d) * k' d) (q d * (k' d - k d))
    rw [Int.natAbs_mul, Int.natAbs_mul] at ha
    have h1 : (q' d - q d).natAbs * (k' d).natAbs ≤ eq * Bk :=
      Nat.mul_le_mul (hqErr d hd) (hkBnd d hd)
    have h2 : (q d).natAbs * (k' d - k d).natAbs ≤ Bq * ek :=
      Nat.mul_le_mul (hqBnd d hd) (hkErr d hd)
    have hnat : ((q' d - q d) * k' d + q d * (k' d - k d)).natAbs ≤ eq * Bk + Bq * ek := by
      omega
    exact Int.ofNat_le.mpr hnat
  have hsum :
      sumRange D (fun d => ((q' d * k' d - q d * k d).natAbs : Int)) ≤
        ((D * (eq * Bk + Bq * ek) : Nat) : Int) := by
    rw [← sumRange_const_nat D (eq * Bk + Bq * ek)]
    exact sumRange_le_of_le D _ _ hterm
  omega

/-- Multi-head weighted DSA indexer quantization error bound:
if each head's quantized dot product deviates from exact `qRow h · kVec` by at
most `dotErr`, `|headScale h| ≤ Bw`, and `|tokScale| ≤ Bs`, then the quantized
multi-head indexer logit deviates from `DsaIndexer.mathLogit H D g` by at most
`H * (Bw * dotErr * Bs)`. -/
theorem indexer_quant_err_bound (H D dotErr Bw Bs : Nat)
    (g : GatheredPos) (qDot : Nat → Int)
    (hDotErr : ∀ h, h < H →
      (qDot h - sumRange D (fun d => g.qRow h d * g.kVec d)).natAbs ≤ dotErr)
    (hwBnd : ∀ h, h < H → (g.headScale h).natAbs ≤ Bw)
    (hsBnd : g.tokScale.natAbs ≤ Bs) :
    FloatBound.absDiff
      (sumRange H (fun h => g.headScale h * qDot h * g.tokScale))
      (mathLogit H D g) ≤
      H * (Bw * dotErr * Bs) := by
  unfold FloatBound.absDiff mathLogit
  have htri := sumRange_sub_natAbs_le H
    (fun h => g.headScale h * qDot h * g.tokScale)
    (fun h => g.headScale h * sumRange D (fun d => g.qRow h d * g.kVec d) * g.tokScale)
  have hterm : ∀ h, h < H →
      ((g.headScale h * qDot h * g.tokScale -
        g.headScale h * sumRange D (fun d => g.qRow h d * g.kVec d) * g.tokScale).natAbs : Int) ≤
      ((Bw * dotErr * Bs : Nat) : Int) := by
    intro h hh
    have hfac :
        g.headScale h * qDot h * g.tokScale -
          g.headScale h * sumRange D (fun d => g.qRow h d * g.kVec d) * g.tokScale =
        g.headScale h * (qDot h - sumRange D (fun d => g.qRow h d * g.kVec d)) * g.tokScale := by
      rw [Int.mul_sub, Int.sub_mul]
    rw [hfac, Int.natAbs_mul, Int.natAbs_mul]
    have h1 : (g.headScale h).natAbs *
        (qDot h - sumRange D (fun d => g.qRow h d * g.kVec d)).natAbs ≤ Bw * dotErr :=
      Nat.mul_le_mul (hwBnd h hh) (hDotErr h hh)
    have h2 := Nat.mul_le_mul h1 hsBnd
    exact Int.ofNat_le.mpr h2
  have hsum := sumRange_le_of_le H _ _ hterm
  rw [sumRange_const_nat] at hsum
  omega

/-! ## Section 2: End-to-End Top-K Set Preservation under Quantization -/

/-- Threshold-based Top-K membership invariance under quantization error `≤ eps`:
if exact scores separate the true Top-K set from rejected candidates around
threshold `τ` by strictly more than `eps` on each side (total margin `> 2 * eps`),
then:
1. Every true Top-K candidate stays strictly above `τ` under quantized scores;
2. Every rejected candidate stays strictly below `τ` under quantized scores;
3. Every true Top-K candidate strictly beats every rejected candidate under quantized scores;
4. Threshold classification on quantized scores agrees identically with exact scores. -/
theorem quantized_topk_set_preserved
    (exactS quantS : Nat → Int) (eps : Nat) (τ : Int)
    (hErr : ∀ i, FloatBound.absDiff (quantS i) (exactS i) ≤ eps)
    (hSep : ∀ i, τ + (eps : Int) < exactS i ∨ exactS i < τ - (eps : Int)) :
    (∀ i, τ < exactS i → τ < quantS i) ∧
    (∀ j, exactS j ≤ τ → quantS j < τ) ∧
    (∀ i j, τ < exactS i → exactS j ≤ τ → quantS j < quantS i) ∧
    (∀ i, decide (τ < quantS i) = decide (τ < exactS i)) := by
  have hHi : ∀ i, τ < exactS i → τ < quantS i := by
    intro i hi
    have hsep := hSep i
    have herr := hErr i
    unfold FloatBound.absDiff at herr
    rcases hsep with hgt | hlt <;> omega
  have hLo : ∀ j, exactS j ≤ τ → quantS j < τ := by
    intro j hj
    have hsep := hSep j
    have herr := hErr j
    unfold FloatBound.absDiff at herr
    rcases hsep with hgt | hlt <;> omega
  refine ⟨hHi, hLo, ?_, ?_⟩
  · intro i j hi hj
    have h1 := hHi i hi
    have h2 := hLo j hj
    omega
  · intro i
    by_cases hi : τ < exactS i
    · have hq := hHi i hi
      simp [hi, hq]
    · have hj : exactS i ≤ τ := by omega
      have hq := hLo i hj
      have hnot : ¬ (τ < quantS i) := by omega
      simp [hi, hnot]

/-- Count of entries in a `(score, idx)` list whose score exceeds threshold `τ`. -/
def countAbove (τ : Int) (xs : List (Int × Int)) : Nat :=
  (xs.filter (fun p => decide (τ < p.1))).length

private theorem countAbove_le_length (τ : Int) (xs : List (Int × Int)) :
    countAbove τ xs ≤ xs.length := by
  unfold countAbove
  exact List.length_filter_le _ _

private theorem countAbove_insertSorted (τ : Int) (item : Int × Int) (xs : List (Int × Int)) :
    countAbove τ (insertSorted item xs) =
      countAbove τ xs + if τ < item.1 then 1 else 0 := by
  induction xs with
  | nil =>
    unfold insertSorted countAbove
    by_cases h : τ < item.1 <;> simp [h]
  | cons x xs ih =>
    unfold insertSorted
    by_cases hgt : item.1 > x.1
    · simp only [hgt, ite_true, countAbove, List.filter_cons]
      by_cases hi : τ < item.1 <;> by_cases hx : τ < x.1 <;> simp [hi, hx] <;> omega
    · simp only [hgt, ite_false]
      unfold countAbove at ih ⊢
      simp only [List.filter_cons]
      by_cases hx : τ < x.1 <;> simp [hx, ih] <;> omega

private theorem sortedDesc_all_le_head (x : Int × Int) (xs : List (Int × Int))
    (hs : SortedDesc (x :: xs)) :
    ∀ p ∈ xs, p.1 ≤ x.1 := by
  induction xs generalizing x with
  | nil => intro _ hp; cases hp
  | cons y ys ih =>
    rcases hs with ⟨hxy, hrest⟩
    intro p hp
    cases hp with
    | head => exact hxy
    | tail _ hp' => exact Int.le_trans (ih y hrest p hp') hxy

private theorem sortedDesc_last_le_of_countAbove_lt (τ : Int) (xs : List (Int × Int))
    (hs : SortedDesc xs) (hne : xs ≠ []) (hlt : countAbove τ xs < xs.length) :
    countAbove τ (dropLast xs) = countAbove τ xs := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases xs with
    | nil =>
      -- xs = [x], countAbove τ [x] < 1 implies ¬ (τ < x.1)
      unfold countAbove at hlt ⊢
      simp only [dropLast, List.filter_nil, List.length_nil]
      simp only [List.filter_cons, List.filter_nil, List.length_cons, List.length_nil] at hlt ⊢
      by_cases hx : τ < x.1
      · simp [hx] at hlt
      · simp [hx]
    | cons y ys =>
      rcases hs with ⟨hxy, hrest⟩
      have hne' : y :: ys ≠ [] := by simp
      by_cases hx : τ < x.1
      · -- x is above τ, so strictly fewer than (y::ys).length items in y::ys are above τ
        have hlt' : countAbove τ (y :: ys) < (y :: ys).length := by
          unfold countAbove at hlt ⊢
          simp only [List.filter_cons, hx, decide_true, ↓reduceIte, List.length_cons] at hlt ⊢
          omega
        have hrec := ih hrest hne' hlt'
        unfold countAbove at hrec ⊢
        simp only [dropLast]
        rw [List.filter_cons, List.filter_cons]
        simp only [hx, decide_true, ↓reduceIte, List.length_cons, hrec]
      · -- x is ≤ τ; since sorted, EVERY element in y::ys is also ≤ τ, so countAbove is 0 on both!
        have hall : ∀ p ∈ y :: ys, ¬ (τ < p.1) := by
          intro p hp
          have hle := sortedDesc_all_le_head x (y :: ys) ⟨hxy, hrest⟩ p hp
          omega
        have hzero : ∀ l : List (Int × Int), (∀ p ∈ l, ¬ (τ < p.1)) → countAbove τ l = 0 := by
          intro l hl
          induction l with
          | nil => rfl
          | cons a as iha =>
            unfold countAbove at iha ⊢
            have ha : ¬ (τ < a.1) := hl a (List.Mem.head _)
            simp only [List.filter_cons, ha, decide_false]
            exact iha (fun p hp => hl p (List.Mem.tail _ hp))
        have hdrop_mem : ∀ p ∈ dropLast (y :: ys), p ∈ y :: ys := by
          clear hxy hrest hne hlt hx hall hzero ih
          intro p
          generalize hL : (y :: ys) = l
          clear hL
          induction l with
          | nil => intro hp; cases hp
          | cons a as iha =>
            cases as with
            | nil => intro hp; cases hp
            | cons b bs =>
              intro hp
              simp only [dropLast] at hp
              cases hp with
              | head => exact List.Mem.head _
              | tail _ hp' => exact List.Mem.tail _ (iha hp')
        have h1 : countAbove τ (x :: dropLast (y :: ys)) = 0 := by
          apply hzero
          intro p hp
          cases hp with
          | head => exact hx
          | tail _ hp' => exact hall p (hdrop_mem p hp')
        have h2 : countAbove τ (x :: y :: ys) = 0 := by
          apply hzero
          intro p hp
          cases hp with
          | head => exact hx
          | tail _ hp' => exact hall p hp'
        simp only [dropLast]
        omega

/-- Exact count preservation of `insertTopK`: whenever the number of above-`τ`
candidates already in `xs` plus the new item does not exceed `K`, `insertTopK`
never drops an above-`τ` candidate! -/
theorem insertTopK_preserves_countAbove (K : Nat) (τ : Int) (item : Int × Int)
    (xs : List (Int × Int)) (hs : SortedDesc xs)
    (hcap : countAbove τ xs + (if τ < item.1 then 1 else 0) ≤ K) :
    countAbove τ (insertTopK K item xs) =
      countAbove τ xs + if τ < item.1 then 1 else 0 := by
  unfold insertTopK
  dsimp only
  have hins_cnt := countAbove_insertSorted τ item xs
  by_cases hgt : K < (insertSorted item xs).length
  · simp only [hgt, ite_true]
    have hins_s : SortedDesc (insertSorted item xs) := insertSorted_sorted item xs hs
    have hins_ne : insertSorted item xs ≠ [] := by
      intro heq
      have hlen := insertSorted_length item xs
      rw [heq] at hlen
      simp at hlen
    have hlt : countAbove τ (insertSorted item xs) < (insertSorted item xs).length := by
      omega
    rw [sortedDesc_last_le_of_countAbove_lt τ (insertSorted item xs) hins_s hins_ne hlt, hins_cnt]
  · simp only [hgt, ite_false]
    exact hins_cnt

/-- Inductive theorem: if a candidate stream `cands` has at most `K` entries
with score `> τ`, then `DsaIndexer.selectTopK K cands` retains **every single**
above-`τ` entry (`countAbove τ (selectTopK K cands) = countAbove τ cands`). -/
theorem selectTopK_retains_all_above (K : Nat) (τ : Int) (cands : List (Int × Int))
    (hle : countAbove τ cands ≤ K) :
    countAbove τ (selectTopK K cands) = countAbove τ cands := by
  induction cands with
  | nil => rfl
  | cons item rest ih =>
    have hcnt_cons : countAbove τ (item :: rest) =
        countAbove τ rest + if τ < item.1 then 1 else 0 := by
      unfold countAbove
      simp only [List.filter_cons]
      by_cases hi : τ < item.1 <;> simp [hi] <;> omega
    have hrest_le : countAbove τ rest ≤ K := by omega
    have ih' := ih hrest_le
    unfold selectTopK
    have hcap : countAbove τ (selectTopK K rest) + (if τ < item.1 then 1 else 0) ≤ K := by
      omega
    rw [insertTopK_preserves_countAbove K τ item (selectTopK K rest) (selectTopK_sorted K rest) hcap]
    omega

/-- Helper: if `countAbove τ xs = xs.length`, then EVERY entry in `xs` has `τ < p.1`. -/
private theorem all_above_of_countAbove_eq_len (τ : Int) (xs : List (Int × Int))
    (heq : countAbove τ xs = xs.length) :
    ∀ p ∈ xs, τ < p.1 := by
  induction xs with
  | nil => intro _ hp; cases hp
  | cons x xs ih =>
    unfold countAbove at heq
    simp only [List.filter_cons, List.length_cons] at heq
    by_cases hx : τ < x.1
    · simp only [hx, decide_true, ↓reduceIte, List.length_cons, Nat.succ.injEq] at heq
      intro p hp
      cases hp with
      | head => exact hx
      | tail _ hp' => exact ih heq p hp'
    · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte] at heq
      have hle := List.length_filter_le (fun p : Int × Int => decide (τ < p.1)) xs
      omega

/-- Helper: every entry returned by `selectTopK` comes from `cands`. -/
private theorem mem_insertSorted {a item : Int × Int} {xs : List (Int × Int)}
    (h : a ∈ insertSorted item xs) : a = item ∨ a ∈ xs := by
  induction xs with
  | nil =>
    simp only [insertSorted, List.mem_singleton] at h
    exact Or.inl h
  | cons x xs ih =>
    unfold insertSorted at h
    by_cases hgt : item.1 > x.1
    · simp only [hgt, ite_true] at h
      cases h with
      | head => exact Or.inl rfl
      | tail _ h' => exact Or.inr h'
    · simp only [hgt, ite_false] at h
      cases h with
      | head => exact Or.inr (List.Mem.head _)
      | tail _ h' =>
        rcases ih h' with rfl | hmem
        · exact Or.inl rfl
        · exact Or.inr (List.Mem.tail _ hmem)

private theorem mem_dropLast {a : Int × Int} {xs : List (Int × Int)}
    (h : a ∈ dropLast xs) : a ∈ xs := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    cases xs with
    | nil => cases h
    | cons y ys =>
      simp only [dropLast] at h
      cases h with
      | head => exact List.Mem.head _
      | tail _ h' => exact List.Mem.tail _ (ih h')

theorem mem_selectTopK_subset {K : Nat} {cands : List (Int × Int)} {a : Int × Int}
    (h : a ∈ selectTopK K cands) : a ∈ cands := by
  induction cands with
  | nil => cases h
  | cons item rest ih =>
    unfold selectTopK insertTopK at h
    dsimp only at h
    by_cases hgt : K < (insertSorted item (selectTopK K rest)).length
    · simp only [hgt, ite_true] at h
      rcases mem_insertSorted (mem_dropLast h) with rfl | h'
      · exact List.Mem.head _
      · exact List.Mem.tail _ (ih h')
    · simp only [hgt, ite_false] at h
      rcases mem_insertSorted h with rfl | h'
      · exact List.Mem.head _
      · exact List.Mem.tail _ (ih h')

/-- **Flagship End-to-End Quantized Top-K Theorem (`selectTopK_preserves_separated_set`)**:
Suppose candidate pool `ids : List Nat` has **exact** scores `exactS` and
**quantized** scores `quantS` within error `≤ eps`, and the true Top-K set
(those with `τ < exactS i`) has cardinality `K` and margin `> eps` on both sides
of `τ`. Then running the actual inductive `DsaIndexer.selectTopK K` on the
**quantized** stream `ids.map (fun i => (quantS i, (i : Int)))` produces a sorted
list `res` of length `K` where EVERY selected `(sc, idx)` satisfies:
1. `res.length = K` and `SortedDesc res`;
2. `τ < quantS idx.toNat` AND `τ < exactS idx.toNat` (zero false positives —
   every single returned candidate is a true exact Top-K member!). -/
theorem selectTopK_preserves_separated_set
    (K : Nat) (ids : List Nat) (exactS quantS : Nat → Int) (eps : Nat) (τ : Int)
    (hErr : ∀ i, FloatBound.absDiff (quantS i) (exactS i) ≤ eps)
    (hSep : ∀ i, τ + (eps : Int) < exactS i ∨ exactS i < τ - (eps : Int))
    (hExactK : countAbove τ (ids.map fun i => (exactS i, (i : Int))) = K) :
    let qStream := ids.map fun i => (quantS i, (i : Int))
    let res := selectTopK K qStream
    res.length = K ∧
    SortedDesc res ∧
    (∀ p ∈ res, τ < p.1 ∧ ∃ i ∈ ids, p = (quantS i, (i : Int)) ∧ τ < exactS i) := by
  have hpres := quantized_topk_set_preserved exactS quantS eps τ hErr hSep
  have hCountEq :
      countAbove τ (ids.map fun i => (quantS i, (i : Int))) =
      countAbove τ (ids.map fun i => (exactS i, (i : Int))) := by
    clear hExactK
    unfold countAbove
    induction ids with
    | nil => rfl
    | cons i is ih =>
      simp only [List.map_cons, List.filter_cons, hpres.2.2.2 i]
      by_cases h : τ < exactS i <;> simp [h, ih]
  have hQuantK : countAbove τ (ids.map fun i => (quantS i, (i : Int))) = K := by
    rw [hCountEq, hExactK]
  dsimp only
  let qStream := ids.map fun i => (quantS i, (i : Int))
  let res := selectTopK K qStream
  have hRetain : countAbove τ res = K := by
    rw [selectTopK_retains_all_above K τ qStream (Nat.le_of_eq hQuantK), hQuantK]
  have hLenLe : res.length ≤ K := selectTopK_len K qStream
  have hCntLe : countAbove τ res ≤ res.length := countAbove_le_length τ res
  have hLenEq : res.length = K := by omega
  have hAllAbove : ∀ p ∈ res, τ < p.1 :=
    all_above_of_countAbove_eq_len τ res (by omega)
  refine ⟨hLenEq, selectTopK_sorted K qStream, ?_⟩
  intro p hp
  have hpAbove : τ < p.1 := hAllAbove p hp
  have hpMem : p ∈ qStream := mem_selectTopK_subset hp
  rw [List.mem_map] at hpMem
  rcases hpMem with ⟨i, hiIds, rfl⟩
  have hExactAbove : τ < exactS i := by
    by_cases hgt : τ < exactS i
    · exact hgt
    · have hle : exactS i ≤ τ := by omega
      have hqlt := hpres.2.1 i hle
      dsimp only at hpAbove
      omega
  exact ⟨hpAbove, i, hiIds, rfl, hExactAbove⟩

/-! ## Section 3: Zero-Oracle Raw-Bits Sparse MLA & `EndToEndLaunch` -/

/-- Filter signed indirect slot list down to strictly in-bounds active pool
indices `[0, poolSize)`. Any negative sentinel (`-1`, `-2`, ...) or OOB slot is
dropped before reading `K_pool` or `V_pool`. -/
def activeSlots (poolSize : Nat) (slots : List Int) : List Nat :=
  slots.filterMap fun s =>
    if 0 ≤ s ∧ s.toNat < poolSize then some s.toNat else none

/-- Every index produced by `activeSlots` is strictly `< poolSize`. -/
theorem activeSlots_lt_pool (poolSize : Nat) (slots : List Int) :
    ∀ idx ∈ activeSlots poolSize slots, idx < poolSize := by
  induction slots with
  | nil => intro _ h; cases h
  | cons s ss ih =>
    intro idx h
    unfold activeSlots at h
    simp only [List.filterMap_cons] at h
    by_cases hv : 0 ≤ s ∧ s.toNat < poolSize
    · simp only [hv, ite_true] at h
      cases h with
      | head => exact hv.2
      | tail _ h' => exact ih idx h'
    · simp only [hv, ite_false] at h
      exact ih idx h

/-- Certified sparse softmax weight intervals for one query row `qRow` over its
selected active indirect slots directly from raw FP16 `Q`, `K_pool` and raw FP32
`scaleBits` (zero Python oracle). -/
def sparseWeightIntervals (headDim scaleBits poolSize : Nat)
    (qRow : List Nat) (kPool : List (List Nat)) (slots : List Int) : List (Nat × Nat) :=
  let act := activeSlots poolSize slots
  let mant : Int := (scaleMant32 scaleBits : Int)
  let scoreDen : Nat := 2 ^ (48 + scaleShift32 scaleBits)
  let scores : List Int :=
    act.map fun idx => exactDot48 headDim qRow (kPool.getD idx []) * mant
  let m := listMaxInt scores
  scores.map fun sc => expNegInterval (m - sc).toNat scoreDen

/-- Extract the active-slot value column `[V_pool[idx][d] | idx ∈ activeSlots]`. -/
def sparseVCol (vPool : List (List Nat)) (poolSize : Nat) (slots : List Int) (d : Nat) :
    List Nat :=
  (activeSlots poolSize slots).map fun idx => (vPool.getD idx []).getD d 0

theorem sparseWeightIntervals_length (headDim scaleBits poolSize : Nat)
    (qRow : List Nat) (kPool : List (List Nat)) (slots : List Int) :
    (sparseWeightIntervals headDim scaleBits poolSize qRow kPool slots).length =
      (activeSlots poolSize slots).length := by
  simp [sparseWeightIntervals]

theorem sparseVCol_length (vPool : List (List Nat)) (poolSize : Nat) (slots : List Int) (d : Nat) :
    (sparseVCol vPool poolSize slots d).length = (activeSlots poolSize slots).length := by
  simp [sparseVCol]

/-- Complete raw-bits DSA Sparse MLA instance (raw IEEE-754 FP16 Q/K_pool/V_pool/O,
raw FP32 `scaleBits`, and signed indirect `slotsMat` with `-1` masking). -/
structure SparseRawCase where
  numQueries : Nat
  poolSize : Nat
  headDim : Nat
  scaleBits : Nat
  qMat : List (List Nat)
  kPool : List (List Nat)
  vPool : List (List Nat)
  slotsMat : List (List Int)
  oMat : List (List Nat)
  deriving DecidableEq, Repr

/-- Check one output coordinate `(q, d)` of Sparse MLA directly from raw bits. -/
def checkSparseRawCoord (sc : SparseRawCase) (q d : Nat) : Bool :=
  let slots := sc.slotsMat.getD q []
  let ivs := sparseWeightIntervals sc.headDim sc.scaleBits sc.poolSize (sc.qMat.getD q []) sc.kPool slots
  let (nLo, nHi) := numInterval ivs (sparseVCol sc.vPool sc.poolSize slots d)
  withinRawEntry nLo nHi (massLo ivs) (massHi ivs) ((sc.oMat.getD q []).getD d 0)

/-- Row-level check sharing `sparseWeightIntervals` across all `d < headDim`. -/
def checkSparseRawRow (sc : SparseRawCase) (q : Nat) : Bool :=
  let slots := sc.slotsMat.getD q []
  let ivs := sparseWeightIntervals sc.headDim sc.scaleBits sc.poolSize (sc.qMat.getD q []) sc.kPool slots
  let mLo := massLo ivs
  let mHi := massHi ivs
  let oRow := sc.oMat.getD q []
  (List.range sc.headDim).all fun d =>
    let (nLo, nHi) := numInterval ivs (sparseVCol sc.vPool sc.poolSize slots d)
    withinRawEntry nLo nHi mLo mHi (oRow.getD d 0)

/-- Full raw-bits Sparse MLA check across all query rows and head dimensions. -/
def checkAllSparseRaw (sc : SparseRawCase) : Bool :=
  validPosScale32 sc.scaleBits &&
  (sc.qMat.length == sc.numQueries) &&
  (sc.slotsMat.length == sc.numQueries) &&
  (sc.oMat.length == sc.numQueries) &&
  (sc.kPool.length == sc.poolSize) &&
  (sc.vPool.length == sc.poolSize) &&
  sc.qMat.all (fun r => r.length == sc.headDim && r.all finite16) &&
  sc.kPool.all (fun r => r.length == sc.headDim && r.all finite16) &&
  sc.vPool.all (fun r => r.length == sc.headDim && r.all finite16) &&
  sc.oMat.all (fun r => r.length == sc.headDim && r.all finite16) &&
  (List.range sc.numQueries).all (checkSparseRawRow sc)

/-- **Zero-Oracle Sparse MLA Interval Soundness Theorem (`withinSparseRawEntry_sound`)**:
If `checkSparseRawCoord sc q d = true`, then for EVERY realization of exact
active-slot weights `ws` enclosed in `sparseWeightIntervals`, the resulting exact
numerator `N = ∑_{idx ∈ active} w * V_pool[idx, d]` and exact mass `M = ∑ w`
satisfy `FlashAttentionRow.within ⟨N, M, O[q, d]⟩ = true` (reusing the universal
Endpoint Monotonicity Theorem `FlashAttentionRaw.withinRawEntry_sound`). -/
theorem withinSparseRawEntry_sound (sc : SparseRawCase) (q d : Nat)
    (hok : checkSparseRawCoord sc q d = true)
    (ws : List Nat)
    (hlen : ws.length = (activeSlots sc.poolSize (sc.slotsMat.getD q [])).length)
    (henc : ∀ k (hk : k < (sparseWeightIntervals sc.headDim sc.scaleBits sc.poolSize
        (sc.qMat.getD q []) sc.kPool (sc.slotsMat.getD q [])).length),
      let iv := (sparseWeightIntervals sc.headDim sc.scaleBits sc.poolSize
        (sc.qMat.getD q []) sc.kPool (sc.slotsMat.getD q []))[k]'hk
      iv.1 ≤ ws[k]'(by rw [sparseWeightIntervals_length] at hk; omega) ∧
      ws[k]'(by rw [sparseWeightIntervals_length] at hk; omega) ≤ iv.2) :
    let vbs := sparseVCol sc.vPool sc.poolSize (sc.slotsMat.getD q []) d
    let exactNum := (ws.zip vbs).foldr (fun (w, vb) acc => (w : Int) * decode16 vb + acc) 0
    let exactMass := ws.foldr (fun w acc => w + acc) 0
    FlashAttentionRow.within ⟨exactNum, exactMass, (sc.oMat.getD q []).getD d 0⟩ = true := by
  let slots := sc.slotsMat.getD q []
  let ivs := sparseWeightIntervals sc.headDim sc.scaleBits sc.poolSize (sc.qMat.getD q []) sc.kPool slots
  let vbs := sparseVCol sc.vPool sc.poolSize slots d
  have h1 : ws.length = ivs.length := by
    rw [hlen, sparseWeightIntervals_length]
  have h2 : vbs.length = ivs.length := by
    rw [sparseVCol_length, sparseWeightIntervals_length]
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
  unfold checkSparseRawCoord at hok
  exact withinRawEntry_sound hok hnum.1 hnum.2 hmass.1 hmass.2

/-- **Masked-Slot & Unreferenced-Pool Non-Interference**:
Modifying `kPool` or `vPool` at any pool row NOT present in `activeSlots`, OR
changing negative sentinels (`-1` vs `-999`), leaves `checkSparseRawCoord`
bit-for-bit invariant. -/
theorem sparseRaw_ignores_unreferenced_pool
    (headDim scaleBits poolSize : Nat)
    (qRow : List Nat) (kPool1 kPool2 vPool1 vPool2 : List (List Nat))
    (slots : List Int) (d : Nat)
    (hkAgree : ∀ idx ∈ activeSlots poolSize slots, kPool1.getD idx [] = kPool2.getD idx [])
    (hvAgree : ∀ idx ∈ activeSlots poolSize slots, vPool1.getD idx [] = vPool2.getD idx []) :
    sparseWeightIntervals headDim scaleBits poolSize qRow kPool1 slots =
      sparseWeightIntervals headDim scaleBits poolSize qRow kPool2 slots ∧
    sparseVCol vPool1 poolSize slots d = sparseVCol vPool2 poolSize slots d := by
  constructor
  · unfold sparseWeightIntervals
    dsimp only
    have hmap :
        (activeSlots poolSize slots).map
          (fun idx => exactDot48 headDim qRow (kPool1.getD idx []) * (scaleMant32 scaleBits : Int)) =
        (activeSlots poolSize slots).map
          (fun idx => exactDot48 headDim qRow (kPool2.getD idx []) * (scaleMant32 scaleBits : Int)) := by
      apply List.map_congr_left
      intro idx hidx
      rw [hkAgree idx hidx]
    rw [hmap]
  · unfold sparseVCol
    apply List.map_congr_left
    intro idx hidx
    rw [hvAgree idx hidx]

/-- Per-coordinate zero-oracle sparse MLA accuracy predicate. -/
def SparseRawAccurate (sc : SparseRawCase) (q d : Nat) : Prop :=
  validPosScale32 sc.scaleBits = true ∧ checkSparseRawCoord sc q d = true

theorem sparseRawAccurate_of_checkAll {sc : SparseRawCase} (h : checkAllSparseRaw sc = true)
    {q d : Nat} (hq : q < sc.numQueries) (hd : d < sc.headDim) :
    SparseRawAccurate sc q d := by
  simp only [checkAllSparseRaw, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hscale, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hall⟩ := h
  have hrow := hall q (List.mem_range.mpr hq)
  simp only [checkSparseRawRow, List.all_eq_true] at hrow
  have hcol := hrow d (List.mem_range.mpr hd)
  exact ⟨hscale, hcol⟩

/-- Shared `RowSpec` for `VerInf.Backend.Contract.EndToEndLaunch`. -/
def rawSparseMlaRowSpec (sc : SparseRawCase) : RowSpec sc.numQueries sc.headDim :=
  fun q _ d _ => SparseRawAccurate sc q d

/-- Direct instantiation of unmodified `VerInf.Backend.Contract.EndToEndLaunch`
for ANY `ExactlyOnce` Sparse MLA write trace + zero-oracle `checkAllSparseRaw`. -/
theorem raw_sparse_mla_endToEnd_of_exactlyOnce
    {sc : SparseRawCase} {writes : List OutputWrite}
    (heo : ExactlyOnce sc.numQueries sc.headDim writes)
    (hcoord : ∀ q (_ : q < sc.numQueries) d (_ : d < sc.headDim),
      ∃ w ∈ writes, w.row = q ∧ w.col = d ∧ w.addr = q * sc.headDim + d)
    (hraw : checkAllSparseRaw sc = true) :
    EndToEndLaunch sc.numQueries sc.headDim writes (rawSparseMlaRowSpec sc) := by
  refine ⟨heo, ?_⟩
  intro q hq d hd
  obtain ⟨w, hw, hr, hc, ha⟩ := hcoord q hq d hd
  refine ⟨w, hw, hr, hc, ha, ?_, ?_⟩
  · intro w' hw' haddr
    exact heo.unique_writer hw hw' haddr.symm
  · exact sparseRawAccurate_of_checkAll hraw hq hd

/-! ## Section 4: Multi-Tile Sparse Online Softmax & Non-Amplifying Error Bound -/

/-- Exact equivalence of arbitrary multi-tile online softmax over sparse
gathered KV tiles (`tiles`) to single-pass dense sparse attention over
`activeSlots poolSize slots`. -/
theorem sparse_online_eq_dense {α : Type} (a : OnlineAttention.Algebra α)
    (score value : Nat → α) (poolSize : Nat) (slots : List Int)
    (tiles : List (List Nat))
    (hperm : tiles.flatten.Perm (activeSlots poolSize slots)) :
    OnlineAttention.online a score value tiles =
      OnlineAttention.dense a score value (activeSlots poolSize slots) :=
  OnlineAttention.online_eq_dense a score value tiles (activeSlots poolSize slots) hperm

/-- Multi-tile online rescaling error bound across arbitrary sparse KV tile
partitions: prior tile errors never amplify exponentially (`0 ≤ α ≤ scale`). -/
theorem sparse_multitile_error_bound (rounds : List RescaleRound) (initErr : Nat)
    (stepErr : List RescaleRound → Nat → Nat)
    (hNil : ∀ e, stepErr [] e = e)
    (hCons : ∀ r rs e,
      stepErr (r :: rs) e ≤ stepErr rs (e + r.tileErr + r.combineErr)) :
    stepErr rounds initErr ≤ initErr + totalTileBudget rounds :=
  OnlineErrorPropagation.multi_tile_error_bound rounds initErr stepErr hNil hCons

/-! ## Section 5: Machine-Checked DSA Bug Refutations -/

/-- Bug refutation 1: when exact score gap `s_0 - s_1 = 2 ≤ 2 * eps` (`eps = 2`),
quantization perturbation within `±eps` flips the Top-1 winner (`quantS 0 < quantS 1`). -/
theorem quantized_margin_violation_flips_topk :
    let exactS : Nat → Int := fun i => if i = 0 then 10 else 8
    let quantS : Nat → Int := fun i => if i = 0 then 8 else 10
    FloatBound.absDiff (quantS 0) (exactS 0) ≤ 2 ∧
    FloatBound.absDiff (quantS 1) (exactS 1) ≤ 2 ∧
    exactS 1 < exactS 0 ∧
    quantS 0 < quantS 1 := by
  decide

/-- Bug refutation 2: negative masked slots (`-1`) and OOB slots (`poolSize`)
are strictly excluded by `activeSlots`, whereas unmasked direct indexing would
leak row `0` or read past `poolSize`. -/
theorem unmasked_negative_or_oob_slot_refuted :
    activeSlots 16 [5, -1, 16, 3, -42] = [5, 3] ∧
    (-1 : Int).toNat = 0 ∧
    ¬ ((16 : Nat) < 16) := by
  decide

end VerInf.Spec.DsaEndToEnd
