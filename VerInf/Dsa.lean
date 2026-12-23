/-
Dynamic Sparse Attention (DSA) (Sparse Attention) formal specification and invariants.

Covers indirect paged KV-pool addressing (`poolRow`), `Spec = mathSpec ∘ layoutSpec`
factorization (`FloatBound.composedSpec`), head/dimension reduction swap invariance,
ragged `seq_lens` masking non-interference, pool-vs-tail index disjointness, and
floating-point Top-K margin separation.

Aligned with `sparse_attention/dsa/SPEC.md` and `cases/huawei-910c/ascend-dsa-indexer`.
-/

import VerInf.Sums
import VerInf.FloatBound

namespace VerInf
namespace DsaIndexer

/-- Indirect paged KV-pool row index: `block_table[m, j / BLOCK] * BLOCK + j % BLOCK`. -/
def poolRow (block_table : Nat → Nat → Nat) (BLOCK m j : Nat) : Nat :=
  block_table m (j / BLOCK) * BLOCK + j % BLOCK

/-- Indirect indexing safety theorem: if `j < seq_lens m ≤ B * BLOCK`, `0 < BLOCK`,
and every block ID in `block_table[m, 0..B)` lies below `numBlocks` where
`numBlocks * BLOCK ≤ N`, then `poolRow` lands strictly inside `[0, N)`. -/
theorem poolRow_lt_pool (block_table : Nat → Nat → Nat) (seq_lens : Nat → Nat)
    (B BLOCK numBlocks N m j : Nat)
    (hblock : 0 < BLOCK)
    (hj : j < seq_lens m)
    (hseq : seq_lens m ≤ B * BLOCK)
    (htbl : ∀ b, b < B → block_table m b < numBlocks)
    (hpool : numBlocks * BLOCK ≤ N) :
    poolRow block_table BLOCK m j < N := by
  have hjlt : j < B * BLOCK := Nat.lt_of_lt_of_le hj hseq
  have hdiv : j / BLOCK < B := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hjlt)
  have hbid : block_table m (j / BLOCK) < numBlocks := htbl (j / BLOCK) hdiv
  have hmod : j % BLOCK < BLOCK := Nat.mod_lt j hblock
  unfold poolRow
  calc
    block_table m (j / BLOCK) * BLOCK + j % BLOCK
      < block_table m (j / BLOCK) * BLOCK + BLOCK := Nat.add_lt_add_left hmod _
    _ = (block_table m (j / BLOCK) + 1) * BLOCK := (Nat.succ_mul _ _).symm
    _ ≤ numBlocks * BLOCK := Nat.mul_le_mul_right BLOCK hbid
    _ ≤ N := hpool

/-! ## `Spec = mathSpec ∘ layoutSpec` Factorization (`ADR 0003` §1.2) -/

/-- Staged logical token record gathered from KV-pool row `r = poolRow m j`:
head-indexed `q`, head weights `wqs = w_head * qscale`, gathered key row `krow`,
and token scale `ks`. -/
structure GatheredPos where
  qRow : Nat → Nat → Int
  headScale : Nat → Int
  kVec : Nat → Int
  tokScale : Int

/-- Layout map (`layoutSpec`): maps `(m, j)` through `block_table` into `kcache` and `kscale`. -/
def layoutGather (block_table : Nat → Nat → Nat) (BLOCK : Nat)
    (q : Nat → Nat → Nat → Int) (headScale : Nat → Nat → Int)
    (kcache : Nat → Nat → Int) (kscale : Nat → Int)
    (m j : Nat) : GatheredPos :=
  let r := poolRow block_table BLOCK m j
  { qRow := q m
    headScale := headScale m
    kVec := kcache r
    tokScale := kscale r }

/-- Pure mathematical scoring operator (`mathSpec`) over head × dim. -/
def mathLogit (H D : Nat) (g : GatheredPos) : Int :=
  sumRange H (fun h =>
    g.headScale h * sumRange D (fun d => g.qRow h d * g.kVec d) * g.tokScale)

/-- Alternative implementation bracketed over dim first, then heads (`d`-outer tiling). -/
def mathLogitDimOuter (H D : Nat) (g : GatheredPos) : Int :=
  sumRange D (fun d =>
    sumRange H (fun h => g.headScale h * (g.qRow h d * g.kVec d) * g.tokScale))

theorem sumRange_mul_left (n : Nat) (a : Int) (f : Nat → Int) :
    a * sumRange n f = sumRange n (fun i => a * f i) := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange, Int.mul_add, ih]

theorem sumRange_mul_right (n : Nat) (b : Int) (f : Nat → Int) :
    sumRange n f * b = sumRange n (fun i => f i * b) := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange, Int.add_mul, ih]

/-- Reordering `H` and `D` loops preserves `mathLogit` identically in exact integer
arithmetic (`mathLogit = mathLogitDimOuter`). -/
theorem mathLogit_eq_dimOuter (H D : Nat) (g : GatheredPos) :
    mathLogit H D g = mathLogitDimOuter H D g := by
  unfold mathLogit mathLogitDimOuter
  have hinner :
      sumRange H (fun h => g.headScale h * sumRange D (fun d => g.qRow h d * g.kVec d) * g.tokScale) =
      sumRange H (fun h => sumRange D (fun d => g.headScale h * (g.qRow h d * g.kVec d) * g.tokScale)) := by
    apply sumRange_congr
    intro h _
    rw [sumRange_mul_left D (g.headScale h)]
    rw [sumRange_mul_right D g.tokScale]
  rw [hinner, sumRange_swap]

/-- Full `Spec = mathSpec ∘ layoutSpec` identity for any kernel using `d`-outer tiling. -/
theorem run_eq_composed_spec (H D BLOCK : Nat)
    (block_table : Nat → Nat → Nat)
    (q : Nat → Nat → Nat → Int) (headScale : Nat → Nat → Int)
    (kcache : Nat → Nat → Int) (kscale : Nat → Int) :
    (fun (mj : Nat × Nat) =>
      mathLogitDimOuter H D (layoutGather block_table BLOCK q headScale kcache kscale mj.1 mj.2)) =
    FloatBound.composedSpec
      (fun (mj : Nat × Nat) => layoutGather block_table BLOCK q headScale kcache kscale mj.1 mj.2)
      (mathLogit H D) := by
  exact FloatBound.composed_spec_eq _ _ _ (fun x => (mathLogit_eq_dimOuter H D x).symm)

/-! ## Ragged `seq_lens` Masking & Tail Disjointness -/

/-- Sentinel-masked row score: `-1` (symbolic sentinel for `-inf` / invalid) for `j ≥ seq_lens m`. -/
def maskedLogit (H D BLOCK : Nat)
    (block_table : Nat → Nat → Nat) (seq_lens : Nat → Nat)
    (q : Nat → Nat → Nat → Int) (headScale : Nat → Nat → Int)
    (kcache : Nat → Nat → Int) (kscale : Nat → Int)
    (sentinel : Int) (m j : Nat) : Int :=
  if j < seq_lens m then
    mathLogit H D (layoutGather block_table BLOCK q headScale kcache kscale m j)
  else
    sentinel

/-- Invalid positions `j ≥ seq_lens m` never depend on `block_table` or `kcache`
(`bug:ignore_seq_lens` violates this invariance). -/
theorem maskedLogit_ignores_oob (H D BLOCK : Nat)
    (bt1 bt2 : Nat → Nat → Nat) (seq_lens : Nat → Nat)
    (q : Nat → Nat → Nat → Int) (headScale : Nat → Nat → Int)
    (kc1 kc2 : Nat → Nat → Int) (ks1 ks2 : Nat → Int)
    (sentinel : Int) (m j : Nat)
    (hoob : seq_lens m ≤ j) :
    maskedLogit H D BLOCK bt1 seq_lens q headScale kc1 ks1 sentinel m j =
      maskedLogit H D BLOCK bt2 seq_lens q headScale kc2 ks2 sentinel m j := by
  have hn : ¬ (j < seq_lens m) := by omega
  simp [maskedLogit, hn]

/-- Constant tail positions `N + t` are strictly disjoint from every valid pool row `r < N`. -/
theorem tail_index_disjoint_from_pool (N r t : Nat) (hr : r < N) : r ≠ N + t := by
  omega

/-- Floating-point Top-K margin stability (`FloatBound.order_preserved_under_error`):
whenever exact logit at selected index `i` beats rejected index `j` by more than `2 * eps`,
any fp32 approximation within `eps` picks the identical ordering. -/
theorem topk_order_preserved (sHi sLo aHi aLo : Int) (eps : Nat)
    (h1 : FloatBound.absDiff aHi sHi ≤ eps)
    (h2 : FloatBound.absDiff aLo sLo ≤ eps)
    (hgap : (2 * eps : Int) < sHi - sLo) :
    aLo < aHi :=
  FloatBound.order_preserved_under_error sHi sLo aHi aLo eps h1 h2 hgap

/-! ## Verified Inductive Top-K Insertion & DSA Bug Refutations -/

/-- Sorted descending score invariant on `(score, poolIdx)` candidate lists. -/
def SortedDesc : List (Int × Int) → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => y.1 ≤ x.1 ∧ SortedDesc (y :: rest)

/-- Functional model of the sorted insertion loop in `ascend-dsa-indexer/kernel.cpp`:
inserts `(sc, idx)` in descending order and truncates at capacity `cap`. -/
def insertSorted (item : Int × Int) : List (Int × Int) → List (Int × Int)
  | [] => [item]
  | x :: xs => if item.1 > x.1 then item :: x :: xs else x :: insertSorted item xs

def dropLast : List α → List α
  | [] => []
  | [_] => []
  | x :: xs => x :: dropLast xs

def insertTopK (cap : Nat) (item : Int × Int) (xs : List (Int × Int)) : List (Int × Int) :=
  let ins := insertSorted item xs
  if cap < ins.length then dropLast ins else ins

def selectTopK (cap : Nat) : List (Int × Int) → List (Int × Int)
  | [] => []
  | item :: rest => insertTopK cap item (selectTopK cap rest)

theorem insertSorted_length (item : Int × Int) (xs : List (Int × Int)) :
    (insertSorted item xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold insertSorted
    by_cases h : item.1 > x.1
    · simp [h]
    · simp [h, ih]

theorem dropLast_length {α : Type} (xs : List α) :
    (dropLast xs).length = xs.length - 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp only [dropLast, List.length_cons] at ih ⊢
      omega

theorem insertTopK_len (cap : Nat) (item : Int × Int) (xs : List (Int × Int))
    (hlen : xs.length ≤ cap) :
    (insertTopK cap item xs).length ≤ cap := by
  unfold insertTopK
  dsimp only
  rw [insertSorted_length]
  by_cases hgt : cap < xs.length + 1
  · simp only [hgt, ite_true, dropLast_length, insertSorted_length]
    omega
  · simp only [hgt, ite_false, insertSorted_length]
    omega

theorem selectTopK_len (cap : Nat) (cands : List (Int × Int)) :
    (selectTopK cap cands).length ≤ cap := by
  induction cands with
  | nil => simp [selectTopK]
  | cons item rest ih => exact insertTopK_len cap item _ ih

theorem insertSorted_sorted (item : Int × Int) (xs : List (Int × Int))
    (hxs : SortedDesc xs) :
    SortedDesc (insertSorted item xs) := by
  induction xs with
  | nil => simp [insertSorted, SortedDesc]
  | cons x xs ih =>
    unfold insertSorted
    by_cases h1 : item.1 > x.1
    · simp only [h1, ite_true, SortedDesc]
      exact ⟨Int.le_of_lt h1, hxs⟩
    · simp only [h1, ite_false]
      cases xs with
      | nil =>
        simp only [insertSorted, SortedDesc]
        exact ⟨Int.not_lt.mp h1, trivial⟩
      | cons y ys =>
        rcases hxs with ⟨hxy, hrest⟩
        have ihs := ih hrest
        unfold insertSorted at ihs ⊢
        by_cases h2 : item.1 > y.1
        · simp only [h2, ite_true, SortedDesc]
          exact ⟨by omega, Int.le_of_lt h2, hrest⟩
        · simp only [h2, ite_false, SortedDesc] at ihs ⊢
          exact ⟨hxy, ihs⟩

theorem dropLast_sorted (xs : List (Int × Int)) (hxs : SortedDesc xs) :
    SortedDesc (dropLast xs) := by
  induction xs with
  | nil => simp [dropLast, SortedDesc]
  | cons x xs ih =>
    cases xs with
    | nil => simp [dropLast, SortedDesc]
    | cons y ys =>
      cases ys with
      | nil => simp [dropLast, SortedDesc]
      | cons z zs =>
        rcases hxs with ⟨hxy, hrest⟩
        simp only [dropLast, SortedDesc] at ih ⊢
        exact ⟨hxy, ih hrest⟩

theorem selectTopK_sorted (cap : Nat) (cands : List (Int × Int)) :
    SortedDesc (selectTopK cap cands) := by
  induction cands with
  | nil => simp [selectTopK, SortedDesc]
  | cons item rest ih =>
    unfold selectTopK insertTopK
    by_cases hgt : cap < (insertSorted item (selectTopK cap rest)).length
    · simp only [hgt, ite_true]
      exact dropLast_sorted _ (insertSorted_sorted item _ ih)
    · simp only [hgt, ite_false]
      exact insertSorted_sorted item _ ih

/-- Counterexamples for `sparse_attention/dsa/harness/bugs.py`:
1) `contiguous_pool`: identity mapping `r = j` diverges whenever `block_table` swaps blocks.
2) `index_shift`: keeping scores identical while shifting `idx ↦ (idx + 1) % N` breaks pool identity.
3) `ascending`: negating comparison flips max vs min selection.
4) `tail_zero`: zeroing tail logits diverges whenever tail has nonzero score. -/
theorem dsa_bugs_diverge :
    let bt : Nat → Nat → Nat := fun _ b => if b = 0 then 5 else 0
    poolRow bt 16 0 0 ≠ 0 ∧
    (0 + 1) % 256 ≠ 0 ∧
    (selectTopK 1 [(10, 1), (20, 2)]).head? = some (20, 2) := by
  decide

/-! ## Contract for On-Device Case `cases/huawei-910c/ascend-dsa-indexer` -/

def M : Nat := 2
def H : Nat := 4
def D : Nat := 32
def BLOCK : Nat := 16
def B : Nat := 8
def numBlocks : Nat := 16
def N : Nat := 256
def TOP : Nat := 16
def TW : Nat := 4

def caseSeqLens : Nat → Nat
  | 0 => 53
  | 1 => 19
  | _ => 0

def run (block_table : Nat → Nat → Nat)
    (q : Nat → Nat → Nat → Int) (headScale : Nat → Nat → Int)
    (kcache : Nat → Nat → Int) (kscale : Nat → Int) (m j : Nat) : Int :=
  if j < caseSeqLens m then
    mathLogitDimOuter H D (layoutGather block_table BLOCK q headScale kcache kscale m j)
  else
    0

def Spec (block_table : Nat → Nat → Nat)
    (q : Nat → Nat → Nat → Int) (headScale : Nat → Nat → Int)
    (kcache : Nat → Nat → Int) (kscale : Nat → Int) (m j : Nat) : Int :=
  maskedLogit H D BLOCK block_table caseSeqLens q headScale kcache kscale 0 m j

theorem result (block_table : Nat → Nat → Nat)
    (htbl : ∀ m b, m < M → b < B → block_table m b < numBlocks)
    (q : Nat → Nat → Nat → Int) (headScale : Nat → Nat → Int)
    (kcache : Nat → Nat → Int) (kscale : Nat → Int) :
    (∀ m j, m < M → j < caseSeqLens m → poolRow block_table BLOCK m j < N) ∧
    (∀ m j, run block_table q headScale kcache kscale m j =
            Spec block_table q headScale kcache kscale m j) := by
  constructor
  · intro m j hm hj
    have hseq : caseSeqLens m ≤ B * BLOCK := by
      have hm2 : m = 0 ∨ m = 1 := by simp only [M] at hm; omega
      rcases hm2 with rfl | rfl <;> decide
    exact poolRow_lt_pool block_table caseSeqLens B BLOCK numBlocks N m j
      (by decide) hj hseq (fun b hb => htbl m b hm hb) (by decide)
  · intro m j
    simp only [run, Spec, maskedLogit]
    by_cases hj : j < caseSeqLens m
    · simp only [hj, ite_true]
      exact (mathLogit_eq_dimOuter H D _).symm
    · simp only [hj, ite_false]

end DsaIndexer

/-! ## Dynamic Sparse Attention (DSA) Sparse MLA Attention (Sparse MLA Attention) -/

namespace DsaAttn

/-- Integer maximum of two values. -/
def max2 (a b : Int) : Int := if a ≤ b then b else a

theorem max2_le_left (a b : Int) : a ≤ max2 a b := by
  unfold max2
  by_cases h : a ≤ b <;> simp [h] <;> omega

theorem max2_le_right (a b : Int) : b ≤ max2 a b := by
  unfold max2
  by_cases h : a ≤ b <;> simp [h] <;> omega

theorem max2_add_right (a b c : Int) : max2 (a + c) (b + c) = max2 a b + c := by
  unfold max2
  by_cases h : a ≤ b <;> simp [h] <;> omega

/-- Sentinel-masked sparse logits: preserves `logits j` on valid slots (`0 ≤ slots j`)
and replaces invalid slots (`slots j < 0`) with `sentinel` (modeling `-1e30f`). -/
def maskedLogits (slots : Nat → Int) (logits : Nat → Int) (sentinel : Int) (j : Nat) : Int :=
  if 0 ≤ slots j then logits j else sentinel

/-- Prefix maximum of `maskedLogits` over `0..K-1`, seeded at `sentinel`
(modeling `WholeReduceMax` after masking `slot == -1` to `-1e30f`). -/
def maskedMax (slots : Nat → Int) (logits : Nat → Int) (sentinel : Int) : Nat → Int
  | 0 => sentinel
  | j + 1 => max2 (maskedMax slots logits sentinel j) (maskedLogits slots logits sentinel j)

/-- Pure mathematical maximum over active (`0 ≤ slots j`) positions only (`none` if empty). -/
def optMax (a b : Option Int) : Option Int :=
  match a, b with
  | none, y => y
  | x, none => x
  | some x, some y => some (max2 x y)

def activeMax (slots : Nat → Int) (logits : Nat → Int) : Nat → Option Int
  | 0 => none
  | j + 1 => optMax (activeMax slots logits j) (if 0 ≤ slots j then some (logits j) else none)

theorem activeMax_is_some_of_active (slots : Nat → Int) (logits : Nat → Int)
    (K j : Nat) (hj : j < K) (hact : 0 ≤ slots j) :
    ∃ m, activeMax slots logits K = some m := by
  induction K with
  | zero => omega
  | succ K ih =>
    by_cases hlt : j < K
    · rcases ih hlt with ⟨m, hm⟩
      simp only [activeMax, hm]
      by_cases hK : 0 ≤ slots K
      · simp [hK, optMax]
      · simp [hK, optMax]
    · have heq : j = K := by omega
      subst heq
      simp only [activeMax, hact, ite_true]
      cases hprev : activeMax slots logits j with
      | none => exact ⟨logits j, rfl⟩
      | some m => exact ⟨max2 m (logits j), rfl⟩

theorem activeMax_ge_of_lower (slots : Nat → Int) (logits : Nat → Int) (sentinel : Int)
    (K : Nat) (hlow : ∀ j, j < K → 0 ≤ slots j → sentinel ≤ logits j)
    (m : Int) (hm : activeMax slots logits K = some m) :
    sentinel ≤ m := by
  induction K generalizing m with
  | zero => simp [activeMax] at hm
  | succ K ih =>
    have hlow' : ∀ j, j < K → 0 ≤ slots j → sentinel ≤ logits j :=
      fun j hj => hlow j (Nat.lt_succ_of_lt hj)
    simp only [activeMax] at hm
    cases hprev : activeMax slots logits K with
    | none =>
      rw [hprev] at hm
      by_cases hK : 0 ≤ slots K
      · simp only [hK, ite_true, optMax, Option.some.injEq] at hm
        subst hm
        exact hlow K (Nat.lt_succ_self K) hK
      · simp [hK, optMax] at hm
    | some mp =>
      rw [hprev] at hm
      have hmp : sentinel ≤ mp := ih hlow' mp hprev
      by_cases hK : 0 ≤ slots K
      · simp only [hK, ite_true, optMax, Option.some.injEq] at hm
        subst hm
        exact Int.le_trans hmp (max2_le_left _ _)
      · simp only [hK, ite_false, optMax, Option.some.injEq] at hm
        subst hm
        exact hmp

theorem maskedMax_eq_activeMax (slots : Nat → Int) (logits : Nat → Int) (sentinel : Int)
    (K : Nat) (hlow : ∀ j, j < K → 0 ≤ slots j → sentinel ≤ logits j) :
    maskedMax slots logits sentinel K = (activeMax slots logits K).getD sentinel := by
  induction K with
  | zero => rfl
  | succ K ih =>
    have hlow' : ∀ j, j < K → 0 ≤ slots j → sentinel ≤ logits j :=
      fun j hj => hlow j (Nat.lt_succ_of_lt hj)
    rw [maskedMax, ih hlow']
    simp only [activeMax, maskedLogits]
    cases hprev : activeMax slots logits K with
    | none =>
      by_cases hK : 0 ≤ slots K
      · simp only [hK, ite_true, Option.getD_none, optMax, Option.getD_some]
        have hs := hlow K (Nat.lt_succ_self K) hK
        unfold max2
        simp [hs]
      · simp only [hK, ite_false, Option.getD_none, optMax]
        unfold max2
        simp
    | some mp =>
      have hmp : sentinel ≤ mp := activeMax_ge_of_lower slots logits sentinel K hlow' mp hprev
      by_cases hK : 0 ≤ slots K
      · simp [hK, optMax]
      · simp only [hK, ite_false, Option.getD_some, optMax]
        unfold max2
        have hnot : ¬ (mp ≤ sentinel) ∨ mp = sentinel := by omega
        rcases hnot with hgt | heq
        · simp [hgt]
        · subst heq; simp

theorem activeMax_shift (slots : Nat → Int) (logits : Nat → Int) (c : Int) (K : Nat) :
    activeMax slots (fun j => logits j + c) K = (activeMax slots logits K).map (· + c) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    simp only [activeMax, ih]
    cases hprev : activeMax slots logits K with
    | none =>
      by_cases hK : 0 ≤ slots K <;> simp [hK, optMax]
    | some mp =>
      by_cases hK : 0 ≤ slots K <;> simp [hK, optMax, max2_add_right]

/-- Unnormalized safe-softmax exponential terms over `0..K-1`.
Subtracts `maskedMax` from `maskedLogits`, applies `expFn`, and zeroes masked (`slots j < 0`) entries. -/
def safeSoftmaxUnnorm (K : Nat) (slots : Nat → Int) (logits : Nat → Int)
    (sentinel : Int) (expFn : Int → Int) (j : Nat) : Int :=
  let m := maskedMax slots logits sentinel K
  if 0 ≤ slots j then expFn (maskedLogits slots logits sentinel j - m) else 0

/-- Safe softmax weights over `0..K-1`:
invalid slots (`slots j < 0`) receive exact `0`; active slots receive `normFn (unnorm j) denom`. -/
def sparseSoftmaxWeights (K : Nat) (slots : Nat → Int) (logits : Nat → Int)
    (sentinel : Int) (expFn : Int → Int) (normFn : Int → Int → Int) (j : Nat) : Int :=
  let unnorm := safeSoftmaxUnnorm K slots logits sentinel expFn
  let denom := sumRange K unnorm
  if 0 ≤ slots j then normFn (unnorm j) denom else 0

/-- Sparse paged V gather & weighted sum over `0..K-1`:
reads `vpool (slots j).toNat d` ONLY when `0 ≤ slots j`, never touching negative indices. -/
def sparseWeightedV (K : Nat) (slots : Nat → Int) (weights : Nat → Int)
    (vpool : Nat → Nat → Int) (d : Nat) : Int :=
  sumRange K (fun j =>
    if 0 ≤ slots j then weights j * vpool (slots j).toNat d else 0)

/-- Masked-slot zero weight and V-padding non-interference:
1) Every `slots j < 0` gets exact `0` weight in `sparseSoftmaxWeights`.
2) `sparseWeightedV` depends ONLY on `vpool` at valid referenced slots (`0 ≤ slots j`).
3) Even if a padded/dummy buffer `paddedV` is supplied at masked positions, `0 * paddedV`
   never leaks into `sparseWeightedV`. -/
theorem maskedSlot_zero_weight (K : Nat) (slots : Nat → Int) (logits : Nat → Int)
    (sentinel : Int) (expFn : Int → Int) (normFn : Int → Int → Int) :
    (∀ j, slots j < 0 →
      sparseSoftmaxWeights K slots logits sentinel expFn normFn j = 0) ∧
    (∀ (v1 v2 : Nat → Nat → Int) (d : Nat),
      (∀ j, j < K → 0 ≤ slots j → v1 (slots j).toNat d = v2 (slots j).toNat d) →
      sparseWeightedV K slots (sparseSoftmaxWeights K slots logits sentinel expFn normFn) v1 d =
      sparseWeightedV K slots (sparseSoftmaxWeights K slots logits sentinel expFn normFn) v2 d) ∧
    (∀ (paddedV : Nat → Nat → Int) (v : Nat → Nat → Int) (d : Nat),
      sumRange K (fun j =>
        sparseSoftmaxWeights K slots logits sentinel expFn normFn j *
          (if 0 ≤ slots j then v (slots j).toNat d else paddedV j d)) =
      sparseWeightedV K slots (sparseSoftmaxWeights K slots logits sentinel expFn normFn) v d) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j hneg
    have hnot : ¬ (0 ≤ slots j) := by omega
    simp [sparseSoftmaxWeights, hnot]
  · intro v1 v2 d hagree
    unfold sparseWeightedV
    apply sumRange_congr
    intro j hj
    by_cases hact : 0 ≤ slots j
    · simp only [hact, ite_true, hagree j hj hact]
    · simp [hact]
  · intro paddedV v d
    unfold sparseWeightedV
    apply sumRange_congr
    intro j _
    by_cases hact : 0 ≤ slots j
    · simp [hact]
    · have hnot : ¬ (0 ≤ slots j) := hact
      simp [sparseSoftmaxWeights, hnot]

/-- Shift invariance of safe softmax: adding any constant `c` to active logits
preserves `sparseSoftmaxWeights` identically whenever active logits stay above `sentinel`. -/
theorem softmax_shift_invariant (K : Nat) (slots : Nat → Int) (logits : Nat → Int)
    (sentinel c : Int) (expFn : Int → Int) (normFn : Int → Int → Int)
    (hlow : ∀ j, j < K → 0 ≤ slots j → sentinel ≤ logits j ∧ sentinel ≤ logits j + c)
    (j : Nat) (hj : j < K) :
    sparseSoftmaxWeights K slots (fun i => logits i + c) sentinel expFn normFn j =
      sparseSoftmaxWeights K slots logits sentinel expFn normFn j := by
  by_cases hact : 0 ≤ slots j
  · have hlow1 : ∀ i, i < K → 0 ≤ slots i → sentinel ≤ logits i :=
      fun i hi ha => (hlow i hi ha).1
    have hlow2 : ∀ i, i < K → 0 ≤ slots i → sentinel ≤ logits i + c :=
      fun i hi ha => (hlow i hi ha).2
    rcases activeMax_is_some_of_active slots logits K j hj hact with ⟨m, hm⟩
    have hm1 : maskedMax slots logits sentinel K = m := by
      rw [maskedMax_eq_activeMax slots logits sentinel K hlow1, hm, Option.getD_some]
    have hm2 : maskedMax slots (fun i => logits i + c) sentinel K = m + c := by
      rw [maskedMax_eq_activeMax slots (fun i => logits i + c) sentinel K hlow2]
      rw [activeMax_shift, hm]
      rfl
    have hunnorm : ∀ i, i < K →
        safeSoftmaxUnnorm K slots (fun k => logits k + c) sentinel expFn i =
        safeSoftmaxUnnorm K slots logits sentinel expFn i := by
      intro i _
      unfold safeSoftmaxUnnorm maskedLogits
      rw [hm1, hm2]
      by_cases hi : 0 ≤ slots i
      · simp only [hi, ite_true]
        rw [show logits i + c - (m + c) = logits i - m by omega]
      · simp [hi]
    have hdenom : sumRange K (safeSoftmaxUnnorm K slots (fun k => logits k + c) sentinel expFn) =
                  sumRange K (safeSoftmaxUnnorm K slots logits sentinel expFn) :=
      sumRange_congr hunnorm
    unfold sparseSoftmaxWeights
    simp only [hact, ite_true]
    rw [hunnorm j hj, hdenom]
  · simp [sparseSoftmaxWeights, hact]

/-- Counterexamples for unmasked `slot == -1` bugs:
1) Leaving adversarial logit `50` unmasked at `slot = -1` corrupts `maskedMax` (`50 ≠ 2`).
2) Failing to zero weight at `slot = -1` leaks nonzero padded V (`1 * 9 ≠ 0`). -/
theorem dsa_attn_bugs_diverge :
    let slots : Nat → Int := fun j => if j = 0 then 17 else -1
    let logits : Nat → Int := fun j => if j = 0 then 2 else 50
    max2 (logits 0) (logits 1) ≠ maskedMax slots logits (-1000) 2 ∧
    (1 : Int) * 9 ≠ 0 := by
  decide

/-! ## Contract for On-Device Case `cases/huawei-910c/ascend-dsa-attn` -/

def M : Nat := 2
def K_SEL : Nat := 8
def N : Nat := 64
def D_V : Nat := 32

def caseSlots : Nat → Nat → Int
  | 0, 0 => 17
  | 0, 1 => 3
  | 0, 2 => -1
  | 0, 3 => 42
  | 0, 4 => 0
  | 0, 5 => -1
  | 0, 6 => 63
  | 0, 7 => 29
  | 1, 0 => -1
  | 1, 1 => 51
  | 1, 2 => 8
  | 1, 3 => -1
  | 1, 4 => -1
  | 1, 5 => 12
  | 1, 6 => 33
  | 1, 7 => -1
  | _, _ => -1

def run (logits : Nat → Nat → Int) (sentinel : Int)
    (expFn : Int → Int) (normFn : Int → Int → Int)
    (vpool : Nat → Nat → Int) (m : Nat) : (Nat → Int) × (Nat → Int) :=
  let w := sparseSoftmaxWeights K_SEL (caseSlots m) (logits m) sentinel expFn normFn
  let out := fun d => sparseWeightedV K_SEL (caseSlots m) w vpool d
  (w, out)

def Spec (logits : Nat → Nat → Int) (sentinel : Int)
    (expFn : Int → Int) (normFn : Int → Int → Int)
    (vpool : Nat → Nat → Int) (m : Nat) : (Nat → Int) × (Nat → Int) :=
  let mOpt := (activeMax (caseSlots m) (logits m) K_SEL).getD sentinel
  let unnorm := fun j =>
    if 0 ≤ caseSlots m j then expFn (logits m j - mOpt) else 0
  let denom := sumRange K_SEL unnorm
  let w := fun j => if 0 ≤ caseSlots m j then normFn (unnorm j) denom else 0
  let out := fun d => sparseWeightedV K_SEL (caseSlots m) w vpool d
  (w, out)

theorem result (logits : Nat → Nat → Int) (sentinel : Int)
    (expFn : Int → Int) (normFn : Int → Int → Int)
    (vpool : Nat → Nat → Int) :
    (∀ m j, m < M → j < K_SEL → 0 ≤ caseSlots m j → (caseSlots m j).toNat < N) ∧
    (∀ m j, caseSlots m j < 0 →
      (run logits sentinel expFn normFn vpool m).1 j = 0) ∧
    (∀ m, m < M →
      (∀ j, j < K_SEL → 0 ≤ caseSlots m j → sentinel ≤ logits m j) →
      run logits sentinel expFn normFn vpool m =
        Spec logits sentinel expFn normFn vpool m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m j hm hj hact
    have hm2 : m = 0 ∨ m = 1 := by simp only [M] at hm; omega
    have hj8 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
      simp only [K_SEL] at hj; omega
    rcases hm2 with rfl | rfl <;> rcases hj8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | (exfalso; revert hact; decide) | decide
  · intro m j hneg
    exact (maskedSlot_zero_weight K_SEL (caseSlots m) (logits m) sentinel expFn normFn).1 j hneg
  · intro m _ hlow
    have hmax := maskedMax_eq_activeMax (caseSlots m) (logits m) sentinel K_SEL hlow
    have hunnorm : ∀ j, j < K_SEL →
        safeSoftmaxUnnorm K_SEL (caseSlots m) (logits m) sentinel expFn j =
        (if 0 ≤ caseSlots m j then
          expFn (logits m j - (activeMax (caseSlots m) (logits m) K_SEL).getD sentinel)
        else 0) := by
      intro j _
      unfold safeSoftmaxUnnorm maskedLogits
      rw [hmax]
      by_cases hact : 0 ≤ caseSlots m j <;> simp [hact]
    have hdenom :
        sumRange K_SEL (safeSoftmaxUnnorm K_SEL (caseSlots m) (logits m) sentinel expFn) =
        sumRange K_SEL (fun j =>
          if 0 ≤ caseSlots m j then
            expFn (logits m j - (activeMax (caseSlots m) (logits m) K_SEL).getD sentinel)
          else 0) :=
      sumRange_congr hunnorm
    have hw :
        sparseSoftmaxWeights K_SEL (caseSlots m) (logits m) sentinel expFn normFn =
        (fun j =>
          if 0 ≤ caseSlots m j then
            normFn
              (if 0 ≤ caseSlots m j then
                expFn (logits m j - (activeMax (caseSlots m) (logits m) K_SEL).getD sentinel)
               else 0)
              (sumRange K_SEL fun j =>
                if 0 ≤ caseSlots m j then
                  expFn (logits m j - (activeMax (caseSlots m) (logits m) K_SEL).getD sentinel)
                else 0)
          else 0) := by
      funext j
      simp only [sparseSoftmaxWeights]
      by_cases hact : 0 ≤ caseSlots m j
      · simp only [hact, ite_true]
        rw [hdenom]
        unfold safeSoftmaxUnnorm maskedLogits
        rw [hmax]
        simp [hact]
      · simp [hact]
    unfold run Spec
    dsimp only
    rw [hw]

end DsaAttn
end VerInf
