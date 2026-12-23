import VerInf.Numeric.Binary
import VerInf.Spec.Softmax
import VerInf.Backend.Contract

/-! Shared mathematical specification for FlashAttention in `VerInf.Spec`.

Provides pure Lean 4.19 core theorems (`0 sorry`, `0 native_decide`, standard
axioms only) for fused online-rescaling attention and directly instantiates the
unmodified `VerInf.Backend.Contract.EndToEndLaunch` contract:
1. Exact scaled-integer attention numerator `attnNum` and denominator `mass`.
2. Scale / shift invariance (`attn_scale_invariance`).
3. Exact two-block FlashAttention online-softmax merge conservation
   (`online_block_merge_mass` and `online_block_merge_num`).
4. Value convex-hull range conservation (`convex_hull_bounds`).
5. Exact causal mask soundness (`causal_mask_soundness_mass` / `_num`).
6. Per-output FP16 accuracy specification (`FlashAttentionRow.Matches` /
   `Accurate`), refutations for all-masked zero-mass rows and NaN outputs, and
   `flash_attention_endToEnd_of_rows` targeting `EndToEndLaunch`. -/

namespace VerInf.Spec.FlashAttention

open VerInf.Spec.Softmax

/-- Exact signed-integer sum `∑_{j < n} f j`. -/
def sumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumInt n f + f n

/-- Exact scaled-integer attention numerator `∑_{j < n} w(j) * v(j)`. -/
def attnNum (n : Nat) (w : Nat → Nat) (v : Nat → Int) : Int :=
  sumInt n (fun j => (w j : Int) * v j)

theorem sumInt_congr {n : Nat} {f g : Nat → Int}
    (h : ∀ j < n, f j = g j) : sumInt n f = sumInt n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumInt]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h m (Nat.lt_succ_self m)]

theorem sumInt_scale (n : Nat) (c : Int) (f : Nat → Int) :
    sumInt n (fun j => c * f j) = c * sumInt n f := by
  induction n with
  | zero => simp [sumInt]
  | succ m ih =>
    simp only [sumInt, ih, Int.mul_add]

theorem sumNat_add_split (n1 n2 : Nat) (f : Nat → Nat) :
    sumNat (n1 + n2) f = sumNat n1 f + sumNat n2 (fun j => f (n1 + j)) := by
  induction n2 with
  | zero => simp [sumNat]
  | succ m ih =>
    rw [Nat.add_succ]
    simp only [sumNat]
    rw [ih, Nat.add_assoc]

theorem sumInt_add_split (n1 n2 : Nat) (f : Nat → Int) :
    sumInt (n1 + n2) f = sumInt n1 f + sumInt n2 (fun j => f (n1 + j)) := by
  induction n2 with
  | zero => simp [sumInt]
  | succ m ih =>
    rw [Nat.add_succ]
    simp only [sumInt]
    rw [ih, Int.add_assoc]

/-- Scaling all unnormalized attention weights by `c` scales the numerator by `c`. -/
theorem attnNum_scale (n c : Nat) (w : Nat → Nat) (v : Nat → Int) :
    attnNum n (fun j => c * w j) v = (c : Int) * attnNum n w v := by
  unfold attnNum
  have hfn : (fun j => ((c * w j : Nat) : Int) * v j) =
      (fun j => (c : Int) * ((w j : Int) * v j)) := by
    funext j
    rw [Int.natCast_mul, Int.mul_assoc]
  rw [hfn, sumInt_scale]

/-- Exact log-space shift invariance of attention output ratios:
scaling all weights `w` by `c` preserves `attnNum / mass`. -/
theorem attn_scale_invariance (n c : Nat) (w : Nat → Nat) (v : Nat → Int) :
    attnNum n (fun j => c * w j) v * (mass n w : Int) =
      attnNum n w v * (mass n (fun j => c * w j) : Int) := by
  rw [attnNum_scale, mass_scale, Int.natCast_mul]
  ac_rfl

/-- Concatenated weight stream across two KV blocks `[0, n1)` and `[n1, n1 + n2)`
with online-softmax rescaling factors `s1 = exp(m1 - m_new)` and `s2 = exp(m2 - m_new)`. -/
def blockWeight (n1 s1 s2 : Nat) (w1 w2 : Nat → Nat) (j : Nat) : Nat :=
  if j < n1 then s1 * w1 j else s2 * w2 (j - n1)

/-- Concatenated value stream across two KV blocks `[0, n1)` and `[n1, n1 + n2)`. -/
def blockValue (n1 : Nat) (v1 v2 : Nat → Int) (j : Nat) : Int :=
  if j < n1 then v1 j else v2 (j - n1)

/-- Exact FlashAttention online-softmax denominator merge conservation:
merging two rescaled KV blocks equals single-pass normalization mass over the
concatenated key sequence. -/
theorem online_block_merge_mass (n1 n2 s1 s2 : Nat) (w1 w2 : Nat → Nat) :
    mass (n1 + n2) (blockWeight n1 s1 s2 w1 w2) =
      s1 * mass n1 w1 + s2 * mass n2 w2 := by
  unfold mass
  rw [sumNat_add_split]
  have h1 : sumNat n1 (blockWeight n1 s1 s2 w1 w2) = s1 * sumNat n1 w1 := by
    rw [← sumNat_scale]
    apply sumNat_congr
    intro j hj
    simp [blockWeight, hj]
  have h2 : sumNat n2 (fun j => blockWeight n1 s1 s2 w1 w2 (n1 + j)) = s2 * sumNat n2 w2 := by
    rw [← sumNat_scale]
    apply sumNat_congr
    intro j _
    have hge : ¬ (n1 + j < n1) := by omega
    simp [blockWeight, hge, Nat.add_sub_cancel_left]
  rw [h1, h2]

/-- Exact FlashAttention online-softmax numerator merge conservation:
rescaling partial accumulators `O1` by `s1` and `O2` by `s2` equals single-pass
attention accumulation over the concatenated KV sequence. -/
theorem online_block_merge_num (n1 n2 s1 s2 : Nat)
    (w1 w2 : Nat → Nat) (v1 v2 : Nat → Int) :
    attnNum (n1 + n2) (blockWeight n1 s1 s2 w1 w2) (blockValue n1 v1 v2) =
      (s1 : Int) * attnNum n1 w1 v1 + (s2 : Int) * attnNum n2 w2 v2 := by
  unfold attnNum
  rw [sumInt_add_split]
  have h1 : sumInt n1 (fun j => (blockWeight n1 s1 s2 w1 w2 j : Int) * blockValue n1 v1 v2 j) =
      (s1 : Int) * sumInt n1 (fun j => (w1 j : Int) * v1 j) := by
    rw [← sumInt_scale]
    apply sumInt_congr
    intro j hj
    simp [blockWeight, blockValue, hj, Int.natCast_mul, Int.mul_assoc]
  have h2 : sumInt n2 (fun j => (blockWeight n1 s1 s2 w1 w2 (n1 + j) : Int) * blockValue n1 v1 v2 (n1 + j)) =
      (s2 : Int) * sumInt n2 (fun j => (w2 j : Int) * v2 j) := by
    rw [← sumInt_scale]
    apply sumInt_congr
    intro j _
    have hge : ¬ (n1 + j < n1) := by omega
    simp [blockWeight, blockValue, hge, Nat.add_sub_cancel_left, Int.natCast_mul, Int.mul_assoc]
  rw [h1, h2]

/-- Value convex-hull conservation: if every value satisfies `lo ≤ v j ≤ hi`,
then the attention output lies within `[lo, hi]` (in exact fraction form). -/
theorem convex_hull_bounds {n : Nat} {lo hi : Int} (w : Nat → Nat) (v : Nat → Int)
    (hb : ∀ j < n, lo ≤ v j ∧ v j ≤ hi) :
    lo * (mass n w : Int) ≤ attnNum n w v ∧ attnNum n w v ≤ hi * (mass n w : Int) := by
  unfold attnNum mass
  induction n with
  | zero =>
    simp [sumInt, sumNat]
  | succ m ih =>
    have hm := ih (fun j hj => hb j (Nat.lt_succ_of_lt hj))
    have hlast := hb m (Nat.lt_succ_self m)
    have hw : (0 : Int) ≤ (w m : Int) := Int.ofNat_zero_le (w m)
    have hlo_m : lo * (w m : Int) ≤ (w m : Int) * v m := by
      rw [Int.mul_comm lo]
      exact Int.mul_le_mul_of_nonneg_left hlast.1 hw
    have hhi_m : (w m : Int) * v m ≤ hi * (w m : Int) := by
      rw [Int.mul_comm hi]
      exact Int.mul_le_mul_of_nonneg_left hlast.2 hw
    simp only [sumInt, sumNat, Int.natCast_add, Int.mul_add]
    exact ⟨Int.add_le_add hm.1 hlo_m, Int.add_le_add hm.2 hhi_m⟩

/-- Exact causal mask soundness (mass): zeroing all future key weights `j > q`
leaves normalization mass identical to the prefix `[0, q + 1)`. -/
theorem causal_mask_soundness_mass {n q : Nat} (w : Nat → Nat) (hq : q < n)
    (hmask : ∀ j, q < j → j < n → w j = 0) :
    mass n w = mass (q + 1) w := by
  have hsplit : n = (q + 1) + (n - (q + 1)) := by omega
  rw [hsplit]
  unfold mass
  rw [sumNat_add_split]
  have hzero : sumNat (n - (q + 1)) (fun j => w ((q + 1) + j)) = 0 := by
    have hz : sumNat (n - (q + 1)) (fun _ => 0) = 0 := by
      induction (n - (q + 1)) with
      | zero => rfl
      | succ k ih => simp [sumNat, ih]
    rw [← hz]
    apply sumNat_congr
    intro j hj
    exact hmask ((q + 1) + j) (by omega) (by omega)
  rw [hzero, Nat.add_zero]

/-- Exact causal mask soundness (numerator): zeroing all future key weights `j > q`
leaves attention output numerator independent of future value tokens `v j` (`j > q`). -/
theorem causal_mask_soundness_num {n q : Nat} (w : Nat → Nat) (v : Nat → Int) (hq : q < n)
    (hmask : ∀ j, q < j → j < n → w j = 0) :
    attnNum n w v = attnNum (q + 1) w v := by
  have hsplit : n = (q + 1) + (n - (q + 1)) := by omega
  rw [hsplit]
  unfold attnNum
  rw [sumInt_add_split]
  have hzero : sumInt (n - (q + 1)) (fun j => (w ((q + 1) + j) : Int) * v ((q + 1) + j)) = 0 := by
    have hz : sumInt (n - (q + 1)) (fun _ => (0 : Int)) = 0 := by
      induction (n - (q + 1)) with
      | zero => rfl
      | succ k ih => simp [sumInt, ih]
    rw [← hz]
    apply sumInt_congr
    intro j hj
    have hw0 := hmask ((q + 1) + j) (by omega) (by omega)
    simp [hw0]
  rw [hzero, Int.add_zero]

end VerInf.Spec.FlashAttention

namespace VerInf.Spec.FlashAttentionRow

open VerInf.Binary VerInf.Backend.Contract

/-- One observed FlashAttention output element `(query_row, head_dim_col)`:
- `num` is the exact attention numerator `∑_j w_j * v_j` in units of `2⁻²⁴` (`decode16` scale).
- `denom` is the exact normalization mass `∑_j w_j` (must be strictly positive).
- `outBits` is the observed IEEE-754 binary16 output word. -/
structure Entry where
  num : Int
  denom : Nat
  outBits : Nat
  deriving DecidableEq, Repr

def defaultEntry : Entry := ⟨0, 0, 0⟩

/-- Relative tolerance divisor `2⁹ = 512`, matching `RmsRow` and `SoftmaxRow`
(`|y - num/denom| <= 2⁻²⁴ + 2⁻⁹ * |num/denom|`). -/
def relativeDivisor : Nat := 2^9

/-- Decidable signed FP16 enclosure against exact rational attention output `num / denom`. -/
def within (e : Entry) : Bool :=
  let y := decode16 e.outBits
  let q := relativeDivisor
  finite16 e.outBits &&
    Nat.blt 0 e.denom &&
    Nat.ble ((y * (e.denom : Int) - e.num).natAbs * q) (q * e.denom + e.num.natAbs)

/-- Row-level specification for finite FP16 FlashAttention outputs. -/
def Matches (row : List Entry) : Prop :=
  0 < row.length ∧ ∀ k < row.length, within (row.getD k defaultEntry) = true

/-- Computable decision equivalence for certificate generation. -/
theorem matches_iff (row : List Entry) (hn : 0 < row.length) :
    Matches row ↔ row.all within = true := by
  simp only [Matches, hn, true_and, List.all_eq_true]
  constructor
  · intro h e he
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    simpa only [List.getD, List.getElem?_eq_getElem hk, Option.getD_some] using h k hk
  · intro h k hk
    have mem : row.getD k defaultEntry ∈ row := by simp [List.getD, hk]
    exact h _ mem

/-- Per-coordinate rational enclosure for FlashAttention output `k`. -/
def Accurate (row : List Entry) (k : Nat) : Prop :=
  let e := row.getD k defaultEntry
  let y := decode16 e.outBits
  finite16 e.outBits = true ∧
    0 < e.denom ∧
    (y * (e.denom : Int) - e.num).natAbs * relativeDivisor ≤
      relativeDivisor * e.denom + e.num.natAbs

theorem Matches.accurate {row : List Entry} {k : Nat} (h : Matches row)
    (hk : k < row.length) : Accurate row k := by
  have ok := h.2 k hk
  simp only [within, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at ok
  obtain ⟨⟨hf, hpos⟩, hbound⟩ := ok
  exact ⟨hf, hpos, hbound⟩

/-- An all-`-inf` masked row with zero normalization mass (`denom = 0`) refutes `Matches`. -/
theorem all_masked_zero_mass_refutes {row : List Entry} {k : Nat}
    (hk : k < row.length) (hz : (row.getD k defaultEntry).denom = 0) :
    ¬ Matches row := by
  intro h
  have hacc := h.accurate hk
  have hpos : 0 < (row.getD k defaultEntry).denom := hacc.2.1
  omega

/-- A non-finite (NaN / Inf) FP16 attention output refutes `Matches`. -/
theorem nonfinite_output_refutes {row : List Entry} {k : Nat}
    (hk : k < row.length) (hnan : finite16 (row.getD k defaultEntry).outBits = false) :
    ¬ Matches row := by
  intro h
  have hacc := h.accurate hk
  have hf : finite16 (row.getD k defaultEntry).outBits = true := hacc.1
  rw [hnan] at hf
  cases hf

/-- Shared per-coordinate `RowSpec` for `VerInf.Backend.Contract.EndToEndLaunch`. -/
def flashAttentionRowSpec (rows : List (List Entry)) (numRows width : Nat) :
    RowSpec numRows width :=
  fun i _ k _ => Accurate (rows.getD i []) k

/-- Direct instantiation of the unmodified `VerInf.Backend.Contract.EndToEndLaunch`
from row-wise `FlashAttentionRow.Matches` proofs. -/
theorem flash_attention_endToEnd_of_rows
    {rows : List (List Entry)} {numRows width : Nat}
    (workerOf : Nat → Nat → Nat)
    (hlen : rows.length = numRows)
    (hwidth : ∀ i (hi : i < rows.length), rows[i].length = width)
    (hmatch : ∀ r ∈ rows, Matches r) :
    EndToEndLaunch numRows width (canonicalWrites numRows width workerOf)
      (flashAttentionRowSpec rows numRows width) := by
  refine endToEnd_of_canonical workerOf ?_
  intro i hi k hk
  have hi_r : i < rows.length := by omega
  have hget : rows.getD i [] = rows[i] := by simp [List.getD, hi_r]
  have hk_r : k < rows[i].length := by rw [hwidth i hi_r]; exact hk
  unfold flashAttentionRowSpec
  rw [hget]
  exact (hmatch rows[i] (List.getElem_mem hi_r)).accurate hk_r

end VerInf.Spec.FlashAttentionRow
