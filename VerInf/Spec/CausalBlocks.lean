/-! Exact row coverage for bottom-right causal attention. Each query
tile supplies two ordered lists of key-tile indices. Empty key tiles
are omitted, full tiles bypass the element mask. -/

namespace VerInf.Spec.CausalBlocks

structure Blocks where
  partialIds : List Nat
  fullIds : List Nat
  deriving DecidableEq, Repr

def ids (nk tn : Nat) := List.range ((nk + tn - 1) / tn)

/-- The largest query sees the smallest key in this tile. -/
def hit (nq nk tm tn b c : Nat) : Bool :=
  decide (c * tn + nq < min ((b + 1) * tm) nq + nk)

/-- Even the smallest query sees the last in-bounds key in this tile. -/
def full (nq nk tm tn b c : Nat) : Bool :=
  decide (min ((c + 1) * tn) nk + nq ≤ b * tm + nk + 1)

/-- A full tile may still take the masked path. Only a fully visible
tile can bypass the mask, and both lists must cover all hits once. -/
def expected (nq nk tm tn b : Nat) (bypass : Nat → Bool) : Blocks :=
  let whole := fun c => full nq nk tm tn b c && bypass c
  ⟨(ids nk tn).filter (fun c => hit nq nk tm tn b c && !whole c),
   (ids nk tn).filter whole⟩

def check (nq nk tm tn b : Nat) (blocks : Blocks) (bypass : Nat → Bool) : Bool :=
  decide (0 < tm ∧ 0 < tn ∧ b * tm < nq ∧ blocks = expected nq nk tm tn b bypass)

def keys (nq nk i : Nat) : List Nat :=
  (List.range nk).filter (fun j => decide (j + nq ≤ i + nk))

def tile (nk tn c : Nat) : List Nat :=
  List.range' (c * tn) (min ((c + 1) * tn) nk - c * tn)

def tiles (nq nk tn i : Nat) (blocks : Blocks) : List (List Nat) :=
  blocks.partialIds.map (fun c => (tile nk tn c).filter (fun j => decide (j + nq ≤ i + nk))) ++
  blocks.fullIds.map (tile nk tn)

theorem mem_ids {nk tn c : Nat} (ht : 0 < tn) :
    c ∈ ids nk tn ↔ c * tn < nk := by
  rw [ids, List.mem_range, Nat.lt_div_iff_mul_lt ht]
  omega

theorem mem_tile {nk tn c j : Nat} :
    j ∈ tile nk tn c ↔ c * tn ≤ j ∧ j < min ((c + 1) * tn) nk := by
  rw [tile, List.mem_range']
  simp only [Nat.one_mul]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro h
    exact ⟨j - c * tn, by omega, by omega⟩

private theorem tile_prefix (nk tn n : Nat) :
    (List.range n).flatMap (tile nk tn) = List.range (min (n * tn) nk) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, tile, List.range'_eq_map_range]
    by_cases h : n * tn ≤ nk
    · rw [Nat.min_eq_left h, ← List.range_add, Nat.add_sub_of_le]
      rw [Nat.succ_mul]
      omega
    · rw [Nat.min_eq_right (by omega : nk ≤ n * tn), Nat.succ_mul]
      simp [Nat.min_eq_right (by omega : nk ≤ n * tn + tn), Nat.sub_eq_zero_of_le (by omega : nk ≤ n * tn)]

/-- Tail clipping preserves all keys exactly once, even at zero length. -/
theorem all_tiles {nk tn : Nat} (ht : 0 < tn) :
    (ids nk tn).flatMap (tile nk tn) = List.range nk := by
  rw [ids, tile_prefix, Nat.min_eq_right]
  have bound := (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self ((nk + tn - 1) / tn))
  rw [Nat.succ_mul] at bound
  omega

private theorem split_mask (xs : List Nat) (visible whole : Nat → Bool)
    (raw masked : Nat → List Nat)
    (keep : ∀ c, whole c = true → raw c = masked c)
    (drop : ∀ c, visible c = false → masked c = []) :
    ((xs.filter (fun c => visible c && !whole c)).flatMap masked ++
     (xs.filter whole).flatMap raw).Perm (xs.flatMap masked) := by
  induction xs with
  | nil => simp
  | cons c xs ih =>
    cases hw : whole c with
    | true =>
      simp only [List.filter_cons, hw, Bool.not_true, Bool.and_false, Bool.false_eq_true,
        if_false, if_true, List.flatMap_cons, keep c hw]
      exact (List.perm_append_comm_assoc _ _ _).trans (ih.append_left _)
    | false =>
      cases hv : visible c with
      | false => simpa [List.filter_cons, hw, hv, drop c hv] using ih
      | true => simpa [List.filter_cons, hw, hv] using ih.append_left (masked c)

/-- A successful block-list check gives exact coverage for every query in
that tile. The permutation permits processing partial tiles before full
tiles while ruling out omitted or duplicated keys. -/
theorem coverage {nq nk tm tn b i : Nat} {blocks : Blocks}
    {bypass : Nat → Bool} (ok : check nq nk tm tn b blocks bypass = true)
    (row : i < nq) (inBlock : i / tm = b) :
    (tiles nq nk tn i blocks).flatten.Perm (keys nq nk i) := by
  obtain ⟨hm, hn, _, rfl⟩ := of_decide_eq_true ok
  have lo := (Nat.le_div_iff_mul_le hm).mp (show b ≤ i / tm by omega)
  have hi := (Nat.div_lt_iff_lt_mul hm).mp (show i / tm < b + 1 by omega)
  unfold tiles expected keys
  simp only [List.flatten_append, ← List.flatMap_def]
  rw [← all_tiles (nk := nk) hn, List.filter_flatMap]
  apply split_mask
  · intro c whole
    have upper := of_decide_eq_true (Bool.and_eq_true_iff.mp whole).1
    symm
    apply List.filter_eq_self.mpr
    intro j hj
    have bound := mem_tile.mp hj
    simp only [decide_eq_true_eq]
    omega
  · intro c skipped
    have lower := of_decide_eq_false skipped
    apply List.filter_eq_nil_iff.mpr
    intro j hj
    have bound := mem_tile.mp hj
    simp only [decide_eq_true_eq]
    omega

end VerInf.Spec.CausalBlocks
