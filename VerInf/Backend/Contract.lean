/-! Backend- and operator-agnostic end-to-end execution contract.

Provides a single machine-checked interface connecting hardware-specific
concrete/symbolic execution models (e.g., Metal AIR64, AscendC DaVinci,
CUDA PTX) to shared mathematical operator specifications (`VerInf.Spec.*`).

Every theorem uses standard core axioms only (`0 sorry`, `0 native_decide`). -/

namespace VerInf.Backend.Contract

/-- One concrete output-element write emitted by a hardware execution trace.
Retains its monotonic sequence index (`seq`), owning execution unit (`worker`,
e.g. Metal thread ID or Ascend AIV core ID), logical `(row, col)` coordinate,
and linear global address (`addr`). -/
structure OutputWrite where
  seq : Nat
  worker : Nat
  row : Nat
  col : Nat
  addr : Nat
  deriving DecidableEq, Repr

/-- Exact single-write coverage over a contiguous `[0, rows * width)` output buffer:
1. Every linear output address `addr < rows * width` is written by exactly one event.
2. No write targets an address at or beyond `rows * width`. -/
def ExactlyOnce (rows width : Nat) (writes : List OutputWrite) : Prop :=
  (∀ addr, addr < rows * width → (writes.filter fun w => w.addr == addr).length = 1) ∧
  (∀ w ∈ writes, w.addr < rows * width)

private theorem unique_of_filter_length_one {α : Type} {p : α → Bool} {l : List α}
    (hlen : (l.filter p).length = 1) {a b : α}
    (ha : a ∈ l) (hpa : p a = true) (hb : b ∈ l) (hpb : p b = true) : b = a := by
  have hfa : a ∈ l.filter p := List.mem_filter.mpr ⟨ha, hpa⟩
  have hfb : b ∈ l.filter p := List.mem_filter.mpr ⟨hb, hpb⟩
  cases h : l.filter p with
  | nil => simp [h] at hlen
  | cons x rest =>
    rw [h] at hlen hfa hfb
    cases rest with
    | cons _ _ => simp at hlen
    | nil =>
      simp only [List.mem_singleton] at hfa hfb
      rw [hfb, hfa]

/-- Uniqueness of the writer at every covered output address. -/
theorem ExactlyOnce.unique_writer {rows width : Nat} {writes : List OutputWrite}
    (heo : ExactlyOnce rows width writes) {w1 w2 : OutputWrite}
    (h1 : w1 ∈ writes) (h2 : w2 ∈ writes) (haddr : w1.addr = w2.addr) :
    w2 = w1 := by
  have hbound := heo.2 w1 h1
  have hlen := heo.1 w1.addr hbound
  exact unique_of_filter_length_one hlen h1 (by simp) h2 (by simp [haddr])

/-- Duplicate writes to the same in-bounds address (`count > 1`) refute `ExactlyOnce`,
even when both writes deposit bit-identical values. -/
theorem ExactlyOnce.refute_duplicate_count {rows width : Nat} {writes : List OutputWrite}
    (addr : Nat) (hbound : addr < rows * width)
    (hdup : 1 < (writes.filter fun w => w.addr == addr).length) :
    ¬ ExactlyOnce rows width writes := by
  intro heo
  have h1 := heo.1 addr hbound
  omega

/-- Two writes with distinct sequence numbers to the same in-bounds address
refute `ExactlyOnce`. -/
theorem ExactlyOnce.refute_duplicate_seq {rows width : Nat} {writes : List OutputWrite}
    {w1 w2 : OutputWrite} (h1 : w1 ∈ writes) (h2 : w2 ∈ writes)
    (haddr : w1.addr = w2.addr) (hseq : w1.seq ≠ w2.seq) :
    ¬ ExactlyOnce rows width writes := by
  intro heo
  have heq := heo.unique_writer h1 h2 haddr
  exact hseq (by rw [heq])

/-- Missing write (e.g. tail truncation or wrong entry point) refutes `ExactlyOnce`. -/
theorem ExactlyOnce.refute_missing {rows width : Nat} {writes : List OutputWrite}
    (addr : Nat) (hbound : addr < rows * width)
    (hmiss : (writes.filter fun w => w.addr == addr).length = 0) :
    ¬ ExactlyOnce rows width writes := by
  intro heo
  have h1 := heo.1 addr hbound
  omega

/-- Any out-of-bounds write refutes `ExactlyOnce`. -/
theorem ExactlyOnce.refute_oob {rows width : Nat} {writes : List OutputWrite}
    {w : OutputWrite} (hw : w ∈ writes) (hoob : rows * width ≤ w.addr) :
    ¬ ExactlyOnce rows width writes := by
  intro heo
  have hlt := heo.2 w hw
  omega

private theorem filter_map_addr {α : Type} (addrOf : α → Nat) (toWrite : α → OutputWrite)
    (haddr_eq : ∀ e, (toWrite e).addr = addrOf e) (addr : Nat) (events : List α) :
    (events.map toWrite).filter (fun w => w.addr == addr) =
      (events.filter fun e => addrOf e == addr).map toWrite := by
  induction events with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons, List.filter_cons, haddr_eq e]
    cases h : (addrOf e == addr) <;> simp [h, ih]

/-- Helper: mapping an injection `f` that preserves `addr` transfers `ExactlyOnce`
from a backend-specific write list into `OutputWrite`. -/
theorem exactlyOnce_of_map {α : Type} (rows width : Nat) (events : List α)
    (addrOf : α → Nat) (toWrite : α → OutputWrite)
    (haddr_eq : ∀ e, (toWrite e).addr = addrOf e)
    (hcov : ∀ addr, addr < rows * width → (events.filter fun e => addrOf e == addr).length = 1)
    (hinb : ∀ e ∈ events, addrOf e < rows * width) :
    ExactlyOnce rows width (events.map toWrite) := by
  constructor
  · intro addr hlt
    rw [filter_map_addr addrOf toWrite haddr_eq addr events, List.length_map]
    exact hcov addr hlt
  · intro w hw
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
    rw [haddr_eq]
    exact hinb e he

/-- Per-output mathematical specification predicate indexed by `(row, col)`. -/
abbrev RowSpec (rows width : Nat) :=
  (row : Nat) → row < rows → (col : Nat) → col < width → Prop

/-- Unified backend- and operator-agnostic end-to-end launch guarantee bound to
a concrete output write trace `writes`:
1. `ExactlyOnce rows width writes`: every address in `[0, rows * width)` is written
   exactly once and no write escapes the buffer.
2. For every coordinate `(i, k)` with `i < rows` and `k < width`:
   - there is a unique write `w ∈ writes` targeting `i * width + k` with `(w.row, w.col) = (i, k)`;
   - the observed output at `(i, k)` satisfies the operator's mathematical specification `spec`. -/
structure EndToEndLaunch (rows width : Nat) (writes : List OutputWrite)
    (spec : RowSpec rows width) : Prop where
  exactlyOnce : ExactlyOnce rows width writes
  coordinate : ∀ i (hi : i < rows), ∀ k (hk : k < width),
    ∃ w ∈ writes,
      w.row = i ∧
      w.col = k ∧
      w.addr = i * width + k ∧
      (∀ w' ∈ writes, w'.addr = w.addr → w' = w) ∧
      spec i hi k hk

/-- Existential form hiding backend-specific trace representation behind the unified spec. -/
def HasEndToEndLaunch (rows width : Nat) (spec : RowSpec rows width) : Prop :=
  ∃ writes : List OutputWrite, EndToEndLaunch rows width writes spec

/-- Canonical row-major write list `[0..rows) × [0..width)` with worker assignment `workerOf`. -/
def canonicalWrites (rows width : Nat) (workerOf : Nat → Nat → Nat) : List OutputWrite :=
  (List.range rows).flatMap fun i =>
    (List.range width).map fun k =>
      ⟨i * width + k, workerOf i k, i, k, i * width + k⟩

private theorem filter_canonical_row (width : Nat) (workerOf : Nat → Nat → Nat)
    (i addr : Nat) :
    (((List.range width).map fun k =>
        (⟨i * width + k, workerOf i k, i, k, i * width + k⟩ : OutputWrite)).filter
      fun w => w.addr == addr).length =
      if i * width ≤ addr ∧ addr < i * width + width then 1 else 0 := by
  have haux : ∀ n : Nat,
      (((List.range n).map fun k =>
          (⟨i * width + k, workerOf i k, i, k, i * width + k⟩ : OutputWrite)).filter
        fun w => w.addr == addr).length =
        if i * width ≤ addr ∧ addr < i * width + n then 1 else 0 := by
    intro n
    induction n with
    | zero =>
      simp only [List.range_zero, List.map_nil, List.filter_nil, List.length_nil]
      split <;> omega
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.filter_append,
        List.length_append, ih]
      simp only [List.filter_cons, List.filter_nil]
      by_cases heq : i * width + m == addr
      · simp only [heq, ↓reduceIte, List.length_singleton]
        have haddr : i * width + m = addr := beq_iff_eq.mp heq
        split
        · omega
        · split
          · omega
          · omega
      · simp only [heq, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero]
        have hneq : i * width + m ≠ addr := fun h => heq (beq_iff_eq.mpr h)
        split <;> split <;> omega
  exact haux width

private theorem filter_canonical_rows (width : Nat) (workerOf : Nat → Nat → Nat)
    (rows addr : Nat) :
    ((canonicalWrites rows width workerOf).filter fun w => w.addr == addr).length =
      if addr < rows * width then 1 else 0 := by
  unfold canonicalWrites
  induction rows with
  | zero =>
    simp only [List.range_zero, List.flatMap_nil, List.filter_nil, List.length_nil, Nat.zero_mul]
    split <;> omega
  | succ r ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.filter_append, List.length_append, ih,
      filter_canonical_row width workerOf r addr]
    rw [Nat.succ_mul]
    by_cases h1 : addr < r * width
    · have h2 : ¬ (r * width ≤ addr ∧ addr < r * width + width) := by omega
      have h3 : addr < r * width + width := by omega
      simp [h1, h2, h3]
    · by_cases h2 : addr < r * width + width
      · have hge : r * width ≤ addr := by omega
        simp [h1, h2, hge]
      · have hno : ¬ (r * width ≤ addr ∧ addr < r * width + width) := by omega
        simp [h1, h2, hno]

private theorem linear_lt_mul {i rows k width : Nat} (hi : i < rows) (hk : k < width) :
    i * width + k < rows * width := by
  have h := Nat.mul_le_mul_right width (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at h
  omega

/-- Canonical row-major writes satisfy `ExactlyOnce`. -/
theorem canonicalWrites_exactlyOnce (rows width : Nat) (workerOf : Nat → Nat → Nat) :
    ExactlyOnce rows width (canonicalWrites rows width workerOf) := by
  constructor
  · intro addr hlt
    rw [filter_canonical_rows, if_pos hlt]
  · intro w hw
    unfold canonicalWrites at hw
    rw [List.mem_flatMap] at hw
    obtain ⟨i, hi, hw'⟩ := hw
    rw [List.mem_range] at hi
    rw [List.mem_map] at hw'
    obtain ⟨k, hk, rfl⟩ := hw'
    rw [List.mem_range] at hk
    exact linear_lt_mul hi hk

/-- Construct an `EndToEndLaunch` directly from any backend that establishes
per-coordinate worker ownership and `spec i hi k hk`. -/
theorem endToEnd_of_canonical {rows width : Nat} {spec : RowSpec rows width}
    (workerOf : Nat → Nat → Nat)
    (hspec : ∀ i (hi : i < rows), ∀ k (hk : k < width), spec i hi k hk) :
    EndToEndLaunch rows width (canonicalWrites rows width workerOf) spec := by
  have heo := canonicalWrites_exactlyOnce rows width workerOf
  refine ⟨heo, ?_⟩
  intro i hi k hk
  let w : OutputWrite := ⟨i * width + k, workerOf i k, i, k, i * width + k⟩
  have hw : w ∈ canonicalWrites rows width workerOf := by
    unfold canonicalWrites
    rw [List.mem_flatMap]
    refine ⟨i, List.mem_range.mpr hi, ?_⟩
    rw [List.mem_map]
    exact ⟨k, List.mem_range.mpr hk, rfl⟩
  refine ⟨w, hw, rfl, rfl, rfl, ?_, hspec i hi k hk⟩
  intro w' hw' haddr
  exact heo.unique_writer hw hw' haddr.symm

end VerInf.Backend.Contract
