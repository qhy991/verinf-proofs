import VerInf.Backend.Contract
import VerInf.Backend.Generic.HardwareProfile

/-! Parameterized Explicit-DMA / Multi-Pipe NPU Execution Machine & Proof Library
(`VerInf.Backend.Generic.NpuPipeMachine`).

Architectural Principle (ADR-0004 — `O(Backends + Operators)`):
Unlike SIMT GPUs (modeled by `RowStridedMachine` and `Tile2DMachine`), NPU
architectures such as Huawei Ascend DaVinci (910B/A2, 910C/A3, 950/A5) execute
explicit asynchronous DMA pipelines (`MTE2` GM→UB, `V` Vector ALU, `MTE3` UB→GM,
`M`/`FIX` Cube/FixPipe) with:
  1. Static per-core on-chip scratchpad (UB) capacity constraints (`maxUbBytes`),
  2. Strict DMA transfer alignment (`dmaAlignBytes`, e.g. 32B on DaVinci),
  3. Explicit intra-core pipe synchronization (`SetFlag`/`WaitFlag` for
     `MTE2→V`, `V→MTE3`, `MTE3→MTE2`, `V→S`, `S→V`),
  4. Explicit heterogeneous Cube↔Vector (`CrossCoreSetFlag`/`CrossCoreWaitFlag`)
     synchronization across `cubeVecRatio` sub-blocks,
  5. Core-partitioned row/tile output coverage (`ExactlyOnce` & `EndToEndLaunch`)
     connecting directly to the frozen `VerInf.Backend.Contract`.

Concrete NPU backends (Ascend A2/A3/A5 or future NPUs) supply only a
`HardwareProfile` / `NpuPipeConfig`, target ISA lowering into `NpuStmt`, and
operator-specific spec bridges — inheriting all safety, fail-closed, and
`EndToEndLaunch` coverage proofs with ZERO duplicated coverage lemmas.

All definitions and theorems use Lean 4.19 standard core axioms only
(`0 sorry`, `0 admit`, `0 native_decide`). -/

namespace VerInf.Backend.Generic.NpuPipeMachine

open VerInf.Backend.Contract

/-- Hardware configuration for the parameterized NPU pipeline machine, derived
directly from `HardwareProfile`. -/
structure NpuPipeConfig where
  /-- Maximum on-chip UB/scratchpad allocation budget per core in bytes (`none` = unbounded). -/
  maxUbBytes : Option Nat := none
  /-- Required DMA byte alignment (e.g. `32` on Ascend DaVinci; `1` = unaligned allowed). -/
  dmaAlignBytes : Nat := 32
  /-- Cube:Vector ratio (`2` on Ascend 910B/910C/950 MIX kernels). -/
  cubeVecRatio : Nat := 2
  /-- Whether `vecCompute` requires an explicit `MTE2→V` wait when a DMA load is pending. -/
  requireMte2VecSync : Bool := true
  /-- Whether `dmaStoreRow` requires an explicit `V→MTE3` wait when vector work is pending. -/
  requireVecMte3Sync : Bool := true
  deriving DecidableEq, Repr

/-- Derive an `NpuPipeConfig` from a canonical `HardwareProfile`. -/
def NpuPipeConfig.ofProfile (hw : HardwareProfile) : NpuPipeConfig := {
  maxUbBytes := hw.maxSmemBytes
  dmaAlignBytes := hw.dmaAlignBytes
  cubeVecRatio := hw.cubeVecRatio
  requireMte2VecSync := hw.requireMemZeroAtBarrier
  requireVecMte3Sync := hw.requireMemZeroAtLoop
}

/-- Asynchronous hardware execution pipes on explicit-DMA NPUs. -/
inductive NpuPipe where
  | pipeS
  | pipeMte2
  | pipeV
  | pipeMte3
  | pipeM
  | pipeFix
  deriving DecidableEq, Repr

/-- NPU multi-core row-partitioned dispatch geometry.
Each logical core `coreIdx < numCores` owns a contiguous slice of rows
`[coreIdx * rowsPerCore, min((coreIdx + 1) * rowsPerCore, totalRows))`
via a standard ceiling-division block partition. -/
structure NpuDispatch where
  totalRows : Nat
  width : Nat
  numCores : Nat
  deriving DecidableEq, Repr

def NpuDispatch.rowsPerCore (d : NpuDispatch) : Nat :=
  (d.totalRows + d.numCores - 1) / d.numCores

def NpuDispatch.coreStartRow (d : NpuDispatch) (coreIdx : Nat) : Nat :=
  coreIdx * d.rowsPerCore

def NpuDispatch.coreRowCount (d : NpuDispatch) (coreIdx : Nat) : Nat :=
  let start := d.coreStartRow coreIdx
  if start < d.totalRows then
    Nat.min d.rowsPerCore (d.totalRows - start)
  else
    0

/-- One concrete global-memory output write emitted by an NPU core. -/
structure NpuWriteEvent where
  seq : Nat
  coreIdx : Nat
  row : Nat
  col : Nat
  addr : Nat
  deriving DecidableEq, Repr

def NpuWriteEvent.toOutputWrite (e : NpuWriteEvent) : OutputWrite :=
  ⟨e.seq, e.coreIdx, e.row, e.col, e.addr⟩

/-- Target-independent NPU pipeline statement. Unmodeled opcodes MUST lower to `.unknown`
so the evaluator fails closed (`none`). -/
inductive NpuStmt where
  | ubAlloc (bytes : Nat)
  | dmaLoad (bytes : Nat)
  | setFlag (src dst : NpuPipe) (eventId : Nat)
  | waitFlag (src dst : NpuPipe) (eventId : Nat)
  | pipeBarrier (pipe : NpuPipe)
  | vecCompute (ok : Bool)
  | cubeCompute (ok : Bool)
  | crossCoreSet (flagId : Nat)
  | crossCoreWait (flagId : Nat)
  | dmaStoreRow (rowBytes : Nat)
  | syncAll
  | unknown (tag : Nat)
  deriving DecidableEq, Repr

/-! ### Part 1: Concrete Single-Core Pipeline State & Fail-Closed Evaluator -/

def ubExceedsCap (cfg : NpuPipeConfig) (bytes : Nat) : Bool :=
  match cfg.maxUbBytes with
  | none => false
  | some cap => decide (bytes > cap)

def dmaIsAligned (cfg : NpuPipeConfig) (bytes : Nat) : Bool :=
  cfg.dmaAlignBytes == 0 || bytes % cfg.dmaAlignBytes == 0

/-- Concrete pipeline state for one NPU core processing one assigned row. -/
structure NpuCoreState where
  coreIdx : Nat
  row : Nat
  width : Nat
  ubUsed : Nat := 0
  mte2Pending : Bool := false
  vecPending : Bool := false
  cubePending : Bool := false
  /-- Active `(src, dst, eventId)` signals set but not yet waited. -/
  activeFlags : List (NpuPipe × NpuPipe × Nat) := []
  /-- Active cross-core flags signaled by AIC (Cube) awaiting AIV (Vector) wait. -/
  activeCrossFlags : List Nat := []
  /-- Number of `dmaStoreRow` statements executed so far. -/
  storeCount : Nat := 0
  /-- Output write events emitted by this core on this row. -/
  writes : List NpuWriteEvent := []
  nextSeq : Nat := 0
  deriving DecidableEq, Repr

/-- Emit contiguous row writes `[0, width)` for `(coreIdx, row)`. -/
def emitRowWrites (coreIdx row width baseSeq : Nat) : List NpuWriteEvent :=
  (List.range width).map fun col =>
    { seq := baseSeq + col, coreIdx := coreIdx, row := row, col := col, addr := row * width + col }

/-- Step a single `NpuStmt` on `NpuCoreState`, failing closed (`none`) on:
  - `.unknown` opcodes,
  - UB allocation overflow (`ubUsed + bytes > maxUbBytes`),
  - Unaligned DMA load/store (`bytes % dmaAlignBytes ≠ 0`),
  - Unsynchronized `MTE2→V` data hazard,
  - Unsynchronized `V→MTE3` data hazard,
  - Unsynchronized `Cube→Vector` cross-core hazard,
  - Waiting on an unsignaled pipe flag or cross-core flag,
  - Failing compute predicate (`ok = false`). -/
def stepNpuStmt (cfg : NpuPipeConfig) (st : NpuCoreState) : NpuStmt → Option NpuCoreState
  | .ubAlloc bytes =>
    let nextUb := st.ubUsed + bytes
    if ubExceedsCap cfg nextUb then none
    else some { st with ubUsed := nextUb }
  | .dmaLoad bytes =>
    if !dmaIsAligned cfg bytes then none
    else some { st with mte2Pending := true }
  | .setFlag src dst eid =>
    some { st with activeFlags := (src, dst, eid) :: st.activeFlags }
  | .waitFlag src dst eid =>
    if (src, dst, eid) ∈ st.activeFlags then
      let rest := st.activeFlags.erase (src, dst, eid)
      let mte2' := if src == .pipeMte2 && dst == .pipeV then false else st.mte2Pending
      let vec'  := if src == .pipeV && dst == .pipeMte3 then false else st.vecPending
      some { st with activeFlags := rest, mte2Pending := mte2', vecPending := vec' }
    else
      none
  | .pipeBarrier _ =>
    -- PipeBarrier(PIPE_V) orders only intra-V ops; it does NOT drain MTE2→V or V→MTE3!
    some st
  | .vecCompute ok =>
    if !ok then none
    else if cfg.requireMte2VecSync && st.mte2Pending then none
    else if st.cubePending then none
    else some { st with vecPending := true }
  | .cubeCompute ok =>
    if !ok then none
    else some { st with cubePending := true }
  | .crossCoreSet fid =>
    some { st with activeCrossFlags := fid :: st.activeCrossFlags }
  | .crossCoreWait fid =>
    if fid ∈ st.activeCrossFlags then
      some { st with activeCrossFlags := st.activeCrossFlags.erase fid, cubePending := false }
    else
      none
  | .dmaStoreRow rowBytes =>
    if !dmaIsAligned cfg rowBytes then none
    else if cfg.requireVecMte3Sync && st.vecPending then none
    else
      let evs := emitRowWrites st.coreIdx st.row st.width st.nextSeq
      some { st with
        storeCount := st.storeCount + 1
        writes := st.writes ++ evs
        nextSeq := st.nextSeq + st.width }
  | .syncAll =>
    if st.mte2Pending || st.vecPending || st.cubePending then none
    else some st
  | .unknown _ => none

/-- Execute a list of `NpuStmt`s sequentially, propagating fail-closed `none`. -/
def execNpuStmts (cfg : NpuPipeConfig) : List NpuStmt → NpuCoreState → Option NpuCoreState
  | [], st => some st
  | s :: rest, st =>
    match stepNpuStmt cfg st s with
    | none => none
    | some st' => execNpuStmts cfg rest st'

/-- Execute a verified single-row NPU program on `(coreIdx, row)`. -/
def execNpuRow (cfg : NpuPipeConfig) (prog : List NpuStmt)
    (coreIdx row width baseSeq : Nat) : Option (List NpuWriteEvent) :=
  let st0 : NpuCoreState := { coreIdx := coreIdx, row := row, width := width, nextSeq := baseSeq }
  match execNpuStmts cfg prog st0 with
  | none => none
  | some stEnd =>
    if stEnd.activeFlags.isEmpty && stEnd.activeCrossFlags.isEmpty then
      some stEnd.writes
    else
      none

/-! ### Part 2: Fundamental Fail-Closed Safety Theorems (Universal) -/

/-- Principle 5: Any `.unknown` opcode fails closed (`none`). -/
theorem unknown_fails_closed (cfg : NpuPipeConfig) (st : NpuCoreState) (tag : Nat) :
    stepNpuStmt cfg st (.unknown tag) = none := rfl

/-- UB capacity overflow fails closed (`none`) whenever `ubUsed + bytes > cap`. -/
theorem ub_overflow_fails_closed (cfg : NpuPipeConfig) (cap bytes : Nat)
    (hCap : cfg.maxUbBytes = some cap) (st : NpuCoreState)
    (hOver : st.ubUsed + bytes > cap) :
    stepNpuStmt cfg st (.ubAlloc bytes) = none := by
  simp [stepNpuStmt, ubExceedsCap, hCap, hOver]

/-- Misaligned DMA transfer fails closed (`none`) whenever `dmaAlignBytes > 0` and
`bytes % dmaAlignBytes ≠ 0`. -/
theorem unaligned_dmaLoad_fails_closed (cfg : NpuPipeConfig) (st : NpuCoreState) (bytes : Nat)
    (hAlignPos : cfg.dmaAlignBytes ≠ 0) (hMis : bytes % cfg.dmaAlignBytes ≠ 0) :
    stepNpuStmt cfg st (.dmaLoad bytes) = none := by
  have hFalse : dmaIsAligned cfg bytes = false := by
    simp [dmaIsAligned, hAlignPos, hMis]
  simp [stepNpuStmt, hFalse]

/-- `PipeBarrier(PIPE_V)` does NOT clear `mte2Pending`, so a subsequent `vecCompute`
without `WaitFlag(MTE2, V)` fails closed (`none`) — matching `VerInf.AscendProtocol`. -/
theorem pipeBarrier_does_not_clear_mte2_hazard (cfg : NpuPipeConfig) (st : NpuCoreState)
    (hReq : cfg.requireMte2VecSync = true) (hPend : st.mte2Pending = true) :
    execNpuStmts cfg [.pipeBarrier .pipeV, .vecCompute true] st = none := by
  simp [execNpuStmts, stepNpuStmt, hReq, hPend]

/-- Unsynchronized `cubeCompute` followed by `vecCompute` without `crossCoreWait`
fails closed (`none`). -/
theorem unsynced_cube_vec_fails_closed (cfg : NpuPipeConfig) (st : NpuCoreState) :
    execNpuStmts cfg [.cubeCompute true, .vecCompute true] st = none := by
  simp [execNpuStmts, stepNpuStmt]

/-! ### Part 3: Symbolic Check & Concrete-to-Symbolic Equivalence -/

/-- Symbolic checker verifying a single-row NPU program is UB-safe, DMA-aligned,
pipe-synchronized, cross-core-synchronized, flag-balanced, and emits exactly ONE
`dmaStoreRow` covering the row. -/
def symCheckNpuRowProg (cfg : NpuPipeConfig) (prog : List NpuStmt) : Bool :=
  let st0 : NpuCoreState := { coreIdx := 0, row := 0, width := 0, nextSeq := 0 }
  match execNpuStmts cfg prog st0 with
  | none => false
  | some stEnd =>
    stEnd.activeFlags.isEmpty &&
    stEnd.activeCrossFlags.isEmpty &&
    (stEnd.storeCount == 1)

/-- Abstract control-state projection (independent of `(coreIdx, row, width, writes, nextSeq)`). -/
private structure CoreControlEq (a b : NpuCoreState) : Prop where
  ub : a.ubUsed = b.ubUsed
  mte2 : a.mte2Pending = b.mte2Pending
  vec : a.vecPending = b.vecPending
  cube : a.cubePending = b.cubePending
  flags : a.activeFlags = b.activeFlags
  cflags : a.activeCrossFlags = b.activeCrossFlags
  stores : a.storeCount = b.storeCount

private def WriteInv (a : NpuCoreState) (c r w s0 : Nat) : Prop :=
  a.coreIdx = c ∧ a.row = r ∧ a.width = w ∧
  (a.storeCount = 0 → a.writes = [] ∧ a.nextSeq = s0) ∧
  (a.storeCount = 1 → a.writes = emitRowWrites c r w s0)

private theorem stepNpuStmt_transfer (cfg : NpuPipeConfig) (s : NpuStmt)
    {a b : NpuCoreState} {c r w s0 : Nat}
    (heq : CoreControlEq a b) (hinv : WriteInv a c r w s0) :
    match stepNpuStmt cfg a s, stepNpuStmt cfg b s with
    | none, none => True
    | some a', some b' => CoreControlEq a' b' ∧ WriteInv a' c r w s0
    | _, _ => False := by
  obtain ⟨hc, hr, hw, h0, h1⟩ := hinv
  cases s with
  | ubAlloc bytes =>
    simp only [stepNpuStmt, heq.ub]
    by_cases hcap : ubExceedsCap cfg (b.ubUsed + bytes) = true
    · simp [hcap]
    · simp only [hcap, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨rfl, heq.mte2, heq.vec, heq.cube, heq.flags, heq.cflags, heq.stores⟩,
             ⟨hc, hr, hw, h0, h1⟩⟩
  | dmaLoad bytes =>
    simp only [stepNpuStmt]
    by_cases hal : dmaIsAligned cfg bytes = true
    · simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨heq.ub, rfl, heq.vec, heq.cube, heq.flags, heq.cflags, heq.stores⟩,
             ⟨hc, hr, hw, h0, h1⟩⟩
    · simp [hal]
  | setFlag src dst eid =>
    exact ⟨⟨heq.ub, heq.mte2, heq.vec, heq.cube, by simp [heq.flags], heq.cflags, heq.stores⟩,
           ⟨hc, hr, hw, h0, h1⟩⟩
  | waitFlag src dst eid =>
    simp only [stepNpuStmt, heq.flags]
    by_cases hmem : (src, dst, eid) ∈ b.activeFlags
    · simp only [hmem, ↓reduceIte]
      exact ⟨⟨heq.ub, by simp [heq.mte2], by simp [heq.vec], heq.cube, rfl, heq.cflags, heq.stores⟩,
             ⟨hc, hr, hw, h0, h1⟩⟩
    · simp [hmem]
  | pipeBarrier _ =>
    exact ⟨heq, ⟨hc, hr, hw, h0, h1⟩⟩
  | vecCompute ok =>
    simp only [stepNpuStmt, heq.mte2, heq.cube]
    cases ok
    · simp
    · by_cases hm : (cfg.requireMte2VecSync && b.mte2Pending) = true
      · simp [hm]
      · by_cases hcb : b.cubePending = true
        · simp [hm, hcb]
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hm, hcb]
          exact ⟨⟨heq.ub, rfl, rfl, rfl, heq.flags, heq.cflags, heq.stores⟩,
                 ⟨hc, hr, hw, h0, h1⟩⟩
  | cubeCompute ok =>
    simp only [stepNpuStmt]
    cases ok
    · simp
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨heq.ub, heq.mte2, heq.vec, rfl, heq.flags, heq.cflags, heq.stores⟩,
             ⟨hc, hr, hw, h0, h1⟩⟩
  | crossCoreSet fid =>
    exact ⟨⟨heq.ub, heq.mte2, heq.vec, heq.cube, heq.flags, by simp [heq.cflags], heq.stores⟩,
           ⟨hc, hr, hw, h0, h1⟩⟩
  | crossCoreWait fid =>
    simp only [stepNpuStmt, heq.cflags]
    by_cases hmem : fid ∈ b.activeCrossFlags
    · simp only [hmem, ↓reduceIte]
      exact ⟨⟨heq.ub, heq.mte2, heq.vec, rfl, heq.flags, rfl, heq.stores⟩,
             ⟨hc, hr, hw, h0, h1⟩⟩
    · simp [hmem]
  | dmaStoreRow rowBytes =>
    simp only [stepNpuStmt, heq.vec]
    by_cases hal : dmaIsAligned cfg rowBytes = true
    · by_cases hv : (cfg.requireVecMte3Sync && b.vecPending) = true
      · simp [hal, hv]
      · simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hv]
        refine ⟨⟨heq.ub, heq.mte2, rfl, heq.cube, heq.flags, heq.cflags, by simp [heq.stores]⟩,
                ⟨hc, hr, hw, ?_, ?_⟩⟩
        · intro hsc; simp at hsc
        · intro hsc
          simp only at hsc
          have ha0 : a.storeCount = 0 := by omega
          obtain ⟨haw, has⟩ := h0 ha0
          simp [haw, has, hc, hr, hw]
    · simp [hal]
  | syncAll =>
    simp only [stepNpuStmt, heq.mte2, heq.vec, heq.cube]
    by_cases hp : (b.mte2Pending || b.vecPending || b.cubePending) = true
    · simp [hp]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      exact ⟨heq, ⟨hc, hr, hw, h0, h1⟩⟩
  | unknown tag =>
    simp [stepNpuStmt]

private theorem execNpuStmts_transfer (cfg : NpuPipeConfig) (prog : List NpuStmt)
    {a b : NpuCoreState} {c r w s0 : Nat}
    (heq : CoreControlEq a b) (hinv : WriteInv a c r w s0) :
    match execNpuStmts cfg prog a, execNpuStmts cfg prog b with
    | none, none => True
    | some a', some b' => CoreControlEq a' b' ∧ WriteInv a' c r w s0
    | _, _ => False := by
  induction prog generalizing a b with
  | nil => exact ⟨heq, hinv⟩
  | cons s rest ih =>
    simp only [execNpuStmts]
    have hstep := stepNpuStmt_transfer cfg s heq hinv
    cases hsa : stepNpuStmt cfg a s <;> cases hsb : stepNpuStmt cfg b s <;>
      simp [hsa, hsb] at hstep ⊢
    exact ih hstep.1 hstep.2

/-- **Concrete-to-Symbolic Equivalence Theorem**:
Whenever `symCheckNpuRowProg cfg prog = true`, executing `prog` concretely on ANY
`(coreIdx, row, width, baseSeq)` succeeds and emits the exact canonical contiguous row
writes `emitRowWrites coreIdx row width baseSeq`. -/
theorem execNpuRow_of_symCheck (cfg : NpuPipeConfig) (prog : List NpuStmt)
    (hsym : symCheckNpuRowProg cfg prog = true) (coreIdx row width baseSeq : Nat) :
    execNpuRow cfg prog coreIdx row width baseSeq = some (emitRowWrites coreIdx row width baseSeq) := by
  unfold symCheckNpuRowProg at hsym
  unfold execNpuRow
  let stA : NpuCoreState := { coreIdx := coreIdx, row := row, width := width, nextSeq := baseSeq }
  let stB : NpuCoreState := { coreIdx := 0, row := 0, width := 0, nextSeq := 0 }
  have hCtrl : CoreControlEq stA stB := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hInv : WriteInv stA coreIdx row width baseSeq :=
    ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun h => by simp [stA] at h⟩
  have hTr := execNpuStmts_transfer cfg prog hCtrl hInv
  cases hB : execNpuStmts cfg prog stB with
  | none => simp [stB, hB] at hsym
  | some bEnd =>
    simp only [stB, hB, Bool.and_eq_true, beq_iff_eq] at hsym
    cases hA : execNpuStmts cfg prog stA with
    | none => simp [stA, stB, hA, hB] at hTr
    | some aEnd =>
      simp only [stA, stB, hA, hB] at hTr
      obtain ⟨heqEnd, ⟨_, _, _, _, hOne⟩⟩ := hTr
      have hFl : aEnd.activeFlags.isEmpty = true := by rw [heqEnd.flags]; exact hsym.1.1
      have hCFl : aEnd.activeCrossFlags.isEmpty = true := by rw [heqEnd.cflags]; exact hsym.1.2
      have hSc : aEnd.storeCount = 1 := by rw [heqEnd.stores]; exact hsym.2
      change (match execNpuStmts cfg prog stA with
        | none => none
        | some stEnd =>
          if stEnd.activeFlags.isEmpty && stEnd.activeCrossFlags.isEmpty then
            some stEnd.writes
          else none) = some (emitRowWrites coreIdx row width baseSeq)
      rw [hA]
      simp [hFl, hCFl, hOne hSc]

/-! ### Part 4: Multi-Core Ceiling-Partitioned Launch & `EndToEndLaunch` Bridge -/

/-- Unroll the `cnt` rows owned by `coreIdx` starting at `start`. -/
def execNpuCoreRows (cfg : NpuPipeConfig) (prog : List NpuStmt)
    (d : NpuDispatch) (coreIdx start : Nat) : Nat → Option (List NpuWriteEvent)
  | 0 => some []
  | k + 1 =>
    match execNpuCoreRows cfg prog d coreIdx start k with
    | none => none
    | some acc =>
      let row := start + k
      match execNpuRow cfg prog coreIdx row d.width (row * d.width) with
      | none => none
      | some rowEvs => some (acc ++ rowEvs)

def execNpuCoreSlice (cfg : NpuPipeConfig) (prog : List NpuStmt)
    (d : NpuDispatch) (coreIdx : Nat) : Option (List NpuWriteEvent) :=
  execNpuCoreRows cfg prog d coreIdx (d.coreStartRow coreIdx) (d.coreRowCount coreIdx)

/-- Unroll cores `0 .. c-1` sequentially. -/
def execNpuCores (cfg : NpuPipeConfig) (prog : List NpuStmt)
    (d : NpuDispatch) : Nat → Option (List NpuWriteEvent)
  | 0 => some []
  | c + 1 =>
    match execNpuCores cfg prog d c with
    | none => none
    | some acc =>
      match execNpuCoreSlice cfg prog d c with
      | none => none
      | some coreEvs => some (acc ++ coreEvs)

/-- Execute all `d.numCores` NPU cores and collect the unified global write trace. -/
def execNpuLaunch (cfg : NpuPipeConfig) (prog : List NpuStmt)
    (d : NpuDispatch) : Option (List NpuWriteEvent) :=
  execNpuCores cfg prog d d.numCores

/-- Canonical flat write list for rows `[start, start + cnt)`. -/
def canonicalRowsWrites (coreIdx start width : Nat) : Nat → List NpuWriteEvent
  | 0 => []
  | k + 1 =>
    let row := start + k
    canonicalRowsWrites coreIdx start width k ++ emitRowWrites coreIdx row width (row * width)

/-- Canonical flat write list for all cores `0 .. c-1`. -/
def canonicalLaunchWrites (d : NpuDispatch) : Nat → List NpuWriteEvent
  | 0 => []
  | c + 1 =>
    canonicalLaunchWrites d c ++
      canonicalRowsWrites c (d.coreStartRow c) d.width (d.coreRowCount c)

private theorem execNpuCoreRows_eq_canonical (cfg : NpuPipeConfig) (prog : List NpuStmt)
    (hsym : symCheckNpuRowProg cfg prog = true) (d : NpuDispatch) (coreIdx start cnt : Nat) :
    execNpuCoreRows cfg prog d coreIdx start cnt = some (canonicalRowsWrites coreIdx start d.width cnt) := by
  induction cnt with
  | zero => rfl
  | succ k ih =>
    simp only [execNpuCoreRows, canonicalRowsWrites, ih, execNpuRow_of_symCheck cfg prog hsym]

theorem execNpuLaunch_eq_canonical (cfg : NpuPipeConfig) (prog : List NpuStmt)
    (hsym : symCheckNpuRowProg cfg prog = true) (d : NpuDispatch) :
    execNpuLaunch cfg prog d = some (canonicalLaunchWrites d d.numCores) := by
  unfold execNpuLaunch
  suffices ∀ c, execNpuCores cfg prog d c = some (canonicalLaunchWrites d c) from this d.numCores
  intro c
  induction c with
  | zero => rfl
  | succ c' ih =>
    simp only [execNpuCores, execNpuCoreSlice, canonicalLaunchWrites, ih,
               execNpuCoreRows_eq_canonical cfg prog hsym]

/-! ### Part 5: Ceiling-Partition `ExactlyOnce` & `EndToEndLaunch` Proofs -/

private theorem emitRowWrites_filter_eq (coreIdx row width baseSeq addr : Nat) :
    ((emitRowWrites coreIdx row width baseSeq).filter fun e => e.addr == addr).length =
      if row * width ≤ addr ∧ addr < row * width + width then 1 else 0 := by
  unfold emitRowWrites
  suffices ∀ n, (((List.range n).map fun col =>
      ({ seq := baseSeq + col, coreIdx := coreIdx, row := row, col := col, addr := row * width + col } : NpuWriteEvent)).filter
      fun e => e.addr == addr).length =
      if row * width ≤ addr ∧ addr < row * width + n then 1 else 0 from this width
  intro n
  induction n with
  | zero =>
    have h0 : ¬ (row * width ≤ addr ∧ addr < row * width) := by omega
    simp [h0]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.filter_append, List.length_append, ih]
    simp only [List.map_singleton, List.filter_cons, List.filter_nil]
    by_cases hEq : row * width + k = addr
    · subst hEq
      have h1 : ¬ (row * width ≤ row * width + k ∧ row * width + k < row * width + k) := by omega
      have h2 : row * width ≤ row * width + k ∧ row * width + k < row * width + (k + 1) := by omega
      simp [h1, h2]
    · have hBeq : (row * width + k == addr) = false := beq_false_of_ne hEq
      simp only [hBeq, List.length_nil, Nat.add_zero]
      by_cases hIn : row * width ≤ addr ∧ addr < row * width + k
      · have hIn' : row * width ≤ addr ∧ addr < row * width + (k + 1) := by omega
        simp [hIn, hIn']
      · have hOut' : ¬ (row * width ≤ addr ∧ addr < row * width + (k + 1)) := by omega
        simp [hIn, hOut']

private theorem emitRowWrites_mem_bounds {coreIdx row width baseSeq : Nat} {e : NpuWriteEvent}
    (he : e ∈ emitRowWrites coreIdx row width baseSeq) :
    e.row = row ∧ e.col < width ∧ e.addr = row * width + e.col := by
  unfold emitRowWrites at he
  obtain ⟨col, hcol, rfl⟩ := List.mem_map.mp he
  exact ⟨rfl, List.mem_range.mp hcol, rfl⟩

private theorem canonicalRowsWrites_filter_eq (coreIdx start width cnt addr : Nat) :
    ((canonicalRowsWrites coreIdx start width cnt).filter fun e => e.addr == addr).length =
      if start * width ≤ addr ∧ addr < (start + cnt) * width then 1 else 0 := by
  induction cnt with
  | zero =>
    have h0 : ¬ (start * width ≤ addr ∧ addr < start * width) := by omega
    simp [canonicalRowsWrites, h0]
  | succ k ih =>
    simp only [canonicalRowsWrites, List.filter_append, List.length_append, ih, emitRowWrites_filter_eq]
    have hMul : (start + (k + 1)) * width = (start + k) * width + width := by
      rw [← Nat.add_assoc, Nat.add_mul, Nat.one_mul]
    rw [hMul]
    by_cases h1 : start * width ≤ addr ∧ addr < (start + k) * width
    · have h2 : ¬ ((start + k) * width ≤ addr ∧ addr < (start + k) * width + width) := by omega
      have h3 : start * width ≤ addr ∧ addr < (start + k) * width + width := by omega
      simp [h1, h2, h3]
    · by_cases h2 : (start + k) * width ≤ addr ∧ addr < (start + k) * width + width
      · have hle : start * width ≤ (start + k) * width := Nat.mul_le_mul_right width (Nat.le_add_right start k)
        have h3 : start * width ≤ addr ∧ addr < (start + k) * width + width := by omega
        simp [h1, h2, h3]
      · have h3 : ¬ (start * width ≤ addr ∧ addr < (start + k) * width + width) := by omega
        simp [h1, h2, h3]

private theorem canonicalRowsWrites_mem_bounds {coreIdx start width cnt : Nat} {e : NpuWriteEvent}
    (he : e ∈ canonicalRowsWrites coreIdx start width cnt) :
    start ≤ e.row ∧ e.row < start + cnt ∧ e.col < width ∧ e.addr = e.row * width + e.col := by
  induction cnt with
  | zero => simp [canonicalRowsWrites] at he
  | succ k ih =>
    simp only [canonicalRowsWrites, List.mem_append] at he
    rcases he with hPrev | hCur
    · obtain ⟨hs, hl, hc, ha⟩ := ih hPrev
      exact ⟨hs, by omega, hc, ha⟩
    · obtain ⟨hr, hc, ha⟩ := emitRowWrites_mem_bounds hCur
      exact ⟨by omega, by omega, hc, by rw [hr]; exact ha⟩

private theorem coreEnd_eq_min (d : NpuDispatch) (c : Nat) :
    Nat.min (d.coreStartRow c) d.totalRows + d.coreRowCount c =
      Nat.min (d.coreStartRow (c + 1)) d.totalRows := by
  unfold NpuDispatch.coreRowCount NpuDispatch.coreStartRow
  dsimp only
  have hStep : (c + 1) * d.rowsPerCore = c * d.rowsPerCore + d.rowsPerCore := by
    rw [Nat.add_mul, Nat.one_mul]
  rw [hStep]
  simp only [Nat.min_def]
  split <;> split <;> split <;> try split
  all_goals omega

private theorem canonicalLaunchWrites_filter_eq (d : NpuDispatch) (c addr : Nat) :
    ((canonicalLaunchWrites d c).filter fun e => e.addr == addr).length =
      if addr < Nat.min (d.coreStartRow c) d.totalRows * d.width then 1 else 0 := by
  induction c with
  | zero =>
    simp [canonicalLaunchWrites, NpuDispatch.coreStartRow]
  | succ k ih =>
    simp only [canonicalLaunchWrites, List.filter_append, List.length_append, ih,
               canonicalRowsWrites_filter_eq]
    by_cases hStart : d.coreStartRow k < d.totalRows
    · have hMin1 : Nat.min (d.coreStartRow k) d.totalRows = d.coreStartRow k := Nat.min_eq_left (Nat.le_of_lt hStart)
      have hEnd : d.coreStartRow k + d.coreRowCount k = Nat.min (d.coreStartRow (k + 1)) d.totalRows := by
        have h := coreEnd_eq_min d k
        rwa [hMin1] at h
      rw [hMin1, hEnd]
      by_cases h1 : addr < d.coreStartRow k * d.width
      · have h2 : ¬ (d.coreStartRow k * d.width ≤ addr ∧ addr < Nat.min (d.coreStartRow (k + 1)) d.totalRows * d.width) := by omega
        have hLe : d.coreStartRow k ≤ Nat.min (d.coreStartRow (k + 1)) d.totalRows := by
          rw [← hEnd]; exact Nat.le_add_right _ _
        have h3 : addr < Nat.min (d.coreStartRow (k + 1)) d.totalRows * d.width :=
          Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right d.width hLe)
        simp [h1, h2, h3]
      · by_cases h2 : d.coreStartRow k * d.width ≤ addr ∧ addr < Nat.min (d.coreStartRow (k + 1)) d.totalRows * d.width
        · simp [h1, h2]
        · have h3 : ¬ (addr < Nat.min (d.coreStartRow (k + 1)) d.totalRows * d.width) := by omega
          simp [h1, h2, h3]
    · have hCnt0 : d.coreRowCount k = 0 := by simp [NpuDispatch.coreRowCount, hStart]
      have hMin1 : Nat.min (d.coreStartRow k) d.totalRows = d.totalRows := Nat.min_eq_right (Nat.le_of_not_lt hStart)
      have hGe2 : d.totalRows ≤ d.coreStartRow (k + 1) := by
        unfold NpuDispatch.coreStartRow at hStart ⊢
        have hStep : (k + 1) * d.rowsPerCore = k * d.rowsPerCore + d.rowsPerCore := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
      have hMin2 : Nat.min (d.coreStartRow (k + 1)) d.totalRows = d.totalRows := Nat.min_eq_right hGe2
      simp [hCnt0, hMin1, hMin2]

private theorem canonicalLaunchWrites_mem_bounds {d : NpuDispatch} {c : Nat} {e : NpuWriteEvent}
    (he : e ∈ canonicalLaunchWrites d c) :
    e.row < d.totalRows ∧ e.col < d.width ∧ e.addr = e.row * d.width + e.col := by
  induction c with
  | zero => simp [canonicalLaunchWrites] at he
  | succ k ih =>
    simp only [canonicalLaunchWrites, List.mem_append] at he
    rcases he with hPrev | hCur
    · exact ih hPrev
    · obtain ⟨_, hRowLt, hColLt, hAddr⟩ := canonicalRowsWrites_mem_bounds hCur
      have hRowTot : e.row < d.totalRows := by
        unfold NpuDispatch.coreRowCount at hRowLt
        dsimp only at hRowLt
        split at hRowLt
        · have hle : Nat.min d.rowsPerCore (d.totalRows - d.coreStartRow k) ≤ d.totalRows - d.coreStartRow k :=
            Nat.min_le_right _ _
          omega
        · omega
      exact ⟨hRowTot, hColLt, hAddr⟩

private theorem ceil_partition_covers (totalRows numCores : Nat) (hCores : 0 < numCores) :
    totalRows ≤ numCores * ((totalRows + numCores - 1) / numCores) := by
  have hDiv := Nat.div_add_mod (totalRows + numCores - 1) numCores
  have hMod := Nat.mod_lt (totalRows + numCores - 1) hCores
  omega

/-- **Generic Multi-Core NPU `ExactlyOnce` Theorem**:
Any `symCheckNpuRowProg`-certified NPU program launched with `d.numCores > 0`
covers `[0, d.totalRows * d.width)` with `ExactlyOnce`! -/
theorem npu_launch_exactlyOnce (cfg : NpuPipeConfig) (prog : List NpuStmt) (d : NpuDispatch)
    (hsym : symCheckNpuRowProg cfg prog = true) (hCores : 0 < d.numCores) :
    ∃ events, execNpuLaunch cfg prog d = some events ∧
      ExactlyOnce d.totalRows d.width (events.map NpuWriteEvent.toOutputWrite) := by
  refine ⟨canonicalLaunchWrites d d.numCores, execNpuLaunch_eq_canonical cfg prog hsym d, ?_⟩
  apply exactlyOnce_of_map d.totalRows d.width (canonicalLaunchWrites d d.numCores)
    (fun e => e.addr) NpuWriteEvent.toOutputWrite (fun _ => rfl)
  · intro addr hlt
    rw [canonicalLaunchWrites_filter_eq d d.numCores addr]
    have hCov : d.totalRows ≤ d.coreStartRow d.numCores := by
      unfold NpuDispatch.coreStartRow NpuDispatch.rowsPerCore
      exact ceil_partition_covers d.totalRows d.numCores hCores
    have hMin : Nat.min (d.coreStartRow d.numCores) d.totalRows = d.totalRows := Nat.min_eq_right hCov
    rw [hMin]
    simp [hlt]
  · intro e he
    obtain ⟨hr, hc, ha⟩ := canonicalLaunchWrites_mem_bounds he
    rw [ha]
    have h1 : e.row * d.width + e.col < e.row * d.width + d.width := Nat.add_lt_add_left hc _
    have h2 : e.row * d.width + d.width = (e.row + 1) * d.width := by rw [Nat.add_mul, Nat.one_mul]
    have h3 : (e.row + 1) * d.width ≤ d.totalRows * d.width := Nat.mul_le_mul_right d.width hr
    omega

/-- **Generic Multi-Core NPU `EndToEndLaunch` Bridge** (connects directly to frozen `Contract.lean`). -/
theorem npu_launch_endToEnd (cfg : NpuPipeConfig) (prog : List NpuStmt) (d : NpuDispatch)
    {spec : RowSpec d.totalRows d.width}
    (hsym : symCheckNpuRowProg cfg prog = true) (hCores : 0 < d.numCores)
    (hspec : ∀ i (hi : i < d.totalRows) k (hk : k < d.width), spec i hi k hk) :
    ∃ events, execNpuLaunch cfg prog d = some events ∧
      EndToEndLaunch d.totalRows d.width (events.map NpuWriteEvent.toOutputWrite) spec := by
  obtain ⟨events, hexec, heo⟩ := npu_launch_exactlyOnce cfg prog d hsym hCores
  refine ⟨events, hexec, ⟨heo, ?_⟩⟩
  intro i hi k hk
  have haddr_lt : i * d.width + k < d.totalRows * d.width := by
    have h1 : i * d.width + k < i * d.width + d.width := Nat.add_lt_add_left hk _
    have h2 : i * d.width + d.width = (i + 1) * d.width := by rw [Nat.add_mul, Nat.one_mul]
    have h3 : (i + 1) * d.width ≤ d.totalRows * d.width := Nat.mul_le_mul_right d.width hi
    omega
  have hlen := heo.1 (i * d.width + k) haddr_lt
  cases hf : ((events.map NpuWriteEvent.toOutputWrite).filter fun w => w.addr == i * d.width + k) with
  | nil => simp [hf] at hlen
  | cons w rest =>
    have hw_mem : w ∈ (events.map NpuWriteEvent.toOutputWrite).filter fun w => w.addr == i * d.width + k := by
      rw [hf]; exact List.mem_cons_self
    obtain ⟨hw_in, hw_addr_b⟩ := List.mem_filter.mp hw_mem
    have hw_addr : w.addr = i * d.width + k := beq_iff_eq.mp hw_addr_b
    obtain ⟨ev, hev_in, rfl⟩ := List.mem_map.mp hw_in
    have hev_can : ev ∈ canonicalLaunchWrites d d.numCores := by
      have heq := execNpuLaunch_eq_canonical cfg prog hsym d
      rw [hexec] at heq
      injection heq with hEq
      rwa [← hEq]
    obtain ⟨_, hev_col_lt, hev_addr⟩ := canonicalLaunchWrites_mem_bounds hev_can
    have hw_pos : 0 < d.width := Nat.lt_of_le_of_lt (Nat.zero_le k) hk
    have hEqAddr : ev.row * d.width + ev.col = i * d.width + k := by
      simpa [NpuWriteEvent.toOutputWrite, hev_addr] using hw_addr
    have hRowEq : ev.row = i := by
      have h1 := congrArg (· / d.width) hEqAddr
      dsimp only at h1
      rw [Nat.mul_comm ev.row d.width, Nat.mul_comm i d.width,
          Nat.mul_add_div hw_pos, Nat.mul_add_div hw_pos,
          Nat.div_eq_of_lt hev_col_lt, Nat.div_eq_of_lt hk, Nat.add_zero, Nat.add_zero] at h1
      exact h1
    have hColEq : ev.col = k := by
      rw [hRowEq] at hEqAddr
      exact Nat.add_left_cancel hEqAddr
    refine ⟨ev.toOutputWrite, hw_in, hRowEq, hColEq, hw_addr, ?_, hspec i hi k hk⟩
    intro w' hw' hwa'
    exact heo.unique_writer hw_in hw' (by rw [hwa', hw_addr])

/-- Existential `HasEndToEndLaunch` form for `VerInf.Backend.Contract`. -/
theorem npu_launch_hasEndToEnd (cfg : NpuPipeConfig) (prog : List NpuStmt) (d : NpuDispatch)
    {spec : RowSpec d.totalRows d.width}
    (hsym : symCheckNpuRowProg cfg prog = true) (hCores : 0 < d.numCores)
    (hspec : ∀ i (hi : i < d.totalRows) k (hk : k < d.width), spec i hi k hk) :
    HasEndToEndLaunch d.totalRows d.width spec := by
  obtain ⟨events, _, he2e⟩ := npu_launch_endToEnd cfg prog d hsym hCores hspec
  exact ⟨events.map NpuWriteEvent.toOutputWrite, he2e⟩

/-! ### Part 6: Generic Explicit-`rowsPerCore` Block-Partition Coverage Bridge

Supports NPU kernels whose dispatch specifies `(numRows, width, rowsPerCore, usedCores)`
with `numRows ≤ usedCores * rowsPerCore` and emits one whole-row write event per
`(core, row)` expanded across `[0, width)`. -/

structure RowPartitionDispatch where
  numRows : Nat
  width : Nat
  rowsPerCore : Nat
  usedCores : Nat
  deriving DecidableEq, Repr

def partitionCoreRows (d : RowPartitionDispatch) (core : Nat) : List Nat :=
  let rb := core * d.rowsPerCore
  let re := min d.numRows (rb + d.rowsPerCore)
  (List.range (re - rb)).map (· + rb)

def expandRowOutputWrites (seq core row width : Nat) : List OutputWrite :=
  (List.range width).map fun col => ⟨seq, core, row, col, row * width + col⟩

def partitionCoreWrites (d : RowPartitionDispatch) (core : Nat) : List OutputWrite :=
  ((partitionCoreRows d core).zipIdx).flatMap fun (r, idx) =>
    expandRowOutputWrites idx core r d.width

def partitionLaunchWrites (d : RowPartitionDispatch) : List OutputWrite :=
  (List.range d.usedCores).flatMap (partitionCoreWrites d)

private theorem partition_linear_lt {r c m n : Nat} (hr : r < m) (hc : c < n) :
    r * n + c < m * n := by
  have h1 : (r + 1) * n ≤ m * n := Nat.mul_le_mul_right n hr
  rw [Nat.succ_mul] at h1
  omega

private theorem expandRowOutputWrites_filter (seq core row width addr : Nat) :
    ((expandRowOutputWrites seq core row width).filter fun w => w.addr == addr).length =
      if row * width ≤ addr ∧ addr < row * width + width then 1 else 0 := by
  unfold expandRowOutputWrites
  suffices ∀ limit : Nat,
      (((List.range limit).map fun col => (⟨seq, core, row, col, row * width + col⟩ : OutputWrite)).filter
          fun w => w.addr == addr).length =
        if row * width ≤ addr ∧ addr < row * width + limit then 1 else 0 from
    this width
  intro limit
  induction limit with
  | zero =>
    simp only [List.range_zero, List.map_nil, List.filter_nil, List.length_nil, Nat.add_zero]
    split <;> omega
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.filter_append,
      List.length_append, ih]
    simp only [List.filter_cons, List.filter_nil]
    by_cases heq : (row * width + k == addr) = true
    · have haddr : row * width + k = addr := beq_iff_eq.mp heq
      simp only [heq, ↓reduceIte, List.length_singleton]
      split <;> split <;> omega
    · have hne : row * width + k ≠ addr := fun h => heq (beq_iff_eq.mpr h)
      have heqf : (row * width + k == addr) = false := Bool.eq_false_iff.mpr heq
      simp only [heqf, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero]
      split <;> split <;> omega

private theorem partitionCoreWrites_filter (d : RowPartitionDispatch) (core addr : Nat) :
    ((partitionCoreWrites d core).filter fun w => w.addr == addr).length =
      if (core * d.rowsPerCore) * d.width ≤ addr ∧
          addr < min d.numRows (core * d.rowsPerCore + d.rowsPerCore) * d.width then 1 else 0 := by
  unfold partitionCoreWrites partitionCoreRows
  let rb := core * d.rowsPerCore
  let re := min d.numRows (rb + d.rowsPerCore)
  suffices ∀ (n seq0 : Nat),
      ((((List.range n).map (· + rb)).zipIdx seq0).flatMap
          (fun (r, idx) => expandRowOutputWrites idx core r d.width) |>.filter
          fun w => w.addr == addr).length =
        if rb * d.width ≤ addr ∧ addr < (rb + n) * d.width then 1 else 0 by
    have h := this (re - rb) 0
    by_cases hle : rb ≤ re
    · have hadd : rb + (re - rb) = re := by omega
      simpa [hadd] using h
    · have h0 : re - rb = 0 := by omega
      dsimp only
      rw [h0] at h ⊢
      rw [h, Nat.add_zero]
      have h1 : ¬ (rb * d.width ≤ addr ∧ addr < rb * d.width) := by omega
      have h2 : ¬ (rb * d.width ≤ addr ∧ addr < re * d.width) := by
        intro ⟨ha, hb⟩
        have hmul : re * d.width ≤ rb * d.width := Nat.mul_le_mul_right d.width (by omega)
        omega
      rw [if_neg h1, if_neg h2]
  intro n
  induction n with
  | zero =>
    intro _
    simp only [List.range_zero, List.map_nil, List.zipIdx_nil, List.flatMap_nil,
      List.filter_nil, List.length_nil, Nat.add_zero]
    split <;> omega
  | succ m ih =>
    intro seq0
    rw [List.range_succ, List.map_append, List.map_singleton, List.zipIdx_append,
      List.flatMap_append, List.filter_append, List.length_append, ih seq0]
    simp only [List.length_map, List.length_range, List.zipIdx_cons, List.zipIdx_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, expandRowOutputWrites_filter]
    have hcomm : m + rb = rb + m := by omega
    rw [hcomm]
    have hstep : (rb + (m + 1)) * d.width = (rb + m) * d.width + d.width := by
      have : rb + (m + 1) = (rb + m) + 1 := by omega
      rw [this, Nat.succ_mul]
    rw [hstep]
    by_cases h1 : rb * d.width ≤ addr ∧ addr < (rb + m) * d.width
    · have h2 : ¬ ((rb + m) * d.width ≤ addr ∧ addr < (rb + m) * d.width + d.width) := by omega
      have h3 : rb * d.width ≤ addr ∧ addr < (rb + m) * d.width + d.width := by omega
      simp [h1, h2, h3]
    · by_cases h2 : (rb + m) * d.width ≤ addr ∧ addr < (rb + m) * d.width + d.width
      · have hle : rb * d.width ≤ (rb + m) * d.width := Nat.mul_le_mul_right d.width (by omega)
        have h3 : rb * d.width ≤ addr ∧ addr < (rb + m) * d.width + d.width := by omega
        simp [h1, h2, h3]
      · have h3 : ¬ (rb * d.width ≤ addr ∧ addr < (rb + m) * d.width + d.width) := by omega
        simp [h1, h2, h3]

theorem partitionLaunchWrites_exactlyOnce (d : RowPartitionDispatch)
    (hcov : d.numRows ≤ d.usedCores * d.rowsPerCore) :
    ExactlyOnce d.numRows d.width (partitionLaunchWrites d) := by
  refine ⟨?_, ?_⟩
  · intro addr hlt
    suffices ∀ limit : Nat,
        (((List.range limit).flatMap (partitionCoreWrites d)).filter fun w => w.addr == addr).length =
          if addr < min d.numRows (limit * d.rowsPerCore) * d.width then 1 else 0 by
      have h := this d.usedCores
      have hmin : min d.numRows (d.usedCores * d.rowsPerCore) = d.numRows := Nat.min_eq_left hcov
      unfold partitionLaunchWrites
      simpa [hmin, hlt] using h
    intro limit
    induction limit with
    | zero =>
      simp only [List.range_zero, List.flatMap_nil, List.filter_nil, List.length_nil,
        Nat.zero_mul, Nat.min_eq_right, Nat.zero_le]
      split <;> omega
    | succ c ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.filter_append, List.length_append, ih, partitionCoreWrites_filter,
        Nat.succ_mul]
      by_cases hltc : c * d.rowsPerCore < d.numRows
      · have hmin1 : min d.numRows (c * d.rowsPerCore) = c * d.rowsPerCore :=
          Nat.min_eq_right (by omega)
        rw [hmin1]
        by_cases h1 : addr < (c * d.rowsPerCore) * d.width
        · have h2 : ¬ ((c * d.rowsPerCore) * d.width ≤ addr ∧
              addr < min d.numRows (c * d.rowsPerCore + d.rowsPerCore) * d.width) := by omega
          have hle : (c * d.rowsPerCore) * d.width ≤
              min d.numRows (c * d.rowsPerCore + d.rowsPerCore) * d.width :=
            Nat.mul_le_mul_right d.width (by omega)
          have h3 : addr < min d.numRows (c * d.rowsPerCore + d.rowsPerCore) * d.width := by omega
          simp [h1, h2, h3]
        · by_cases h2 : (c * d.rowsPerCore) * d.width ≤ addr ∧
              addr < min d.numRows (c * d.rowsPerCore + d.rowsPerCore) * d.width
          · simp [h1, h2]
          · have h3 : ¬ (addr < min d.numRows (c * d.rowsPerCore + d.rowsPerCore) * d.width) := by omega
            simp [h1, h2, h3]
      · have hmin1 : min d.numRows (c * d.rowsPerCore) = d.numRows := Nat.min_eq_left (by omega)
        have hmin2 : min d.numRows (c * d.rowsPerCore + d.rowsPerCore) = d.numRows :=
          Nat.min_eq_left (by omega)
        rw [hmin1, hmin2]
        have h2 : ¬ ((c * d.rowsPerCore) * d.width ≤ addr ∧ addr < d.numRows * d.width) := by
          intro ⟨ha, hb⟩
          have hle : d.numRows * d.width ≤ (c * d.rowsPerCore) * d.width :=
            Nat.mul_le_mul_right d.width (by omega)
          omega
        simp [h2]
  · intro w hw
    unfold partitionLaunchWrites partitionCoreWrites at hw
    rw [List.mem_flatMap] at hw
    obtain ⟨core, _, hw1⟩ := hw
    rw [List.mem_flatMap] at hw1
    obtain ⟨⟨r, idx⟩, hmem_zip, hw2⟩ := hw1
    have hr_mem : r ∈ partitionCoreRows d core := by
      have hfst : (r, idx).1 ∈ ((partitionCoreRows d core).zipIdx).map Prod.fst :=
        List.mem_map.mpr ⟨(r, idx), hmem_zip, rfl⟩
      simpa using hfst
    unfold partitionCoreRows at hr_mem
    rw [List.mem_map] at hr_mem
    obtain ⟨off, hoff, hr_eq⟩ := hr_mem
    rw [List.mem_range] at hoff
    have hr_lt : r < d.numRows := by omega
    unfold expandRowOutputWrites at hw2
    rw [List.mem_map] at hw2
    obtain ⟨k, hk, hw_eq⟩ := hw2
    rw [List.mem_range] at hk
    subst hw_eq
    exact partition_linear_lt hr_lt hk

theorem partitionLaunchWrites_endToEnd (d : RowPartitionDispatch)
    {spec : RowSpec d.numRows d.width}
    (hrpc_pos : 0 < d.rowsPerCore)
    (hcov : d.numRows ≤ d.usedCores * d.rowsPerCore)
    (hspec : ∀ i (hi : i < d.numRows) k (hk : k < d.width), spec i hi k hk) :
    EndToEndLaunch d.numRows d.width (partitionLaunchWrites d) spec := by
  have heo := partitionLaunchWrites_exactlyOnce d hcov
  refine ⟨heo, ?_⟩
  intro i hi k hk
  let core := i / d.rowsPerCore
  let off := i % d.rowsPerCore
  have hcore_lt : core < d.usedCores := by
    apply Nat.lt_of_not_le
    intro h1
    have h2 : d.usedCores * d.rowsPerCore ≤ core * d.rowsPerCore :=
      Nat.mul_le_mul_right d.rowsPerCore h1
    have h3 : core * d.rowsPerCore ≤ i := Nat.div_mul_le_self i d.rowsPerCore
    omega
  have hoff_lt : off < d.rowsPerCore := Nat.mod_lt i hrpc_pos
  have hcomm_core : core * d.rowsPerCore = d.rowsPerCore * core := Nat.mul_comm _ _
  have hdiv : d.rowsPerCore * core + off = i := Nat.div_add_mod i d.rowsPerCore
  have hi_eq : off + core * d.rowsPerCore = i := by omega
  have hrb_re : off < min d.numRows (core * d.rowsPerCore + d.rowsPerCore) - core * d.rowsPerCore := by
    omega
  have hi_mem : i ∈ partitionCoreRows d core := by
    unfold partitionCoreRows
    rw [List.mem_map]
    exact ⟨off, List.mem_range.mpr hrb_re, hi_eq⟩
  obtain ⟨idx, hidx, hr_get⟩ := List.getElem_of_mem hi_mem
  have hzip_mem : (i, idx) ∈ (partitionCoreRows d core).zipIdx := by
    have hlen_z : idx < ((partitionCoreRows d core).zipIdx).length := by simpa using hidx
    have hget : ((partitionCoreRows d core).zipIdx)[idx]'hlen_z = (i, idx) := by simp [hr_get]
    rw [← hget]
    exact List.getElem_mem hlen_z
  let w : OutputWrite := ⟨idx, core, i, k, i * d.width + k⟩
  have hw_mem : w ∈ partitionLaunchWrites d := by
    unfold partitionLaunchWrites
    rw [List.mem_flatMap]
    refine ⟨core, List.mem_range.mpr hcore_lt, ?_⟩
    unfold partitionCoreWrites
    rw [List.mem_flatMap]
    refine ⟨(i, idx), hzip_mem, ?_⟩
    unfold expandRowOutputWrites
    rw [List.mem_map]
    exact ⟨k, List.mem_range.mpr hk, rfl⟩
  refine ⟨w, hw_mem, rfl, rfl, rfl, ?_, hspec i hi k hk⟩
  intro w' hw' haddr
  exact heo.unique_writer hw_mem hw' haddr.symm

end VerInf.Backend.Generic.NpuPipeMachine
