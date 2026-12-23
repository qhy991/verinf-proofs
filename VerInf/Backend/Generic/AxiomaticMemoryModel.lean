/-! Parameterized Axiomatic Weak-Memory Consistency Model for Multi-Chip GPU/NPU
Concurrency Slices (`VerInf.Backend.Generic.AxiomaticMemoryModel`).

Inspired by NVIDIA's `NVLitmus` / `Rubigi` (PTX ISA 9.4 axiomatic relational
memory consistency model, Lustig et al. ASPLOS'19 & ISCA'22) and generalized
across VerInf's `O(Backends + Operators)` architecture (ADR-0004):

  1. **Relational Axiomatic Core**: models execution graphs (`events`, `rf`,
     `co`, `scOrder`) with `po`, `poLoc`, `fr`, `morallyStrong`, `sync`, `hb`,
     `coherence`, `atomicity`, `scFence`, `causality`, `mbarLegal`, and
     benign vs. non-benign data-race detection.
  2. **PTX 9.4 Semantics**:
     - Thread hierarchy (`dev`, `cluster`, `block`, `tid`) & scopes
       (`thread`, `cta`, `cluster`, `gpu`, `sys`).
     - Mixed proxies (`generic`, `async`, `pipe`, `roCache`) and `fence.proxy`.
     - `.param` non-memory modeling: kernel parameters are read-only and NEVER
       participate in data races.
     - `red` vs `atom`: `red` NEVER forms an acquire pattern (`red_never_sync_acquire`).
     - `fence.sc` with weak accesses forbids Store Buffering (SB) while
       permitting non-MCA IRIW when `strictMultiCopyAtomic = false`.
     - `mbarrier` legality: detects double-initialization (`mbar_double_init_illegal`)
       and `st.async.complete_tx` vs `mbarrier.arrive.expect_tx` byte mismatches
       (`mbar_tx_mismatch_illegal`).
  3. **Multi-Chip Parameterization (`MemoryModelProfile`)**:
     - `ptx94Profile` (NVIDIA Blackwell/Hopper PTX 9.4)
     - `musaMp31Profile` (Moore Threads MTT S5000 `sysFenceNoFlush` + non-coherent `__ldg`)
     - `ascend910cProfile` (Huawei Ascend 910C pipe/cross-core proxies)
     - `hipMacaProfile` (AMD ROCm / Hygon BW1101 / MetaX C500 workgroup/agent scopes)

All definitions and theorems use Lean 4.19 standard core axioms only
(`0 sorry`, `0 admit`, `0 native_decide`). -/

namespace VerInf.Backend.Generic.AxiomaticMemoryModel

/-! ## 1. Hardware Hierarchy, Scopes, Proxies, and Events -/

/-- Thread coordinate in the GPU/NPU execution hierarchy (`d_c_b_t`). -/
structure ThreadId where
  dev : Nat := 0
  cluster : Nat := 0
  block : Nat := 0
  tid : Nat := 0
  deriving DecidableEq, Repr

/-- Synchronization scope hierarchy (widening from `thread` to `sys`). -/
inductive Scope where
  | thread
  | cta
  | cluster
  | gpu
  | sys
  deriving DecidableEq, Repr

/-- Whether two threads fall within the same `scope` instance. -/
def Scope.includes (s : Scope) (t1 t2 : ThreadId) : Bool :=
  match s with
  | .thread  => t1 == t2
  | .cta     => t1.dev == t2.dev && t1.cluster == t2.cluster && t1.block == t2.block
  | .cluster => t1.dev == t2.dev && t1.cluster == t2.cluster
  | .gpu     => t1.dev == t2.dev
  | .sys     => true

/-- Memory proxy domain (PTX generic/async, NPU pipe, or non-coherent RO cache). -/
inductive Proxy where
  | generic
  | async
  | pipe
  | roCache
  deriving DecidableEq, Repr

/-- Address space (`param` is host-supplied read-only non-memory, never races). -/
inductive AddrSpace where
  | global
  | shared
  | param
  deriving DecidableEq, Repr

/-- Memory ordering strength. -/
inductive Ordering where
  | weak
  | relaxed
  | acquire
  | release
  | acqRel
  | sc
  deriving DecidableEq, Repr

def Ordering.isStrong : Ordering → Bool
  | .weak => false
  | _ => true

def Ordering.hasAcquire : Ordering → Bool
  | .acquire | .acqRel | .sc => true
  | _ => false

def Ordering.hasRelease : Ordering → Bool
  | .release | .acqRel | .sc => true
  | _ => false

/-- Concrete event kind in an axiomatic execution graph. -/
inductive OpKind where
  | initWrite
  | read
  | write
  | rmwAtom
  | red
  | fenceAcqRel
  | fenceSc
  | fenceProxy
  | barSync
  | mbarInit (expectCount : Nat)
  | mbarArrive (expectTx : Nat)
  | mbarWait
  | stAsync (barLoc : Nat) (txBytes : Nat)
  | sysFenceNoFlush
  | ldRoCache
  deriving DecidableEq, Repr

/-- Single dynamic event in an execution graph. -/
structure Event where
  eid : Nat
  th : ThreadId
  poIdx : Nat
  space : AddrSpace
  proxy : Proxy
  op : OpKind
  ord : Ordering
  scope : Scope
  loc : Nat
  readVal : Nat := 0
  writeVal : Nat := 0
  deriving DecidableEq, Repr

def Event.isInit (e : Event) : Bool :=
  match e.op with
  | .initWrite => true
  | _ => false

def Event.isMemRead (e : Event) : Bool :=
  match e.op with
  | .read | .rmwAtom | .ldRoCache => true
  | _ => false

def Event.isMemWrite (e : Event) : Bool :=
  match e.op with
  | .initWrite | .write | .rmwAtom | .red | .stAsync _ _ => true
  | _ => false

def Event.isMemAccess (e : Event) : Bool :=
  e.isMemRead || e.isMemWrite

def Event.isMbarInit (e : Event) : Bool :=
  match e.op with
  | .mbarInit _ => true
  | _ => false

def Event.isFenceSc (e : Event) : Bool :=
  match e.op with
  | .fenceSc => true
  | _ => false

def Event.isFenceProxy (e : Event) : Bool :=
  match e.op with
  | .fenceProxy => true
  | _ => false

def Event.isBarSync (e : Event) : Bool :=
  match e.op with
  | .barSync => true
  | _ => false

/-! ## 2. Declarative Backend Memory Model Profiles (`O(Backends)`) -/

/-- Declarative hardware memory-model profile parameterizing the axiomatic
evaluator across GPU/NPU chips without duplicating consistency proofs. -/
structure MemoryModelProfile where
  name : String
  /-- PTX 9.4 (`doc/red.md`): `red` instructions never form acquire patterns. -/
  redFormsAcquire : Bool := false
  /-- PTX 9.4 (`doc/fencesc.md`): `fence.sc` forbids SB even with weak accesses. -/
  fenceScOrdersWeakSB : Bool := true
  /-- Whether weak/relaxed reads are strictly multi-copy atomic (false on PTX 9.4 -> permits IRIW). -/
  strictMultiCopyAtomic : Bool := false
  /-- Whether cross-proxy generic↔async/pipe accesses require an explicit proxy fence. -/
  requiresProxyFence : Bool := true
  /-- MTT S5000 EXP-01: `__threadfence_system_noflush` does NOT flush L2 to system memory. -/
  noFlushFenceOrdersCrossGpu : Bool := false
  /-- MTT S5000 EXP-02: `__ldg` RO cache is NOT coherent with peer writes or fences. -/
  roCacheCoherent : Bool := false
  deriving DecidableEq, Repr

/-- NVIDIA PTX ISA 9.4 (Hopper / Blackwell `sm_90`/`sm_100`/`sm_103a`) profile. -/
def ptx94Profile : MemoryModelProfile := {
  name := "nvidia_ptx_9_4"
  redFormsAcquire := false
  fenceScOrdersWeakSB := true
  strictMultiCopyAtomic := false
  requiresProxyFence := true
  noFlushFenceOrdersCrossGpu := false
  roCacheCoherent := false
}

/-- Moore Threads MTT S5000 (`musa` / `mp_31`) real-silicon calibrated profile. -/
def musaMp31Profile : MemoryModelProfile := {
  name := "mthreads_musa_mp31"
  redFormsAcquire := false
  fenceScOrdersWeakSB := true
  strictMultiCopyAtomic := false
  requiresProxyFence := true
  noFlushFenceOrdersCrossGpu := false
  roCacheCoherent := false
}

/-- Huawei Ascend 910C (`DaVinci` / HIVM) pipe-proxy & cross-core sync profile. -/
def ascend910cProfile : MemoryModelProfile := {
  name := "huawei_ascend_910c"
  redFormsAcquire := false
  fenceScOrdersWeakSB := true
  strictMultiCopyAtomic := false
  requiresProxyFence := true
  noFlushFenceOrdersCrossGpu := false
  roCacheCoherent := true
}

/-- AMD ROCm / Hygon BW1101 / MetaX C500 (`hip`/`maca`) workgroup/agent scope profile. -/
def hipMacaProfile : MemoryModelProfile := {
  name := "amd_hip_metax_maca"
  redFormsAcquire := false
  fenceScOrdersWeakSB := true
  strictMultiCopyAtomic := false
  requiresProxyFence := false
  noFlushFenceOrdersCrossGpu := false
  roCacheCoherent := true
}

/-! ## 3. Execution Graphs & Relational Operators -/

/-- Candidate execution graph (typically discovered by Z3 and certified in Lean). -/
structure Execution where
  events : List Event
  /-- Reads-from edges `(writerEid, readerEid)`. -/
  rf : List (Nat × Nat)
  /-- Coherence order edges `(earlierWriterEid, laterWriterEid)` on same location. -/
  co : List (Nat × Nat)
  /-- Total order over SC fences `(earlierFenceEid, laterFenceEid)`. -/
  scOrder : List (Nat × Nat) := []
  deriving DecidableEq, Repr

def Execution.findEvent (exec : Execution) (eid : Nat) : Option Event :=
  exec.events.find? (fun e => e.eid == eid)

/-- Program order: same thread, non-init, strictly increasing `poIdx`. -/
def poRel (e1 e2 : Event) : Bool :=
  !e1.isInit && !e2.isInit && e1.th == e2.th && decide (e1.poIdx < e2.poIdx)

/-- Same-location, same-proxy program order (`po_loc`).
    Under PTX 9.4 Mixed-Proxy (ISCA'22), cross-proxy accesses on the same
    location are NOT ordered by `po_loc` unless bridged by a proxy fence (`hb_loc`). -/
def poLocRel (prof : MemoryModelProfile) (e1 e2 : Event) : Bool :=
  poRel e1 e2 && e1.isMemAccess && e2.isMemAccess &&
    e1.space == e2.space && e1.loc == e2.loc &&
    (!prof.requiresProxyFence || e1.proxy == e2.proxy)

/-- Whether an event can act as an acquire endpoint under `prof`.
    Notably, `red` NEVER forms an acquire pattern when `prof.redFormsAcquire = false`
    (PTX ISA 9.4 / NVLitmus `doc/red.md`), and non-coherent `ldRoCache` never acquires
    when `prof.roCacheCoherent = false` (MTT S5000 EXP-02). -/
def Event.canAcquire (prof : MemoryModelProfile) (e : Event) : Bool :=
  match e.op with
  | .red => prof.redFormsAcquire && e.ord.hasAcquire
  | .ldRoCache => prof.roCacheCoherent && e.ord.hasAcquire
  | .read | .rmwAtom | .fenceAcqRel | .fenceSc => e.ord.hasAcquire
  | _ => false

/-- Whether an event can act as a release endpoint under `prof`. -/
def Event.canRelease (prof : MemoryModelProfile) (e : Event) : Bool :=
  match e.op with
  | .sysFenceNoFlush => prof.noFlushFenceOrdersCrossGpu
  | .write | .rmwAtom | .red | .fenceAcqRel | .fenceSc | .stAsync _ _ => e.ord.hasRelease
  | _ => false

/-- PTX 9.4 morally-strong relation between two operations:
    both strong, mutual scope inclusion, and matching proxy (unless backend waives proxy). -/
def morallyStrong (prof : MemoryModelProfile) (e1 e2 : Event) : Bool :=
  e1.ord.isStrong && e2.ord.isStrong &&
    e1.scope.includes e1.th e2.th && e2.scope.includes e2.th e1.th &&
    (!prof.requiresProxyFence || e1.proxy == e2.proxy)

/-- Direct release-acquire synchronization edge on an `rf` pair `(w, r)`. -/
def isDirectRelAcqSync (prof : MemoryModelProfile) (w r : Event) : Bool :=
  morallyStrong prof w r && w.canRelease prof && r.canAcquire prof

/-- Whether `e1` and `e2` are bridged by an intervening `fenceProxy` in `po`. -/
def hasProxyFenceBetween (exec : Execution) (e1 e2 : Event) : Bool :=
  exec.events.any fun fp =>
    fp.isFenceProxy && poRel e1 fp && poRel fp e2 &&
      fp.scope.includes e1.th e2.th

/-- Whether a `fence.acq_rel` / `fence.sc` sits in `po` between `e1` and `e2`
    and covers `other`'s thread with matching scope. -/
def hasReleaseFenceBefore (prof : MemoryModelProfile) (exec : Execution)
    (w target : Event) : Bool :=
  exec.events.any fun f =>
    (f.op == .fenceAcqRel || f.op == .fenceSc ||
      (prof.noFlushFenceOrdersCrossGpu && f.op == .sysFenceNoFlush)) &&
    poRel f w && f.scope.includes f.th target.th

def hasAcquireFenceAfter (exec : Execution) (r src : Event) : Bool :=
  exec.events.any fun f =>
    (f.op == .fenceAcqRel || f.op == .fenceSc) &&
    poRel r f && f.scope.includes f.th src.th

/-! ## 4. `mbarrier` Legality (Double-Init & `st.async` TX-Byte Conservation) -/

/-- Checks that no two distinct `mbarrier.init` events initialize the same barrier location. -/
def noDoubleMbarInit (exec : Execution) : Bool :=
  exec.events.all fun e1 =>
    exec.events.all fun e2 =>
      if e1.isMbarInit && e2.isMbarInit && e1.eid != e2.eid && e1.loc == e2.loc then
        false
      else
        true

/-- Total `complete_tx` bytes issued by `st.async` operations targeting `barLoc`. -/
def totalStAsyncTxBytes (exec : Execution) (barLoc : Nat) : Nat :=
  exec.events.foldl (fun acc e =>
    match e.op with
    | .stAsync b bytes => if b == barLoc then acc + bytes else acc
    | _ => acc) 0

/-- Total `expect_tx` bytes registered by `mbarrier.arrive.expect_tx` on `barLoc`. -/
def totalMbarExpectTx (exec : Execution) (barLoc : Nat) : Nat :=
  exec.events.foldl (fun acc e =>
    match e.op with
    | .mbarArrive tx => if e.loc == barLoc then acc + tx else acc
    | _ => acc) 0

/-- Every `st.async` targeting `barLoc` must have matching `expect_tx` bytes registered
    on `barLoc` (PTX 9.4 / NVLitmus `st.async.racy.sptx.fail`). -/
def mbarTxConservationOk (exec : Execution) : Bool :=
  exec.events.all fun e =>
    match e.op with
    | .stAsync barLoc _ =>
        decide (totalStAsyncTxBytes exec barLoc = totalMbarExpectTx exec barLoc)
    | _ => true

/-- Combined `mbarrier` legality predicate. -/
def mbarLegal (exec : Execution) : Bool :=
  noDoubleMbarInit exec && mbarTxConservationOk exec

/-! ## 5. Derived Relations: `po`, `fr`, `sync`, `hb`, and Graph Acyclicity -/

/-- Exact finite-graph edge list for `po`. -/
def poEdges (exec : Execution) : List (Nat × Nat) :=
  exec.events.flatMap fun e1 =>
    exec.events.filterMap fun e2 =>
      if poRel e1 e2 then some (e1.eid, e2.eid) else none

/-- Exact finite-graph edge list for `po_loc`. -/
def poLocEdges (prof : MemoryModelProfile) (exec : Execution) : List (Nat × Nat) :=
  exec.events.flatMap fun e1 =>
    exec.events.filterMap fun e2 =>
      if poLocRel prof e1 e2 then some (e1.eid, e2.eid) else none

/-- From-reads relation `fr = (rf⁻¹ ; co) \ id`: `(r, w2)` whenever `(w1, r) ∈ rf`,
    `(w1, w2) ∈ co`, `w2 ≠ w1`, and `w2 ≠ r` (excludes RMW self-loops). -/
def frEdges (exec : Execution) : List (Nat × Nat) :=
  exec.rf.flatMap fun (w1, r) =>
    exec.co.filterMap fun (cw1, w2) =>
      if cw1 == w1 && w2 != w1 && w2 != r then some (r, w2) else none

/-- Synchronization edges `sync` under `prof`:
    1. Direct release-acquire (`rf` + morally-strong + release/acquire).
    2. Fence-mediated release-acquire (`fence ; st` -> `rf` -> `ld ; fence`, strong & in-scope).
    3. CTA barrier (`barSync` matching CTA & barrier ID `loc`).
    4. `mbarrier` completion (`mbarArrive` / `stAsync` -> `mbarWait` on same `barLoc`,
       ONLY when `mbarTxConservationOk` holds for that barrier!). -/
def syncEdges (prof : MemoryModelProfile) (exec : Execution) : List (Nat × Nat) :=
  let rfSync : List (Nat × Nat) :=
    exec.rf.filterMap fun (wId, rId) =>
      match exec.findEvent wId, exec.findEvent rId with
      | some w, some r =>
          if isDirectRelAcqSync prof w r then
            some (wId, rId)
          else if morallyStrong prof w r &&
              (w.canRelease prof || hasReleaseFenceBefore prof exec w r) &&
              (r.canAcquire prof || hasAcquireFenceAfter exec r w) &&
              (prof.roCacheCoherent || r.op != .ldRoCache) then
            some (wId, rId)
          else
            none
      | _, _ => none
  let barEdges : List (Nat × Nat) :=
    exec.events.flatMap fun b1 =>
      if !b1.isBarSync then []
      else
        exec.events.filterMap fun b2 =>
          if b2.isBarSync && b1.eid != b2.eid && b1.loc == b2.loc &&
              Scope.cta.includes b1.th b2.th then
            some (b1.eid, b2.eid)
          else
            none
  let mbarEdges : List (Nat × Nat) :=
    if !mbarLegal exec then []
    else
      exec.events.flatMap fun a =>
        match a.op with
        | .mbarArrive _ =>
            exec.events.filterMap fun w =>
              if w.op == .mbarWait && w.loc == a.loc &&
                  a.scope.includes a.th w.th && w.scope.includes w.th a.th then
                some (a.eid, w.eid)
              else none
        | .stAsync barLoc _ =>
            exec.events.filterMap fun w =>
              if w.op == .mbarWait && w.loc == barLoc &&
                  a.scope.includes a.th w.th && w.scope.includes w.th a.th then
                some (a.eid, w.eid)
              else none
        | _ => []
  rfSync ++ barEdges ++ mbarEdges

/-- Bounded BFS reachability over an edge list `edges` from `start` to `target` in `<= fuel` steps. -/
def reachesAux (edges : List (Nat × Nat)) (target : Nat) : Nat → List Nat → Bool
  | 0, _ => false
  | fuel + 1, frontier =>
      let nexts := frontier.flatMap fun u =>
        edges.filterMap fun (a, b) => if a == u then some b else none
      if nexts.contains target then true
      else if nexts.isEmpty then false
      else reachesAux edges target fuel (nexts.eraseDups)

/-- Non-empty path reachability `u →⁺ v` over `edges` on a graph of `bound` vertices. -/
def reaches (edges : List (Nat × Nat)) (bound : Nat) (u v : Nat) : Bool :=
  reachesAux edges v bound [u]

/-- Exact finite-graph acyclicity check: no vertex reaches itself in `1..bound` steps. -/
def isAcyclic (nodes : List Nat) (edges : List (Nat × Nat)) : Bool :=
  let bound := nodes.length + 1
  nodes.all fun u => !(reaches edges bound u u)

/-- Same-proxy program-order edges (or cross-proxy edges explicitly bridged by
    `fenceProxy` or a legal `mbarrier` wait completion). -/
def proxyOrderedPoEdges (prof : MemoryModelProfile) (exec : Execution) : List (Nat × Nat) :=
  let mbarOk := mbarLegal exec
  exec.events.flatMap fun e1 =>
    exec.events.filterMap fun e2 =>
      if poRel e1 e2 then
        if !prof.requiresProxyFence || e1.proxy == e2.proxy ||
            e1.isFenceProxy || e2.isFenceProxy ||
            (mbarOk && e1.op == .mbarWait) ||
            hasProxyFenceBetween exec e1 e2 then
          some (e1.eid, e2.eid)
        else
          none
      else
        none

/-- Happens-before edge generator `(proxyOrderedPo ∪ sync)`. -/
def hbEdges (prof : MemoryModelProfile) (exec : Execution) : List (Nat × Nat) :=
  proxyOrderedPoEdges prof exec ++ syncEdges prof exec

/-! ## 6. Core Axioms: Well-Formedness, Coherence, Atomicity, `fence.sc`, Causality -/

/-- Well-formedness of an execution graph:
    - Unique EIDs.
    - No writes to `.param` (host parameters are read-only non-memory).
    - Every non-init read has a unique `rf` incoming edge from a write to the same
      address space & location whose `writeVal` equals the read's `readVal`.
    - Every `co` edge connects distinct writes to the same non-param location. -/
def wellFormed (exec : Execution) : Bool :=
  let eids := exec.events.map Event.eid
  let uniqueEids := eids.eraseDups.length == eids.length
  let noParamWrite := exec.events.all fun e => !(e.space == .param && e.isMemWrite)
  let rfOk := exec.events.all fun r =>
    if r.isMemRead && r.space != .param then
      let incoming := exec.rf.filter (fun p => p.2 == r.eid)
      match incoming with
      | [(wId, _)] =>
          match exec.findEvent wId with
          | some w =>
              w.isMemWrite && w.space == r.space && w.loc == r.loc &&
                w.writeVal == r.readVal
          | none => false
      | _ => false
    else
      true
  let coOk := exec.co.all fun (w1Id, w2Id) =>
    w1Id != w2Id &&
    match exec.findEvent w1Id, exec.findEvent w2Id with
    | some w1, some w2 =>
        w1.isMemWrite && w2.isMemWrite && w1.space != .param &&
          w1.space == w2.space && w1.loc == w2.loc && !w2.isInit
    | _, _ => false
  uniqueEids && noParamWrite && rfOk && coOk

/-- Same-location happens-before edges `hb_loc = hb⁺ ∩ sameLoc`:
    captures PTX 9.4 coherence-with-causality (e.g., in MP with `st.release.gpu` /
    `ld.acquire.gpu`, `st x=42 -hb-> ld x` forces `ld x` to NOT read a stale value
    preceding `st x=42` in `co`, while keeping weak non-MCA IRIW permitted!). -/
def hbLocEdges (prof : MemoryModelProfile) (exec : Execution) : List (Nat × Nat) :=
  let hb := hbEdges prof exec
  let bound := exec.events.length + 1
  exec.events.flatMap fun e1 =>
    if !e1.isMemAccess || e1.space == .param then []
    else
      exec.events.filterMap fun e2 =>
        if e1.eid != e2.eid && e2.isMemAccess && e1.space == e2.space &&
            e1.loc == e2.loc && reaches hb bound e1.eid e2.eid then
          some (e1.eid, e2.eid)
        else
          none

/-- Coherence axiom (PTX 9.4): `po_loc ∪ hb_loc ∪ rf ∪ co ∪ fr` is acyclic. -/
def coherenceOk (prof : MemoryModelProfile) (exec : Execution) : Bool :=
  let nodes := exec.events.map Event.eid
  let edges := poLocEdges prof exec ++ hbLocEdges prof exec ++ exec.rf ++ exec.co ++ frEdges exec
  isAcyclic nodes edges

/-- Atomicity axiom: for every `rmwAtom` reading from `w`, no write `w'` sits
    strictly between `w` and the RMW in `co`. -/
def atomicityOk (exec : Execution) : Bool :=
  exec.events.all fun rmw =>
    if rmw.op != .rmwAtom then true
    else
      exec.rf.all fun (wId, rId) =>
        if rId != rmw.eid then true
        else
          exec.co.all fun (a, b) =>
            !(a == wId && exec.co.contains (b, rmw.eid))

/-- `fence.sc` / SC-order axiom (PTX 9.4 `doc/fencesc.md`):
    - `scOrder` on `fence.sc` events is acyclic and respects `hb` between SC fences.
    - When `prof.fenceScOrdersWeakSB = true`, Store Buffering across two SC fences
      (`w1 -po-> f1 -po-> r1`, `w2 -po-> f2 -po-> r2`, `r1 -fr-> w2`, `r2 -fr-> w1`)
      is forbidden because `(f1, f2)` must be ordered in `scOrder` compatibly with
      `po ; fr ; po` (even if `w1,r1,w2,r2` are weak!). -/
def scFenceOk (prof : MemoryModelProfile) (exec : Execution) : Bool :=
  let nodes := exec.events.map Event.eid
  let sbDerived : List (Nat × Nat) :=
    if !prof.fenceScOrdersWeakSB then []
    else
      let fr := frEdges exec
      let po := poEdges exec
      -- If w1 -po-> f1 -po-> r1 and r1 -fr-> w2 and w2 -po-> f2 (and fences cover each other),
      -- then f2 must NOT precede f1 in scOrder (equivalently f1 -> f2 in sc-sb).
      exec.events.flatMap fun f1 =>
        if !f1.isFenceSc then []
        else
          exec.events.filterMap fun f2 =>
            if !f2.isFenceSc || f1.eid == f2.eid ||
                !(f1.scope.includes f1.th f2.th && f2.scope.includes f2.th f1.th) then
              none
            else
              let hasFrChain := exec.events.any fun r1 =>
                po.contains (f1.eid, r1.eid) &&
                exec.events.any fun w2 =>
                  fr.contains (r1.eid, w2.eid) && po.contains (w2.eid, f2.eid)
              if hasFrChain then some (f1.eid, f2.eid) else none
  let scEdges := exec.scOrder ++ sbDerived
  isAcyclic nodes scEdges

/-- Causality axiom: `hb` (`proxyOrderedPo ∪ sync`) plus strong-observation edges is acyclic.
    When `prof.strictMultiCopyAtomic = false` (PTX 9.4), weak-access `rf`/`fr` do NOT force
    global multi-copy-atomic causality, so IRIW with weak accesses remains consistent! -/
def causalityOk (prof : MemoryModelProfile) (exec : Execution) : Bool :=
  let nodes := exec.events.map Event.eid
  let mcaEdges : List (Nat × Nat) :=
    if prof.strictMultiCopyAtomic then
      exec.rf ++ exec.co ++ frEdges exec
    else
      []
  isAcyclic nodes (hbEdges prof exec ++ mcaEdges)

/-- Full axiomatic consistency predicate under `prof`. -/
def consistent (prof : MemoryModelProfile) (exec : Execution) : Bool :=
  wellFormed exec &&
    coherenceOk prof exec &&
    atomicityOk exec &&
    scFenceOk prof exec &&
    causalityOk prof exec &&
    mbarLegal exec

/-! ## 7. Data-Race Detection & Benign vs. Non-Benign Classification -/

/-- Two events conflict iff they are non-init accesses from distinct threads to the
    same non-`.param` location, at least one writes, and they are NOT morally-strong. -/
def conflicts (prof : MemoryModelProfile) (e1 e2 : Event) : Bool :=
  !e1.isInit && !e2.isInit &&
    e1.isMemAccess && e2.isMemAccess &&
    e1.space != .param && e2.space != .param &&
    e1.space == e2.space && e1.loc == e2.loc &&
    e1.th != e2.th &&
    (e1.isMemWrite || e2.isMemWrite) &&
    !(morallyStrong prof e1 e2)

/-- Pair `(e1, e2)` forms a data race in `exec` under `prof` iff they conflict
    and neither happens-before the other (`hb`). -/
def isDataRace (prof : MemoryModelProfile) (exec : Execution) (e1 e2 : Event) : Bool :=
  if !conflicts prof e1 e2 then false
  else
    let hb := hbEdges prof exec
    let bound := exec.events.length + 1
    !(reaches hb bound e1.eid e2.eid) && !(reaches hb bound e2.eid e1.eid)

/-- List all racy event pairs `(e1.eid, e2.eid)` (deduplicated with `e1.eid < e2.eid`). -/
def dataRacePairs (prof : MemoryModelProfile) (exec : Execution) : List (Nat × Nat) :=
  exec.events.flatMap fun e1 =>
    exec.events.filterMap fun e2 =>
      if decide (e1.eid < e2.eid) && isDataRace prof exec e1 e2 then
        some (e1.eid, e2.eid)
      else
        none

def hasDataRace (prof : MemoryModelProfile) (exec : Execution) : Bool :=
  !(dataRacePairs prof exec).isEmpty

/-- Benign vs. non-benign race classification (NVLitmus semantics):
    a race is **non-benign** iff the racy execution also violates the user outcome assertion. -/
def hasNonBenignRace (prof : MemoryModelProfile) (exec : Execution)
    (outcomeOk : Execution → Bool) : Bool :=
  hasDataRace prof exec && !(outcomeOk exec)

/-! ## 8. Universal Machine-Checked Soundness Theorems (`0 sorry`) -/

/-- Theorem 1 (NVLitmus `.param` non-memory rule):
    A `.param` access NEVER conflicts or races with any event in any execution
    under any hardware memory-model profile. -/
theorem param_never_races (prof : MemoryModelProfile) (exec : Execution)
    (e1 e2 : Event) (hParam : e1.space = .param ∨ e2.space = .param) :
    isDataRace prof exec e1 e2 = false := by
  unfold isDataRace conflicts
  rcases hParam with h | h <;> simp [h]

/-- Theorem 2 (PTX 9.4 / NVLitmus `doc/red.md`):
    Under any profile with `redFormsAcquire = false` (including `ptx94Profile`),
    a `red` instruction NEVER forms a direct release-acquire synchronization edge. -/
theorem red_never_sync_acquire (prof : MemoryModelProfile) (w r : Event)
    (hNoRed : prof.redFormsAcquire = false) (hRed : r.op = .red) :
    isDirectRelAcqSync prof w r = false := by
  unfold isDirectRelAcqSync Event.canAcquire
  simp [hRed, hNoRed]

/-- Theorem 3 (PTX Mixed-Proxy Rule / ISCA'22):
    Under any profile with `requiresProxyFence = true` (PTX 9.4 / MTT S5000 / Ascend 910C),
    events in different proxies (`e1.proxy ≠ e2.proxy`) are NEVER morally strong. -/
theorem diff_proxy_not_morally_strong (prof : MemoryModelProfile) (e1 e2 : Event)
    (hReq : prof.requiresProxyFence = true) (hDiff : e1.proxy ≠ e2.proxy) :
    morallyStrong prof e1 e2 = false := by
  unfold morallyStrong
  have hBeq : (e1.proxy == e2.proxy) = false := beq_false_of_ne hDiff
  simp [hReq, hBeq]

/-- Theorem 4 (Scope Inclusion Monotonicity):
    Cross-block threads with CTA scope are NEVER morally strong. -/
theorem cross_block_cta_scope_not_morally_strong (prof : MemoryModelProfile) (e1 e2 : Event)
    (hScope : e1.scope = .cta) (hDiffBlock : e1.th.block ≠ e2.th.block) :
    morallyStrong prof e1 e2 = false := by
  unfold morallyStrong Scope.includes
  have hBeq : (e1.th.block == e2.th.block) = false := beq_false_of_ne hDiffBlock
  simp [hScope, hBeq]

/-- Theorem 5 (PTX 9.4 / NVLitmus `double-init.sptx.fail`):
    Any execution containing two distinct `mbarrier.init` events targeting the
    same barrier location violates `mbarLegal` and therefore `consistent`. -/
theorem mbar_double_init_illegal (prof : MemoryModelProfile) (exec : Execution)
    (e1 e2 : Event) (h1 : e1 ∈ exec.events) (h2 : e2 ∈ exec.events)
    (hInit1 : e1.isMbarInit = true) (hInit2 : e2.isMbarInit = true)
    (hNe : e1.eid ≠ e2.eid) (hLoc : e1.loc = e2.loc) :
    consistent prof exec = false := by
  have hNoDbl : noDoubleMbarInit exec = false := by
    unfold noDoubleMbarInit
    rw [List.all_eq_false]
    refine ⟨e1, h1, ?_⟩
    rw [Bool.not_eq_true, List.all_eq_false]
    refine ⟨e2, h2, ?_⟩
    have hNeB : (e1.eid != e2.eid) = true := bne_iff_ne.mpr hNe
    simp [hInit1, hInit2, hNeB, hLoc]
  unfold consistent mbarLegal
  simp [hNoDbl]

/-- Theorem 6 (PTX 9.4 / NVLitmus `st.async.racy.sptx.fail`):
    Any execution with a `st.async` whose barrier's total `complete_tx` bytes
    differ from total `mbarrier.arrive.expect_tx` bytes violates `mbarLegal`
    and therefore `consistent`. -/
theorem mbar_tx_mismatch_illegal (prof : MemoryModelProfile) (exec : Execution)
    (e : Event) (barLoc txBytes : Nat) (hMem : e ∈ exec.events)
    (hOp : e.op = .stAsync barLoc txBytes)
    (hMismatch : totalStAsyncTxBytes exec barLoc ≠ totalMbarExpectTx exec barLoc) :
    consistent prof exec = false := by
  have hTx : mbarTxConservationOk exec = false := by
    unfold mbarTxConservationOk
    rw [List.all_eq_false]
    refine ⟨e, hMem, ?_⟩
    simp [hOp, hMismatch]
  unfold consistent mbarLegal
  simp [hTx]

/-- Theorem 7 (MTT S5000 EXP-01 Silicon-Calibrated Rule):
    Under `musaMp31Profile`, `__threadfence_system_noflush` never acts as a
    valid release fence. -/
theorem musa_noflush_cannot_release (e : Event) (hOp : e.op = .sysFenceNoFlush) :
    e.canRelease musaMp31Profile = false := by
  unfold Event.canRelease musaMp31Profile
  simp [hOp]

/-- Theorem 8 (MTT S5000 EXP-02 Silicon-Calibrated Rule):
    Under `musaMp31Profile`, non-coherent `__ldg` (`ldRoCache`) never acts as
    an acquire read. -/
theorem musa_ldg_cannot_acquire (e : Event) (hOp : e.op = .ldRoCache) :
    e.canAcquire musaMp31Profile = false := by
  unfold Event.canAcquire musaMp31Profile
  simp [hOp]

/-! ## 9. Built-In Canonical Litmus Certificates (Kernel-Reduced, Zero `native_decide`) -/

private def t0 : ThreadId := { dev := 0, cluster := 0, block := 0, tid := 0 }
private def t1 : ThreadId := { dev := 0, cluster := 0, block := 1, tid := 0 }

/-- Canonical MP (`Message Passing`) with GPU-scope `st.release.gpu` + `ld.acquire.gpu`:
    reading `flag = 1` and `x = 42` is consistent and race-free. -/
def execMpGpuSafe : Execution := {
  events := [
    { eid := 0, th := t0, poIdx := 0, space := .global, proxy := .generic, op := .initWrite, ord := .weak, scope := .sys, loc := 0, writeVal := 0 },
    { eid := 1, th := t0, poIdx := 0, space := .global, proxy := .generic, op := .initWrite, ord := .weak, scope := .sys, loc := 1, writeVal := 0 },
    { eid := 2, th := t0, poIdx := 1, space := .global, proxy := .generic, op := .write, ord := .weak, scope := .gpu, loc := 0, writeVal := 42 },
    { eid := 3, th := t0, poIdx := 2, space := .global, proxy := .generic, op := .write, ord := .release, scope := .gpu, loc := 1, writeVal := 1 },
    { eid := 4, th := t1, poIdx := 1, space := .global, proxy := .generic, op := .read, ord := .acquire, scope := .gpu, loc := 1, readVal := 1 },
    { eid := 5, th := t1, poIdx := 2, space := .global, proxy := .generic, op := .read, ord := .weak, scope := .gpu, loc := 0, readVal := 42 }
  ]
  rf := [(3, 4), (2, 5)]
  co := [(0, 2), (1, 3)]
}

theorem cert_mp_gpu_safe :
    consistent ptx94Profile execMpGpuSafe = true ∧
    hasDataRace ptx94Profile execMpGpuSafe = false := by
  decide

/-- Canonical MP with CTA-scope release/acquire across two blocks (`b0` vs `b1`):
    scope mismatch prevents `sync`, so reading stale `x = 0` is consistent AND
    witnesses a non-benign data race on `x` (`eid 2` vs `eid 5`). -/
def execMpCtaCrossBlockRacy : Execution := {
  events := [
    { eid := 0, th := t0, poIdx := 0, space := .global, proxy := .generic, op := .initWrite, ord := .weak, scope := .sys, loc := 0, writeVal := 0 },
    { eid := 1, th := t0, poIdx := 0, space := .global, proxy := .generic, op := .initWrite, ord := .weak, scope := .sys, loc := 1, writeVal := 0 },
    { eid := 2, th := t0, poIdx := 1, space := .global, proxy := .generic, op := .write, ord := .weak, scope := .cta, loc := 0, writeVal := 42 },
    { eid := 3, th := t0, poIdx := 2, space := .global, proxy := .generic, op := .write, ord := .release, scope := .cta, loc := 1, writeVal := 1 },
    { eid := 4, th := t1, poIdx := 1, space := .global, proxy := .generic, op := .read, ord := .acquire, scope := .cta, loc := 1, readVal := 1 },
    { eid := 5, th := t1, poIdx := 2, space := .global, proxy := .generic, op := .read, ord := .weak, scope := .cta, loc := 0, readVal := 0 }
  ]
  rf := [(3, 4), (0, 5)]
  co := [(0, 2), (1, 3)]
}

theorem cert_mp_cta_cross_block_racy :
    consistent ptx94Profile execMpCtaCrossBlockRacy = true ∧
    hasDataRace ptx94Profile execMpCtaCrossBlockRacy = true := by
  decide

/-- Canonical SB (`Store Buffering`) with weak accesses + `fence.sc.gpu`:
    the `(r1 = 0, r2 = 0)` outcome is FORBIDDEN (`consistent = false`) by `scFenceOk`. -/
def execSbFenceScZeroZero : Execution := {
  events := [
    { eid := 0, th := t0, poIdx := 0, space := .global, proxy := .generic, op := .initWrite, ord := .weak, scope := .sys, loc := 0, writeVal := 0 },
    { eid := 1, th := t0, poIdx := 0, space := .global, proxy := .generic, op := .initWrite, ord := .weak, scope := .sys, loc := 1, writeVal := 0 },
    { eid := 2, th := t0, poIdx := 1, space := .global, proxy := .generic, op := .write, ord := .weak, scope := .gpu, loc := 0, writeVal := 1 },
    { eid := 3, th := t0, poIdx := 2, space := .global, proxy := .generic, op := .fenceSc, ord := .sc, scope := .gpu, loc := 99 },
    { eid := 4, th := t0, poIdx := 3, space := .global, proxy := .generic, op := .read, ord := .weak, scope := .gpu, loc := 1, readVal := 0 },
    { eid := 5, th := t1, poIdx := 1, space := .global, proxy := .generic, op := .write, ord := .weak, scope := .gpu, loc := 1, writeVal := 1 },
    { eid := 6, th := t1, poIdx := 2, space := .global, proxy := .generic, op := .fenceSc, ord := .sc, scope := .gpu, loc := 99 },
    { eid := 7, th := t1, poIdx := 3, space := .global, proxy := .generic, op := .read, ord := .weak, scope := .gpu, loc := 0, readVal := 0 }
  ]
  rf := [(1, 4), (0, 7)]
  co := [(0, 2), (1, 5)]
  scOrder := [(3, 6)]
}

theorem cert_sb_fence_sc_forbids_zero_zero :
    consistent ptx94Profile execSbFenceScZeroZero = false := by
  decide

/-- Canonical MP with GPU-scope `st.release.gpu` + `ld.acquire.gpu` attempting
    to read stale `x = 0`: FORBIDDEN (`consistent = false`) by `hb_loc ∪ fr`. -/
def execMpGpuStaleZero : Execution := {
  events := [
    { eid := 0, th := t0, poIdx := 0, space := .global, proxy := .generic, op := .initWrite, ord := .weak, scope := .sys, loc := 0, writeVal := 0 },
    { eid := 1, th := t0, poIdx := 0, space := .global, proxy := .generic, op := .initWrite, ord := .weak, scope := .sys, loc := 1, writeVal := 0 },
    { eid := 2, th := t0, poIdx := 1, space := .global, proxy := .generic, op := .write, ord := .weak, scope := .gpu, loc := 0, writeVal := 42 },
    { eid := 3, th := t0, poIdx := 2, space := .global, proxy := .generic, op := .write, ord := .release, scope := .gpu, loc := 1, writeVal := 1 },
    { eid := 4, th := t1, poIdx := 1, space := .global, proxy := .generic, op := .read, ord := .acquire, scope := .gpu, loc := 1, readVal := 1 },
    { eid := 5, th := t1, poIdx := 2, space := .global, proxy := .generic, op := .read, ord := .weak, scope := .gpu, loc := 0, readVal := 0 }
  ]
  rf := [(3, 4), (0, 5)]
  co := [(0, 2), (1, 3)]
}

theorem cert_mp_gpu_forbids_stale_zero :
    consistent ptx94Profile execMpGpuStaleZero = false := by
  decide

private def t2 : ThreadId := { dev := 0, cluster := 0, block := 2, tid := 0 }
private def t3 : ThreadId := { dev := 0, cluster := 0, block := 3, tid := 0 }

/-- Canonical IRIW with weak accesses + `fence.sc.gpu` on readers (NVLitmus `doc/fencesc.md`):
    because PTX 9.4 is non-multi-copy-atomic (`strictMultiCopyAtomic = false`),
    the `(1, 0, 1, 0)` observation is PERMITTED (`consistent = true`)! -/
def execIriwWeakFenceSc : Execution := {
  events := [
    { eid := 0, th := t0, poIdx := 0, space := .global, proxy := .generic, op := .initWrite, ord := .weak, scope := .sys, loc := 0, writeVal := 0 },
    { eid := 1, th := t0, poIdx := 0, space := .global, proxy := .generic, op := .initWrite, ord := .weak, scope := .sys, loc := 1, writeVal := 0 },
    { eid := 2, th := t0, poIdx := 1, space := .global, proxy := .generic, op := .write, ord := .weak, scope := .gpu, loc := 0, writeVal := 1 },
    { eid := 3, th := t1, poIdx := 1, space := .global, proxy := .generic, op := .write, ord := .weak, scope := .gpu, loc := 1, writeVal := 1 },
    { eid := 4, th := t2, poIdx := 1, space := .global, proxy := .generic, op := .read, ord := .weak, scope := .gpu, loc := 0, readVal := 1 },
    { eid := 5, th := t2, poIdx := 2, space := .global, proxy := .generic, op := .fenceSc, ord := .sc, scope := .gpu, loc := 99 },
    { eid := 6, th := t2, poIdx := 3, space := .global, proxy := .generic, op := .read, ord := .weak, scope := .gpu, loc := 1, readVal := 0 },
    { eid := 7, th := t3, poIdx := 1, space := .global, proxy := .generic, op := .read, ord := .weak, scope := .gpu, loc := 1, readVal := 1 },
    { eid := 8, th := t3, poIdx := 2, space := .global, proxy := .generic, op := .fenceSc, ord := .sc, scope := .gpu, loc := 99 },
    { eid := 9, th := t3, poIdx := 3, space := .global, proxy := .generic, op := .read, ord := .weak, scope := .gpu, loc := 0, readVal := 0 }
  ]
  rf := [(2, 4), (1, 6), (3, 7), (0, 9)]
  co := [(0, 2), (1, 3)]
  scOrder := [(5, 8)]
}

theorem cert_iriw_weak_fencesc_permitted :
    consistent ptx94Profile execIriwWeakFenceSc = true := by
  decide

/-! ### Ascend 910C DaVinci Cube-Vector (1:2 MIX) Workspace Handoff Certificates -/

private def aicCore0 : ThreadId := { dev := 0, cluster := 0, block := 0, tid := 0 }
private def aivCore0 : ThreadId := { dev := 0, cluster := 0, block := 1, tid := 0 }

/-- Ascend 910C 1:2 MIX Cube→Vector GM workspace handoff with matched
    `CrossCoreSetFlag` (`.release` GPU-scope on flag `loc=1`) + `CrossCoreWaitFlag`
    (`.acquire` GPU-scope on flag `loc=1`): reading updated workspace `loc=0` (`42`)
    is consistent and race-free under `ascend910cProfile`. -/
def execAscendCubeVecSafe : Execution := {
  events := [
    { eid := 0, th := aicCore0, poIdx := 0, space := .global, proxy := .pipe, op := .initWrite, ord := .weak, scope := .sys, loc := 0, writeVal := 0 },
    { eid := 1, th := aicCore0, poIdx := 0, space := .global, proxy := .pipe, op := .initWrite, ord := .weak, scope := .sys, loc := 1, writeVal := 0 },
    { eid := 2, th := aicCore0, poIdx := 1, space := .global, proxy := .pipe, op := .write, ord := .weak, scope := .gpu, loc := 0, writeVal := 42 },
    { eid := 3, th := aicCore0, poIdx := 2, space := .global, proxy := .pipe, op := .write, ord := .release, scope := .gpu, loc := 1, writeVal := 1 },
    { eid := 4, th := aivCore0, poIdx := 1, space := .global, proxy := .pipe, op := .read, ord := .acquire, scope := .gpu, loc := 1, readVal := 1 },
    { eid := 5, th := aivCore0, poIdx := 2, space := .global, proxy := .pipe, op := .read, ord := .weak, scope := .gpu, loc := 0, readVal := 42 }
  ]
  rf := [(3, 4), (2, 5)]
  co := [(0, 2), (1, 3)]
}

theorem cert_ascend_cube_vec_safe :
    consistent ascend910cProfile execAscendCubeVecSafe = true ∧
    hasDataRace ascend910cProfile execAscendCubeVecSafe = false := by
  decide

/-- Ascend 910C Cube→Vector workspace handoff where the AIV core forgets
    `CrossCoreWaitFlag` (or waits on a mismatched flag ID `loc=2` instead of `loc=1`):
    reading stale workspace `0` is consistent AND witnesses a non-benign data race
    between AIC FixPipe store (`eid=2`) and AIV MTE2 load (`eid=5`). -/
def execAscendCubeVecMissingWaitRacy : Execution := {
  events := [
    { eid := 0, th := aicCore0, poIdx := 0, space := .global, proxy := .pipe, op := .initWrite, ord := .weak, scope := .sys, loc := 0, writeVal := 0 },
    { eid := 1, th := aicCore0, poIdx := 0, space := .global, proxy := .pipe, op := .initWrite, ord := .weak, scope := .sys, loc := 1, writeVal := 0 },
    { eid := 2, th := aicCore0, poIdx := 1, space := .global, proxy := .pipe, op := .write, ord := .weak, scope := .gpu, loc := 0, writeVal := 42 },
    { eid := 3, th := aicCore0, poIdx := 2, space := .global, proxy := .pipe, op := .write, ord := .release, scope := .gpu, loc := 1, writeVal := 1 },
    { eid := 4, th := aivCore0, poIdx := 1, space := .global, proxy := .pipe, op := .read, ord := .weak, scope := .gpu, loc := 0, readVal := 0 }
  ]
  rf := [(0, 4)]
  co := [(0, 2), (1, 3)]
}

theorem cert_ascend_cube_vec_missing_wait_racy :
    consistent ascend910cProfile execAscendCubeVecMissingWaitRacy = true ∧
    hasDataRace ascend910cProfile execAscendCubeVecMissingWaitRacy = true := by
  decide

/-- Ascend 910C Cube→Vector workspace handoff WITH matched `CrossCoreSetFlag` +
    `CrossCoreWaitFlag` attempting to read stale workspace `0`: FORBIDDEN (`consistent = false`). -/
def execAscendCubeVecStaleForbidden : Execution := {
  events := [
    { eid := 0, th := aicCore0, poIdx := 0, space := .global, proxy := .pipe, op := .initWrite, ord := .weak, scope := .sys, loc := 0, writeVal := 0 },
    { eid := 1, th := aicCore0, poIdx := 0, space := .global, proxy := .pipe, op := .initWrite, ord := .weak, scope := .sys, loc := 1, writeVal := 0 },
    { eid := 2, th := aicCore0, poIdx := 1, space := .global, proxy := .pipe, op := .write, ord := .weak, scope := .gpu, loc := 0, writeVal := 42 },
    { eid := 3, th := aicCore0, poIdx := 2, space := .global, proxy := .pipe, op := .write, ord := .release, scope := .gpu, loc := 1, writeVal := 1 },
    { eid := 4, th := aivCore0, poIdx := 1, space := .global, proxy := .pipe, op := .read, ord := .acquire, scope := .gpu, loc := 1, readVal := 1 },
    { eid := 5, th := aivCore0, poIdx := 2, space := .global, proxy := .pipe, op := .read, ord := .weak, scope := .gpu, loc := 0, readVal := 0 }
  ]
  rf := [(3, 4), (0, 5)]
  co := [(0, 2), (1, 3)]
}

theorem cert_ascend_cube_vec_stale_forbidden :
    consistent ascend910cProfile execAscendCubeVecStaleForbidden = false := by
  decide

end VerInf.Backend.Generic.AxiomaticMemoryModel
