import CasperLean.Blocks.DelayTreeResolvedOperations

/-!
# Source-ordered resolved construction of `delay_tree`

This lower layer accepts a resolved cache bit and models three range gates, block
reuse, ordered line requests, and cleanup. Numeric expression and name results
are supplied by `Plan`; none is required to describe a tree. Repeated names,
missing names, retained old blocks, empty loops, and cycles are all admitted.
The operational specification below uses structural connection admission and
ordered rejection predicates, rather than assuming the constructor's result.
-/
namespace Casper.Blocks.DelayTree.Resolved
open Casper.HW

inductive EarlyError
  | fanoutBelowOne
  | branchingBelowTwo
  | branchingExceedsFanout
  deriving DecidableEq, Repr

inductive SourcePhase
  | root
  | branch
  | terminal
  | cleanup
  deriving DecidableEq, Repr

/-- Indices are zero-based within the indicated source phase. The numeric
arguments supplied to `Plan.destination` are the source's one-based indices. -/
structure Request where
  phase : SourcePhase
  index : ℕ
  src : Node
  dst : Node
  deriving DecidableEq, Repr

structure Failure where
  phase : SourcePhase
  requestIndex : ℕ
  error : OperationError
  graph : Netlist Node

inductive Outcome
  | cached (graph : Netlist Node)
  | earlyRejected (error : EarlyError) (graph : Netlist Node)
  | constructed (graph : Netlist Node)
  | constructionFailed (failure : Failure)

def Outcome.graph : Outcome → Netlist Node
  | .cached nl | .earlyRejected _ nl | .constructed nl => nl
  | .constructionFailed f => f.graph

def terminalNode (t : Terminal) : Node :=
  if t.output then .output t.row else .terminator t.row

def terminalPrim (t : Terminal) : Prim :=
  if t.output then .outport t.port else .sink "built-in/terminator" []

/-- Source lines 62--95: input, column-major registers, then terminals. -/
def creations (p : Plan) : List (Node × Prim) :=
  [(.input, .inport 1)] ++
  p.columns.flatMap (fun c => c.rows.map fun r => (.reg c.key r, .delay 1 true)) ++
  p.terminals.map (fun t => (terminalNode t, terminalPrim t))

def insertAll (nl : Netlist Node) (bs : List (Node × Prim)) : Netlist Node :=
  bs.foldl (fun graph b => upsert graph b.1 b.2) nl

/-- Source lines 103--112, in column / row / group order. Names may alias;
the next column key need not be distinct from the current column key. -/
def branchEdges (p : Plan) : ℕ → List Column → List (Node × Node)
  | _, [] => []
  | _, [_] => []
  | ci, c :: next :: rest =>
      (c.rows.zipIdx 1).flatMap (fun ri =>
        (List.range p.groups).map fun g =>
          (.reg c.key ri.1, .reg next.key (p.destination ci ri.2 (g+1)))) ++
        branchEdges p (ci+1) (next :: rest)

def tagRequests (phase : SourcePhase) (es : List (Node × Node)) : List Request :=
  es.zipIdx.map fun ei => ⟨phase, ei.2, ei.1.1, ei.1.2⟩

/-- The fixed root request precedes every branch request, and all branch
requests precede the terminal requests, exactly as in source lines 101--122. -/
def requests (p : Plan) : List Request :=
  [⟨.root, 0, .input, .reg "1" "1"⟩] ++
  tagRequests .branch (branchEdges p 1 p.columns) ++
  tagRequests .terminal (p.terminals.map fun t =>
    (.reg p.finalColumn t.row, terminalNode t))

def requestFailure (q : Request) (e : OperationError) (nl : Netlist Node) : Failure :=
  ⟨q.phase, q.index, e, nl⟩

/-- Stop on the first failed request and retain its exact pre-request graph. -/
def runRequests (nl : Netlist Node) : List Request → Except Failure (Netlist Node)
  | [] => .ok nl
  | q :: qs =>
      match connect nl q.src q.dst with
      | .error e => .error (requestFailure q e nl)
      | .ok next => runRequests next qs

def finish (p : Plan) (nl : Netlist Node) : Outcome :=
  match cleanup nl p.cleanupOrder with
  | .ok next => .constructed next
  | .error e => .constructionFailed ⟨.cleanup, 0, e, nl⟩

/-- Failed construction retains completed mutations. Only successful wiring
reaches the source's final `clean_blocks` call, represented by `Netlist.clean`. -/
def construct (old : Netlist Node) (p : Plan) : Outcome :=
  let prepared := insertAll (clearLines old) (creations p)
  match runRequests prepared (requests p) with
  | .error f => .constructionFailed f
  | .ok wired => finish p wired

/-- Source `same_state` returns before validation; rejected validation leaves
the old graph intact. The three tests have the source's exact priority. -/
def initializeResolved (cacheHit : Bool) (params : Params) (old : Netlist Node) (p : Plan) : Outcome :=
  if cacheHit then .cached old
  else if params.fanout < 1 then .earlyRejected .fanoutBelowOne old
  else if params.bfac < 2 then .earlyRejected .branchingBelowTwo old
  else if params.fanout < params.bfac then .earlyRejected .branchingExceedsFanout old
  else construct old p

/-- A declarative sequence of the source's block-reuse operations. -/
inductive Insertions : List (Node × Prim) → Netlist Node → Netlist Node → Prop
  | nil (nl) : Insertions [] nl nl
  | cons (b bs nl next) (tail : Insertions bs (upsert nl b.1 b.2) next) :
      Insertions (b :: bs) nl next

/-- Independent connection trace: successful requests require all admission
checks and append one wire; the first ordered rejection halts the trace. -/
inductive Connections : List Request → Netlist Node → Except Failure (Netlist Node) → Prop
  | nil (nl) : Connections [] nl (.ok nl)
  | accepted (q qs nl result) (h : Connectable nl q.src q.dst)
      (tail : Connections qs (appendWire nl q.src q.dst) result) :
      Connections (q :: qs) nl result
  | rejected (q qs nl e) (h : ConnectionFailure nl q.src q.dst e) :
      Connections (q :: qs) nl (.error (requestFailure q e nl))

/-- Independent cleanup specification: explicit enumerations must be
permutations of the present names; successful cleanup uses the actual core
operation. Invalid enumeration leaves the wired partial graph intact. -/
inductive Finishing (p : Plan) : Netlist Node → Outcome → Prop
  | default (nl) (h : p.cleanupOrder = none) :
      Finishing p nl (.constructed nl.clean)
  | enumerated (nl ns) (h : p.cleanupOrder = some ns)
      (hp : ns.Perm (nl.blocks.map Prod.fst)) :
      Finishing p nl (.constructed ({nl with blocks := reorderBlocks nl ns}).clean)
  | invalid (nl ns) (h : p.cleanupOrder = some ns)
      (hp : ¬ ns.Perm (nl.blocks.map Prod.fst)) :
      Finishing p nl (.constructionFailed ⟨.cleanup, 0, .invalidCleanupOrder, nl⟩)

inductive Construction (old : Netlist Node) (p : Plan) : Outcome → Prop
  | connected (prepared wired result)
      (drawn : Insertions (creations p) (clearLines old) prepared)
      (lines : Connections (requests p) prepared (.ok wired))
      (cleaned : Finishing p wired result) : Construction old p result
  | failed (prepared f)
      (drawn : Insertions (creations p) (clearLines old) prepared)
      (lines : Connections (requests p) prepared (.error f)) :
      Construction old p (.constructionFailed f)

/-- Exhaustive classification at the resolved plan layer. Its rules do not invoke
`initializeResolved`, `construct`, `runRequests`, `connect`, or `cleanup`. -/
inductive Initialization (cacheHit : Bool) (params : Params) (old : Netlist Node)
    (p : Plan) : Outcome → Prop
  | cached (hc : cacheHit = true) : Initialization cacheHit params old p (.cached old)
  | fanout (hc : cacheHit = false) (hf : params.fanout < 1) :
      Initialization cacheHit params old p (.earlyRejected .fanoutBelowOne old)
  | branching (hc : cacheHit = false) (hf : 1 ≤ params.fanout) (hb : params.bfac < 2) :
      Initialization cacheHit params old p (.earlyRejected .branchingBelowTwo old)
  | exceeds (hc : cacheHit = false) (hf : 1 ≤ params.fanout) (hb : 2 ≤ params.bfac)
      (he : params.fanout < params.bfac) :
      Initialization cacheHit params old p (.earlyRejected .branchingExceedsFanout old)
  | draw (result) (hc : cacheHit = false) (hf : 1 ≤ params.fanout)
      (hb : 2 ≤ params.bfac) (he : params.bfac ≤ params.fanout)
      (hd : Construction old p result) : Initialization cacheHit params old p result

theorem insertions_exact (bs : List (Node × Prim)) (nl next : Netlist Node) :
    Insertions bs nl next ↔ insertAll nl bs = next := by
  constructor
  · intro h
    induction h with
    | nil => rfl
    | cons b bs nl next _ ih => exact ih
  · induction bs generalizing nl with
    | nil => intro h; cases h; exact .nil nl
    | cons b bs ih =>
      intro h
      exact .cons b bs nl next (ih (upsert nl b.1 b.2) h)

theorem connections_exact (qs : List Request) (nl : Netlist Node)
    (result : Except Failure (Netlist Node)) :
    Connections qs nl result ↔ runRequests nl qs = result := by
  constructor
  · intro h
    induction h with
    | nil => rfl
    | accepted q qs nl result h _ ih =>
      have hc := (connect_ok_iff nl (appendWire nl q.src q.dst) q.src q.dst).mpr ⟨h,rfl⟩
      simpa [runRequests, hc] using ih
    | rejected q qs nl e h =>
      simp [runRequests, (connect_error_iff nl q.src q.dst e).mpr h]
  · induction qs generalizing nl with
    | nil => intro h; cases h; exact .nil nl
    | cons q qs ih =>
      intro h
      cases hc : connect nl q.src q.dst with
      | error e =>
        have he : Except.error (requestFailure q e nl) = result := by simpa [runRequests, hc] using h
        rw [← he]
        exact .rejected q qs nl e ((connect_error_iff nl q.src q.dst e).mp hc)
      | ok next =>
        rcases (connect_ok_iff nl next q.src q.dst).mp hc with ⟨ha,rfl⟩
        exact .accepted q qs nl result ha (ih _ (by simpa [runRequests, hc] using h))

/-- A failed run has an accepted prefix, one ordered rejection, and an
unexecuted suffix. The reported graph is exactly the graph after that prefix. -/
theorem connections_first_failure (qs : List Request) (nl : Netlist Node) (f : Failure)
    (h : Connections qs nl (.error f)) :
    ∃ before q after atFailure e,
      qs = before ++ q :: after ∧ Connections before nl (.ok atFailure) ∧
      ConnectionFailure atFailure q.src q.dst e ∧ f = requestFailure q e atFailure := by
  induction qs generalizing nl with
  | nil => cases h
  | cons q qs ih =>
    cases h with
    | rejected _ _ _ e hr =>
      exact ⟨[], q, qs, nl, e, rfl, .nil nl, hr, rfl⟩
    | accepted _ _ _ _ ha ht =>
      rcases ih _ ht with ⟨before, bad, after, atFailure, e, hqs, hp, hr, hf⟩
      refine ⟨q :: before, bad, after, atFailure, e, ?_, ?_, hr, hf⟩
      · simp [hqs]
      · exact .accepted q before nl (.ok atFailure) ha hp

theorem runRequests_first_failure (qs : List Request) (nl : Netlist Node) (f : Failure)
    (h : runRequests nl qs = .error f) :
    ∃ before q after atFailure e,
      qs = before ++ q :: after ∧ Connections before nl (.ok atFailure) ∧
      ConnectionFailure atFailure q.src q.dst e ∧ f = requestFailure q e atFailure :=
  connections_first_failure qs nl f ((connections_exact qs nl (.error f)).mpr h)

theorem finishing_exact (p : Plan) (nl : Netlist Node) (result : Outcome) :
    Finishing p nl result ↔ finish p nl = result := by
  constructor
  · intro h
    cases h with
    | default h => simp [finish, cleanup, h]
    | enumerated ns h hp => simp [finish, cleanup, h, reorder, hp, Except.map]
    | invalid ns h hp => simp [finish, cleanup, h, reorder, hp, Except.map]
  · intro h
    subst result
    cases ho : p.cleanupOrder with
    | none => simpa [finish, cleanup, ho] using (Finishing.default nl ho)
    | some ns =>
      by_cases hp : ns.Perm (nl.blocks.map Prod.fst)
      · simpa [finish, cleanup, ho, reorder, hp, Except.map] using (Finishing.enumerated nl ns ho hp)
      · simpa [finish, cleanup, ho, reorder, hp, Except.map] using (Finishing.invalid nl ns ho hp)

theorem construction_exact (old : Netlist Node) (p : Plan) (result : Outcome) :
    Construction old p result ↔ construct old p = result := by
  constructor
  · intro h
    cases h with
    | connected prepared wired result hd hl hf =>
      have hd := (insertions_exact _ _ _).mp hd
      have hl := (connections_exact _ _ _).mp hl
      have hf := (finishing_exact _ _ _).mp hf
      simp [construct, hd, hl, hf]
    | failed prepared f hd hl =>
      have hd := (insertions_exact _ _ _).mp hd
      have hl := (connections_exact _ _ _).mp hl
      simp [construct, hd, hl]
  · intro h
    subst result
    have hd := (insertions_exact (creations p) (clearLines old) _).mpr rfl
    cases hl : runRequests (insertAll (clearLines old) (creations p)) (requests p) with
    | error f =>
      simpa [construct, hl] using
        (Construction.failed _ f hd ((connections_exact _ _ _).mpr hl))
    | ok wired =>
      simpa [construct, hl] using
        (Construction.connected _ wired (finish p wired) hd
          ((connections_exact _ _ _).mpr hl) ((finishing_exact _ _ _).mpr rfl))

theorem initialization_exact (cacheHit : Bool) (params : Params) (old : Netlist Node)
    (p : Plan) (result : Outcome) :
    Initialization cacheHit params old p result ↔ initializeResolved cacheHit params old p = result := by
  constructor
  · intro h
    cases h with
    | cached hc => simp [initializeResolved, hc]
    | fanout hc hf => simp [initializeResolved, hc, hf]
    | branching hc hf hb => simp [initializeResolved, hc, not_lt.mpr hf, hb]
    | exceeds hc hf hb he => simp [initializeResolved, hc, not_lt.mpr hf, not_lt.mpr hb, he]
    | draw result hc hf hb he hd =>
      simp [initializeResolved, hc, not_lt.mpr hf, not_lt.mpr hb, not_lt.mpr he,
        (construction_exact old p result).mp hd]
  · intro h
    subst result
    cases hc : cacheHit with
    | true => simpa [initializeResolved, hc] using (Initialization.cached (params:=params) (old:=old) (p:=p) hc)
    | false =>
      by_cases hf : params.fanout < 1
      · simpa [initializeResolved, hc, hf] using (Initialization.fanout (p:=p) (old:=old) hc hf)
      · by_cases hb : params.bfac < 2
        · simpa [initializeResolved, hc, hf, hb] using
            (Initialization.branching (p:=p) (old:=old) hc (le_of_not_gt hf) hb)
        · by_cases he : params.fanout < params.bfac
          · simpa [initializeResolved, hc, hf, hb, he] using
              (Initialization.exceeds (p:=p) (old:=old) hc (le_of_not_gt hf) (le_of_not_gt hb) he)
          · simpa [initializeResolved, hc, hf, hb, he] using
              (Initialization.draw (construct old p) hc (le_of_not_gt hf) (le_of_not_gt hb)
                (le_of_not_gt he) ((construction_exact old p _).mpr rfl))

theorem terminal_fits (t : Terminal) : Fits (terminalNode t) (terminalPrim t) := by
  cases t with
  | mk row output port => cases output <;> simp [terminalNode, terminalPrim, Fits]

theorem creations_fit (p : Plan) (n : Node) (prim : Prim)
    (h : (n,prim) ∈ creations p) : Fits n prim := by
  simp only [creations, List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_map] at h
  rcases h with (h | h) | h
  · cases h; rfl
  · rcases h with ⟨c,_,r,_,h⟩
    cases h
    exact ⟨true,rfl⟩
  · rcases h with ⟨t,_,h⟩
    cases h
    exact terminal_fits t

theorem insertAll_wellFormed (bs : List (Node × Prim)) (nl : Netlist Node)
    (h : WellFormed nl) (hb : ∀ n prim, (n,prim) ∈ bs → Fits n prim) :
    WellFormed (insertAll nl bs) := by
  induction bs generalizing nl with
  | nil => exact h
  | cons b bs ih =>
    apply ih (upsert nl b.1 b.2)
    · exact upsert_wellFormed nl b.1 b.2 h (hb _ _ (by simp))
    · intro n prim hm
      exact hb n prim (by simp [hm])

theorem runRequests_wellFormed (qs : List Request) (nl : Netlist Node) (h : WellFormed nl) :
    match runRequests nl qs with
    | .ok next => WellFormed next
    | .error f => WellFormed f.graph := by
  induction qs generalizing nl with
  | nil => exact h
  | cons q qs ih =>
    cases hc : connect nl q.src q.dst with
    | error e => simpa [runRequests, hc, requestFailure] using h
    | ok next =>
      simpa [runRequests, hc] using ih next (connect_wellFormed nl next q.src q.dst h hc)

theorem finish_wellFormed (p : Plan) (nl : Netlist Node) (h : WellFormed nl) :
    WellFormed (finish p nl).graph := by
  cases hc : cleanup nl p.cleanupOrder with
  | error e => simpa [finish, hc, Outcome.graph] using h
  | ok next =>
    simpa [finish, hc, Outcome.graph] using cleanup_wellFormed nl next p.cleanupOrder h hc

theorem construct_wellFormed (old : Netlist Node) (p : Plan) (h : WellFormed old) :
    WellFormed (construct old p).graph := by
  have hp := insertAll_wellFormed (creations p) (clearLines old)
    (clearLines_wellFormed old h) (creations_fit p)
  have hr := runRequests_wellFormed (requests p) _ hp
  cases he : runRequests (insertAll (clearLines old) (creations p)) (requests p) with
  | error f => simpa [construct, he, Outcome.graph] using (show WellFormed f.graph by simpa [he] using hr)
  | ok wired =>
    simpa [construct, he] using finish_wellFormed p wired (by simpa [he] using hr)

/-- Every returned graph, including cached, early rejected, and partial failure
graphs, preserves the structural family invariant. No condition is imposed on
the plan, enable history, input values, topology, aliases, or output behavior. -/
theorem initialize_wellFormed (cacheHit : Bool) (params : Params) (old : Netlist Node)
    (p : Plan) (h : WellFormed old) : WellFormed (initializeResolved cacheHit params old p).graph := by
  unfold initializeResolved
  split_ifs <;> first | exact h | exact construct_wellFormed old p h

theorem insertAll_keys_nodup (bs : List (Node × Prim)) (nl : Netlist Node)
    (h : (nl.blocks.map Prod.fst).Nodup) :
    ((insertAll nl bs).blocks.map Prod.fst).Nodup := by
  induction bs generalizing nl with
  | nil => exact h
  | cons b bs ih => exact ih (upsert nl b.1 b.2) (upsert_keys_nodup nl b.1 b.2 h)

theorem runRequests_keys_nodup (qs : List Request) (nl : Netlist Node)
    (h : (nl.blocks.map Prod.fst).Nodup) :
    match runRequests nl qs with
    | .ok next => (next.blocks.map Prod.fst).Nodup
    | .error f => (f.graph.blocks.map Prod.fst).Nodup := by
  induction qs generalizing nl with
  | nil => exact h
  | cons q qs ih =>
    cases hc : connect nl q.src q.dst with
    | error e => simpa [runRequests, hc, requestFailure] using h
    | ok next =>
      simpa [runRequests, hc] using ih next (connect_keys_nodup nl next q.src q.dst h hc)

theorem finish_keys_nodup (p : Plan) (nl : Netlist Node)
    (h : (nl.blocks.map Prod.fst).Nodup) :
    ((finish p nl).graph.blocks.map Prod.fst).Nodup := by
  cases hc : cleanup nl p.cleanupOrder with
  | error e => simpa [finish, hc, Outcome.graph] using h
  | ok next =>
    simpa [finish, hc, Outcome.graph] using cleanup_keys_nodup nl next p.cleanupOrder h hc

theorem construct_keys_nodup (old : Netlist Node) (p : Plan)
    (h : (old.blocks.map Prod.fst).Nodup) :
    ((construct old p).graph.blocks.map Prod.fst).Nodup := by
  have hp := insertAll_keys_nodup (creations p) (clearLines old) (clearLines_keys_nodup old h)
  have hr := runRequests_keys_nodup (requests p) _ hp
  cases he : runRequests (insertAll (clearLines old) (creations p)) (requests p) with
  | error f =>
    simpa [construct, he, Outcome.graph] using
      (show (f.graph.blocks.map Prod.fst).Nodup by simpa [he] using hr)
  | ok wired =>
    simpa [construct, he] using finish_keys_nodup p wired (by simpa [he] using hr)

/-- Reusing or aliasing a requested name never creates a second actual block
identity when the old graph has unique identities. Empty construction starts
satisfy this structural premise by `empty_keys_nodup`. -/
theorem initialize_keys_nodup (cacheHit : Bool) (params : Params) (old : Netlist Node)
    (p : Plan) (h : (old.blocks.map Prod.fst).Nodup) :
    ((initializeResolved cacheHit params old p).graph.blocks.map Prod.fst).Nodup := by
  unfold initializeResolved
  split_ifs <;> first | exact h | exact construct_keys_nodup old p h

theorem cached_before_validation (params : Params) (old : Netlist Node) (p : Plan) :
    initializeResolved true params old p = .cached old := by simp [initializeResolved]

end Casper.Blocks.DelayTree.Resolved
