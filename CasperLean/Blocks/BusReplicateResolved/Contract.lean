import CasperLean.Blocks.BusReplicateResolved.Config
import CasperLean.Blocks.BusReplicateResolved.Semantics
import CasperLean.Blocks.BusReplicateResolved.History
import CasperLean.Core.Ports
import CasperLean.Core.NetlistPorts

namespace Casper.Blocks.BusReplicateResolved
open Casper.HW

theorem active_structure (c : Config) (p : P) (hc : classify c = .active p) :
    ∃ nl, «initialize» c = .ok nl ∧
      (if p.latency = 0 then nl = busReplicateShallowDrawing (toLegacy p)
       else nl = busReplicateTreeDrawing p) := by
  have hp := active_parameters c p hc
  rw [active_generate c p hc]
  by_cases hl : p.latency = 0
  · refine ⟨busReplicateShallowDrawing (toLegacy p),?_,by simp [hl]⟩
    rw [generate_shallow_toLegacy p (by omega)]
    exact Casper.Blocks.busReplicate_shallow_eq (toLegacy p) hp.2.1 (by simp [toLegacy,hl])
  · refine ⟨busReplicateTreeDrawing p,?_,by simp [hl]⟩
    exact busReplicate_tree_eq p (usable_tree p hp.2.1 hp.2.2 (by omega))

theorem active_sem_spec (c : Config) (p : P) (hc : classify c = .active p)
    (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel («initialize» c) ins T = outputSpec p ins T := by
  have hp := active_parameters c p hc
  rw [active_generate c p hc]
  by_cases hl : p.latency = 0
  · exact zero_sem_spec p hp.2.1 hl fuel T ins
  · exact tree_sem_spec p (usable_tree p hp.2.1 hp.2.2 (by omega)) fuel T ins

/-- Public runner theorem: all internal topology, scheduling, and child
obligations are discharged by configuration classification and the proof suite. -/
theorem active_run_spec (c : Config) (p : P) (hc : classify c = .active p)
    (nl : Netlist BR) (hg : «initialize» c = .ok nl)
    (T : ℕ) (ins : Array (Array (Option TV))) :
    nl.run ins T = outputSpec p ins T := by
  have h := active_sem_spec c p hc 0 T ins
  rw [hg] at h
  exact h

/-- Complete configuration and executable behavior contract. Every Config is
classified, including empty/zero, signed negative replication, nonpositive
latency, and unused/zero fanout boundaries. No desired-output hypothesis occurs. -/
theorem initialize_complete (c : Config) (fuel T : ℕ)
    (ins : Array (Array (Option TV))) :
    match classify c with
    | .empty => «initialize» c = .ok emptyDrawing ∧
        emptyDrawing.blocks = [] ∧ emptyDrawing.wires = [] ∧
        Netlist.sem fuel («initialize» c) ins T = #[]
    | .rejected error => «initialize» c = .error error.message ∧
        Netlist.sem fuel («initialize» c) ins T = #[]
    | .active p => 0 < p.replication ∧
        (∃ nl, «initialize» c = .ok nl ∧ nl.run ins T = outputSpec p ins T) ∧
        Netlist.sem fuel («initialize» c) ins T = outputSpec p ins T := by
  cases hc : classify c with
  | empty =>
      have hg : «initialize» c = .ok emptyDrawing := by simp [«initialize»,hc]
      refine ⟨hg,rfl,rfl,?_⟩
      rw [hg]
      exact empty_run ins T
  | rejected error =>
      have hg := rejected_error c error hc
      exact ⟨hg,by simp [hg,Netlist.sem]⟩
  | active p =>
      obtain ⟨nl,hg,_⟩ := active_structure c p hc
      exact ⟨(active_parameters c p hc).2.1,
        ⟨nl,hg,active_run_spec c p hc nl hg T ins⟩,active_sem_spec c p hc fuel T ins⟩

theorem active_data (c : Config) (p : P) (hc : classify c = .active p)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (ht : t ≤ T) :
    inputSample (Netlist.sem fuel («initialize» c) ins T) 0 t =
      dataSpec p.replication p.latency (inputSample ins 0) t := by
  rw [active_sem_spec c p hc fuel T ins]
  cases hm : p.misc <;> simp [inputSample,outputSpec,hm,«prefix»,show t < T+1 by omega]

theorem active_misc (c : Config) (p : P) (hc : classify c = .active p)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (ht : t ≤ T) :
    inputSample (Netlist.sem fuel («initialize» c) ins T) 1 t =
      if p.misc then miscSpec p.latency (inputSample ins 1) t else none := by
  rw [active_sem_spec c p hc fuel T ins]
  cases hm : p.misc <;> simp [inputSample,outputSpec,hm,«prefix»,show t < T+1 by omega]

theorem active_output_shape (c : Config) (p : P) (hc : classify c = .active p)
    (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    (Netlist.sem fuel («initialize» c) ins T).size = (if p.misc then 2 else 1) ∧
    ∀ q < (Netlist.sem fuel («initialize» c) ins T).size,
      ((Netlist.sem fuel («initialize» c) ins T)[q]!).size = T+1 := by
  rw [active_sem_spec c p hc fuel T ins]
  constructor
  · cases hm : p.misc <;> simp [outputSpec,hm]
  · intro q hq
    cases hm : p.misc
    · have hq0 : q = 0 := by
        have : q < 1 := by simpa [outputSpec,hm] using hq
        omega
      subst q
      simp [outputSpec,hm,«prefix»]
    · have hq2 : q < 2 := by simpa [outputSpec,hm] using hq
      interval_cases q <;> simp [outputSpec,hm,«prefix»]

/-- Exact delivery and word interpretation from input-side service only.
The condition is presence across the required data history window, not output
presence, a scheduling hypothesis, or a child correctness assumption. -/
theorem active_delivery (c : Config) (p : P) (hc : classify c = .active p)
    (fuel T event : ℕ) (ins : Array (Array (Option TV))) (v : TV)
    (ht : event+p.latency ≤ T)
    (hs : PresentWindow p.latency (inputSample ins 0) (event+p.latency))
    (hv : inputSample ins 0 event = some v) :
    inputSample (Netlist.sem fuel («initialize» c) ins T) 0 (event+p.latency) =
      some (packedWord p.replication v) := by
  rw [active_data c p hc fuel T (event+p.latency) ins ht]
  unfold dataSpec
  rw [chainSample_after_fill p.latency (inputSample ins 0) (event+p.latency) (by omega) hs]
  simp [hv,packedSample]

theorem active_numeric_delivery (c : Config) (p : P) (hc : classify c = .active p)
    (fuel T event : ℕ) (ins : Array (Array (Option TV))) (v : TV)
    (ht : event+p.latency ≤ T)
    (hs : PresentWindow p.latency (inputSample ins 0) (event+p.latency))
    (hv : inputSample ins 0 event = some v) (hfit : Fitted v) :
    ∃ out, inputSample (Netlist.sem fuel («initialize» c) ins T) 0 (event+p.latency) = some out ∧
      WordContract p.replication v out :=
  ⟨packedWord p.replication v,active_delivery c p hc fuel T event ins v ht hs hv,
    packedWord_contract p.replication v hfit⟩

/-- The optional sideband is delivered by the actual runner when its source
and delivery endpoints are present. Intermediate sideband holes are allowed. -/
theorem active_misc_delivery (c : Config) (p : P) (hc : classify c = .active p)
    (hm : p.misc = true) (fuel T event : ℕ) (ins : Array (Array (Option TV))) (v : TV)
    (ht : event+p.latency ≤ T) (hv : inputSample ins 1 event = some v)
    (service : ∃ now, inputSample ins 1 (event+p.latency) = some now) :
    inputSample (Netlist.sem fuel («initialize» c) ins T) 1 (event+p.latency) = some v := by
  rw [active_misc c p hc fuel T (event+p.latency) ins ht]
  simp only [hm,ite_true]
  exact miscSpec_delivery p.latency (inputSample ins 1) event v hv service

end Casper.Blocks.BusReplicateResolved

namespace Casper.Blocks.BusReplicateResolved
open Casper.HW

/-- Independent ordered inventories. These compare the whole returned objects,
including their name functions, library payloads, ports and retiming bits. -/
def expectedParent (p : P) : Netlist BR :=
  let r := p.replication
  let l := p.latency
  let stages := List.range l
  let count := busReplicateTreeCount p
  { blocks := [(.inp,.inport 1)] ++ (if p.misc then [(.misci,.inport 2)] else []) ++
      (stages.flatMap fun s => (List.range (count (s+1))).map fun j =>
        (.din s j,.delay 1 (if count (s+1) = r ∧ s ≠ l-1 then true else p.behavioral))) ++
      (if 0 < l ∧ p.misc then [(.dmisc,.delay l true)] else []) ++
      [(.bussify,.lib "casper_library_flow_control/bus_create" [("inputNum",toString r)] r 1
        (Netlist.sem 64 (busCreate r))),(.out,.outport 1)] ++
      (if p.misc then [(.misco,.outport 2)] else [])
    wires := (stages.flatMap fun s => (List.range (count (s+1))).map fun j =>
        if s = 0 then ⟨.inp,1,.din s j,1⟩ else ⟨.din (s-1) (j % count s),1,.din s j,1⟩) ++
      (if 0 < l ∧ p.misc then [⟨.misci,1,.dmisc,1⟩] else []) ++
      (List.range r).map (fun j => ⟨if 0 < l then .din (l-1) j else .inp,1,.bussify,j+1⟩) ++
      [⟨.bussify,1,.out,1⟩] ++
      (if p.misc then [⟨if 0 < l then .dmisc else .misci,1,.misco,1⟩] else [])
    name := fun
      | .inp => "in" | .misci => "misci" | .din s i => s!"din{s}_{i}"
      | .dmisc => "dmisc" | .bussify => "bussify" | .out => "out" | .misco => "misco" }

def expectedChild (n : ℕ) : Netlist BC where
  blocks := [(.busOut,.outport 1)] ++ (if n > 1 then [(.concat,.concat n)] else []) ++
    (List.range n).flatMap fun i =>
      [(.inp (i+1),.inport (i+1)),(.reint (i+1),.reinterpret .unsigned 0)]
  wires := (if n > 1 then [⟨.concat,1,.busOut,1⟩] else []) ++
    (List.range n).flatMap fun i =>
      [⟨.inp (i+1),1,.reint (i+1),1⟩, if n > 1 then ⟨.reint (i+1),1,.concat,i+1⟩
        else ⟨.reint (i+1),1,.busOut,1⟩]
  name := fun
    | .busOut => "bus_out" | .concat => "concatenate"
    | .inp i => s!"in{i}" | .reint i => s!"reinterpret{i}"

theorem stage_width (p : P) (s : ℕ) :
    busReplicateTreeCount p 0 = 1 ∧
    busReplicateTreeCount p (s+1) =
      if s = p.latency-1 then p.replication else
        min (busReplicateTreeCount p s * (if s = 0 then p.firstFanout else p.laterFanout))
          p.replication := ⟨rfl,rfl⟩

theorem child_inventory (n : ℕ) (h : 0 < n) :
    busCreate n = .ok (expectedChild n) := by
  rw [busCreate_eq, bc_clean n h]
  rfl

theorem graph_inventory (c : Config) (p : P) (h : classify c = .active p) :
    «initialize» c = .ok (expectedParent p) ∧ busCreate p.replication = .ok (expectedChild p.replication) ∧
    p = ⟨(c.replication.getD 0).toNat,c.latency.toNat,c.misc == "on",
         c.implementation == "behavioral",c.firstFanout,c.laterFanout⟩ := by
  have hp := active_parameters c p h
  refine ⟨?_,child_inventory _ hp.2.1,hp.1⟩
  obtain ⟨nl,hn,hs⟩ := active_structure c p h
  rw [hn]
  split at hs
  · next hz =>
    rw [hs]
    simp only [expectedParent,busReplicateShallowDrawing,toLegacy,hz,lt_self_iff_false,
      false_and, ↓reduceIte, List.range_zero, List.flatMap_nil, List.append_nil]
    rfl
  · next hnz =>
    rw [hs]
    simp only [expectedParent, Nat.pos_of_ne_zero hnz, true_and, ↓reduceIte]
    rfl

namespace Mask

abbrev Roots := ℕ → ℕ → ℕ × ℕ

/-- A request records the operands of replication^(1/latency). Its reply
consists of the floor and ceil, supplied only on the positive-latency path. -/
structure Build where
  expired : State
  root : Option (ℕ × ℕ)
  child : Option Args
  graph : Except String (Netlist BR)
  finalState : State

def complete (e : Context) (xs : Args) (expired : State) (root : Option (ℕ × ℕ))
    (child : Option Args) (graph : Except String (Netlist BR)) : Build :=
  ⟨expired,root,child,graph,match graph with
   | .ok _ => save e (parentKey xs)
   | .error _ => expired⟩

inductive Result where
  | stopped (reason : Start)
  | unresolvedLatency (expired : State)
  | built (b : Build)

def redraw (e : Context) (xs : Args) (expired : State) (n : ℕ) (roots : Roots) : Result :=
  let kv := values (parentKey xs)
  let latency := getVar "csp_latency" kv
  let misc := getVar "misc" kv
  let impl := getVar "implementation" kv
  if n = 0 then .built (complete e xs expired none none (.ok emptyDrawing))
  else
    match asInteger latency with
    | none => .unresolvedLatency expired
    | some l =>
      let request := if l > 0 then some (n,l.toNat) else none
      let fan := (request.map fun (r,d) => roots r d).getD (1,1)
      let c : Config := ⟨some n,l,if nameIs misc "on" then "on" else "off",
        if nameIs impl "behavioral" then "behavioral" else "core",fan.1,fan.2⟩
      .built (complete e xs expired request (some (childCall n)) («initialize» c))

def runMask (e : Context) (s : State) (xs : Args) (roots : Roots) : Result :=
  match beginParent e s xs with
  | .redraw n expired => redraw e xs expired n roots
  | result => .stopped result

theorem validation_first (e : Context) (s : State) (xs : Args) (roots : Roots)
    (t : e.maskType = "bus_replicate")
    (bad : validate (getVar "replication" (values (parentKey xs))) = .invalid) :
    runMask e s xs roots = .stopped .validationError := by
  simp [runMask,beginParent,t,bad]

/-- CASPER-390. No cache, redraw, join, line or power operation can be reached,
including for a stale matching cache or an edit that would raise. -/
theorem negative_before_cache (e : Context) (s : State) (roots : Roots) (c : Numeric)
    (z : ℤ) (l : Value) (i m : String) (t : e.maskType = "bus_replicate") (hz : z < 0) :
    runMask e s (callback (scalar c z) l i m) roots = .stopped .validationError := by
  apply validation_first _ _ _ _ t
  rw [(lookup_callback _ _ _ _).1,(numeric_validation c z).1]
  simp [hz]

theorem validated_start (e : Context) (s : State) (r l : Value) (i m : String)
    (t : e.maskType = "bus_replicate") :
    beginParent e s (callback r l i m) =
      match validate r with
      | .invalid => .validationError
      | .empty => afterValidation e s (parentKey (callback r l i m)) 0
      | .valid n => afterValidation e s (parentKey (callback r l i m)) n := by
  cases hv : validate r <;> simp [beginParent,t,(lookup_callback r l i m).1,hv]

theorem empty_cleanup (e : Context) (s : State) (roots : Roots) (r l : Value) (i m : String)
    (t : e.maskType = "bus_replicate")
    (z : r.empty = true ∨ validate r = .valid 0)
    (miss : sameState e s (parentKey (callback r l i m)) = .ok false) :
    runMask e s (callback r l i m) roots =
      .built ⟨invalidate s,none,none,.ok ⟨[],[],fun _ => ""⟩,save e (parentKey (callback r l i m))⟩ := by
  have h : validate r = .empty ∨ validate r = .valid 0 := by
    rcases z with h | h
    · left
      simp [validate,h]
    · exact .inr h
  rcases h with h | h <;>
    simp [runMask,validated_start e s r l i m t,h,afterValidation,miss,redraw,complete,emptyDrawing]

theorem positive_redraw (e : Context) (s : State) (roots : Roots) (r : Value)
    (n : ℕ) (hp : 0 < n) (l : ℤ) (c : Numeric) (i m : String)
    (t : e.maskType = "bus_replicate") (v : validate r = .valid n)
    (miss : sameState e s (parentKey (callback r (scalar c l) i m)) = .ok false) :
    let xs := callback r (scalar c l) i m
    let fan := if 0 < l then roots n l.toNat else (1,1)
    let cfg : Config := ⟨some n,l,if m == "on" then "on" else "off",
        if i == "behavioral" then "behavioral" else "core",fan.1,fan.2⟩
    runMask e s xs roots = .built (complete e xs (invalidate s)
      (if 0 < l then some (n,l.toNat) else none) (some [("inputNum",scalar .double n)]) («initialize» cfg)) := by
  obtain ⟨_,hl,hm,hi⟩ := lookup_callback r (scalar c l) i m
  have h : asInteger (scalar c l) = some l := by simp [asInteger,scalar,integer,shape]
  by_cases pos : 0 < l <;>
    simp [runMask,validated_start e s r _ i m t,v,afterValidation,miss,redraw,Nat.ne_of_gt hp,
      hl,hm,hi,h,pos,childCall,dbl,nameIs,chars]

theorem cache_return (e : Context) (s : State) (roots : Roots) (xs : Args)
    (h : beginParent e s xs = .cached) : runMask e s xs roots = .stopped .cached := by
  simp [runMask,h]

theorem complete_state (e : Context) (xs : Args) (s : State) (r : Option (ℕ × ℕ))
    (child : Option Args) (nl : Netlist BR) (msg : String) :
    complete e xs s r child (.ok nl) = ⟨s,r,child,.ok nl,save e (parentKey xs)⟩ ∧
    complete e xs s r child (.error msg) = ⟨s,r,child,.error msg,s⟩ := ⟨rfl,rfl⟩

theorem every_redraw (e : Context) (xs : Args) (s : State) (n : ℕ) (roots : Roots)
    (b : Build) (h : redraw e xs s n roots = .built b) :
    (n = 0 ∧ b.root = none ∧ b.child = none ∧ b.graph = .ok emptyDrawing) ∨
    (0 < n ∧ b.child = some [("inputNum",scalar .double n)] ∧
      ∃ l, asInteger (getVar "csp_latency" (values (parentKey xs))) = some l ∧
        b.root = (if 0 < l then some (n,l.toNat) else none)) := by
  unfold redraw at h
  dsimp only at h
  split at h
  · next hz => cases h; exact .inl ⟨hz,rfl,rfl,rfl⟩
  · next hn =>
    split at h
    · contradiction
    · next l hl => cases h; exact .inr ⟨by omega,rfl,l,hl,rfl⟩

end Mask
end Casper.Blocks.BusReplicateResolved

namespace Casper.Blocks.BusReplicateResolved.Mask

theorem source_defaults :
    libraryDefaults = ⟨some 0,0,"on","core",1,1⟩ ∧
    initializerFallbacks = ⟨some 8,4,"on","core",1,2⟩ ∧
    callback (dbl 0) (dbl 0) "core" "on" =
      [("replication",scalar .double 0), ("csp_latency",scalar .double 0),
       ("implementation",chars "core"),("misc",chars "on")] := ⟨rfl,rfl,rfl⟩

theorem mask_type_first (e : Context) (s : State) (xs : Args) (roots : Roots)
    (p : e.maskType ≠ "bus_replicate") (c : e.maskType ≠ "bus_create") :
    runMask e s xs roots = .stopped .maskError ∧ beginChild e s xs = .maskError := by
  simp [runMask,beginParent,beginChild,p,c]

theorem same_state_iff (e : Context) (s : State) (args : Args) :
    sameState e s args = .ok true ↔
      checkAll e args = none ∧
      (∃ ver, s.version = some ver ∧ isequal ver (dbl 3) = true) ∧
      s.hash = some (e.hashcell (row args)) ∧
      ∃ snap, s.snapshot = some snap ∧ normal true snap = normal true (row args) := by
  cases h : checkAll e args <;> simp [sameState, h, cache_iff]

theorem invalidate_contract (s : State) (args : Args) (h : s.parameters = some args) :
    (invalidate s).hash = none ∧ (invalidate s).parameters = some args ∧
    (invalidate s).version = s.version ∧ (invalidate s).snapshot = s.snapshot ∧
    (invalidate s).persistent = s.persistent := by
  cases hh : s.hash <;> simp [invalidate,h,hh]

theorem no_collision_reuse (e : Context) (s : State) (xs : Args) (roots : Roots)
    (old : Value) (hs : s.snapshot = some old)
    (diff : normal true old ≠ normal true (row (parentKey xs))) :
    runMask e s xs roots ≠ .stopped .cached := by
  have miss : sameState e s (parentKey xs) ≠ .ok true := by
    simp [same_state_iff, hs, diff]
  have start : beginParent e s xs ≠ .cached := by
    unfold beginParent
    split
    · simp
    · dsimp only
      cases h : sameState e s (parentKey xs) with
      | error p => split <;> simp [afterValidation,h]
      | ok b =>
        cases b
        · split <;> simp [afterValidation,h]
        · exact (miss h).elim
  unfold runMask
  cases h : beginParent e s xs <;> try simp_all
  unfold redraw
  dsimp only
  split
  · simp
  · split <;> simp

theorem child_template_miss (e : Context) (t : e.maskType = "bus_create") (n : ℕ) :
    let template : State := ⟨none,none,none,some [("defaults",.cell [1,2]
      [chars "inputNum",scalar .double 2]),("inputNum",scalar .double 2)],true⟩
    beginChild e template (childCall n) = .redraw n template := by
  dsimp only
  rw [(child_callback e _ n t).2]
  rfl

theorem canonical_complex (x : Part) (c : Numeric) :
    sameValues (.array (.numeric c) [] [.complex x (.finite 0)])
      (.array (.numeric c) [1,1,1] [.real x]) = true ∧
    validate (.array (.numeric c) [1,1] [.complex x (.finite 0)]) = .invalid := by
  refine ⟨?_,rfl⟩
  simp [equal_arrays, Sample.canonical, shape]

theorem original_key (e : Context) (s : State) (b : Bool) (l : Value) (i m : String)
    (t : e.maskType = "bus_replicate") :
    beginParent e s (callback (logical b) l i m) =
    afterValidation e s (parentKey (callback (logical b) l i m)) (if b then 1 else 0) := by
  rw [validated_start _ _ _ _ _ _ t,(logical_validation b).2.1]

end Casper.Blocks.BusReplicateResolved.Mask

namespace Casper.Blocks.BusReplicateResolved
namespace Simulink
open Casper.Simulink Casper.HW

variable (p : P) (dataTy miscTy : Ty)

def inputs : Ports := join (single dataTy) (bus (Fin p.misc.toNat) miscTy)
def outputs : Ports :=
  join (single (packed (p.replication * dataTy.w))) (bus (Fin p.misc.toNat) miscTy)

def encode (x : Casper.Simulink.Stream (inputs p dataTy miscTy)) (t : Nat) : Bridge.Bank :=
  let data := Bridge.history (fun k => (x k).tv (.inl ())) t
  if h : 0 < p.misc.toNat then
    #[data, Bridge.history (fun k => (x k).tv (.inr ⟨0, h⟩)) t]
  else #[data]

def index : (outputs p dataTy miscTy).Lane → Nat := Sum.elim (fun _ => 0) (fun _ => 1)

def block (c : Config) (_hc : classify c = .active p) :
    SimulinkBlock (inputs p dataTy miscTy) (outputs p dataTy miscTy) :=
  Bridge.dataBlock («initialize» c) (encode p dataTy miscTy) (index p dataTy miscTy) p.latency

theorem spec (c : Config) (hc : classify c = .active p) :
    Spec (block p dataTy miscTy c hc) (fun x t =>
      ⟨fun i => Bridge.unpack ((outputs p dataTy miscTy).ty i)
        (Bridge.read (outputSpec p (encode p dataTy miscTy x t) t) (index p dataTy miscTy i) t),
        shift p.latency false (pulses x) t⟩) := by
  intro x
  funext t
  have h := initialize_complete c 0 t (encode p dataTy miscTy x t)
  rw [hc] at h
  simp only [block, Bridge.dataBlock, Bridge.lift, Bridge.sample, h.2.2]

theorem sync (c : Config) (hc : classify c = .active p) :
    SyncContract (block p dataTy miscTy c hc) p.latency :=
  Bridge.data_sync _ _ _ _ rfl rfl

end Simulink
end Casper.Blocks.BusReplicateResolved
