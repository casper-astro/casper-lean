/-
Complete resolved family contract for m2025a twiddle_coeff_0.
Source: xzackli/mlib_devel ae0a1f9e9c6024a59410d6ca41f0443e9f646898,
casper_library/twiddle_coeff_0_init.m, library SID 7.

The signed parameter boundary is explicit: nInputs=0 is empty before the
resolved Delay domain is checked; negative aggregate latency is rejected by
this Lean resolver, not claimed as an initializer-authored MATLAB diagnostic.
The independent specification below does not call a primitive evaluator.
-/
import CasperLean.Core.Ports
import CasperLean.Core.NetlistPorts
import CasperLean.Core.RunScheduleLemmas
import CasperLean.Core.StructureLemmas

namespace Casper.Blocks.TwiddleCoeffZero
open Casper.HW Casper.HW.Netlist

abbrev Stream := Array (Option TV)
abbrev Streams := Array Stream

/-- All six source parameters, after scalar integer/string resolution.
`nInputs` is only an emptiness discriminator; the script never uses it as a width.
`bramLatency` is deliberately retained although the source does not use it. -/
structure Config where
  nInputs : Int := 1
  addLatency : Int := 1
  multLatency : Int := 2
  bramLatency : Int := 2
  convLatency : Int := 2
  async : String := "off"
  deriving DecidableEq, Repr

def Config.latency (p : Config) : Int :=
  1 + p.multLatency + p.addLatency + p.convLatency

def Config.delay (p : Config) : Nat := p.latency.toNat

def Config.asyncOn (p : Config) : Bool := p.async == "on"

def sourceDefaults : Config := {}
def maskDefaults : Config := { nInputs := 0 }

def portCount (async : Bool) : Nat := if async then 4 else 3

inductive Node | ai | bi | syncIn | ao | bwo | syncOut | da | db | dsync | en | den | dvalid
  deriving DecidableEq, Repr

def nodeName : Node → String
  | .ai => "ai" | .bi => "bi" | .syncIn => "sync_in"
  | .ao => "ao" | .bwo => "bwo" | .syncOut => "sync_out"
  | .da => "da" | .db => "db" | .dsync => "dsync"
  | .en => "en" | .den => "den" | .dvalid => "dvalid"

/-- The exact nonempty source graph, including zero aggregate latency. -/
def drawing (L : Nat) (async : Bool) : Netlist Node where
  blocks := [(.ai,.inport 1),(.bi,.inport 2),(.syncIn,.inport 3),
    (.ao,.outport 1),(.bwo,.outport 2),(.syncOut,.outport 3),
    (.da,.delay L true),(.db,.delay L true),(.dsync,.delay L true)] ++
    (if async then [(.en,.inport 4),(.den,.delay L true),(.dvalid,.outport 4)] else [])
  wires := [⟨.ai,1,.da,1⟩,⟨.da,1,.ao,1⟩,⟨.bi,1,.db,1⟩,⟨.db,1,.bwo,1⟩,
    ⟨.syncIn,1,.dsync,1⟩,⟨.dsync,1,.syncOut,1⟩] ++
    (if async then [⟨.en,1,.den,1⟩,⟨.den,1,.dvalid,1⟩] else [])
  name := nodeName

def empty : Netlist Node := ⟨[],[],nodeName⟩

/-- A complete ordered inventory, including physical names, public port numbers,
    internal port numbers, primitive identities and retiming. No shape-only test. -/
def Topology (g : Netlist Node) (L : Nat) (a : Bool) : Prop :=
  g.blocks.map (fun b => (g.name b.1, b.2)) =
    [("ai", .inport 1), ("bi", .inport 2), ("sync_in", .inport 3),
     ("ao", .outport 1), ("bwo", .outport 2), ("sync_out", .outport 3),
     ("da", .delay L true), ("db", .delay L true), ("dsync", .delay L true)] ++
     (if a then [("en", .inport 4), ("den", .delay L true), ("dvalid", .outport 4)] else []) ∧
  g.wires.map (fun w => (g.name w.src, w.sp, g.name w.dst, w.dp)) =
    [("ai", 1, "da", 1), ("da", 1, "ao", 1), ("bi", 1, "db", 1), ("db", 1, "bwo", 1),
     ("sync_in", 1, "dsync", 1), ("dsync", 1, "sync_out", 1)] ++
     (if a then [("en", 1, "den", 1), ("den", 1, "dvalid", 1)] else []) ∧
  (∀ n q, (n,q) ∈ g.blocks → n ∈ [Node.da,.db,.dsync,.den] →
    q.kind = "xbsIndex_r4/Delay" ∧
    q.params = [("latency", toString L), ("reg_retiming", "on")])

theorem drawing_topology (L : Nat) (a : Bool) : Topology (drawing L a) L a := by
  refine ⟨by cases a <;> rfl, by cases a <;> rfl, ?_⟩
  intro n q h hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl <;> cases a <;> simp [drawing] at h <;>
    subst q <;> exact ⟨rfl, rfl⟩

def negativeLatencyError : String := "twiddle_coeff_0: negative resolved Delay latency"

/-- Source order is significant: successful emptiness precedes the primitive domain check.
Every nonzero signed lane parameter uses the same three/four physical paths. -/
def generate (p : Config) : Except String (Netlist Node) := do
  if p.nInputs = 0 then return empty
  if p.latency < 0 then throw negativeLatencyError
  return (drawing p.delay p.asyncOn).clean

/-- Error-preserving public execution, using the repository's actual `Netlist.run`. -/
def execute (p : Config) (ins : Streams) (T : Nat) : Except String Streams :=
  (generate p).map fun nl => nl.run ins T

/-- Zero-based physical-port/cycle lookup; missing ports and samples are absent. -/
def sample (ins : Streams) (k t : Nat) : Option TV :=
  (ins[k]?.bind (·[t]?)).getD none

/-- Independent optional-value contract. Current absence gates output. At/after fill
it returns the entire past value, including its metadata; before fill it zeroes the
current value's bits. This convention is separate from ordinary physical signals. -/
def sampleSpec (L : Nat) (ins : Streams) (k t : Nat) : Option TV :=
  match sample ins k t with
  | none => none
  | some now => if L ≤ t then sample ins k (t-L) else some { now with bits := 0 }

def streamSpec (L : Nat) (ins : Streams) (T k : Nat) : Stream :=
  (List.range (T+1)).toArray.map fun t => sampleSpec L ins k t

/-- Independent public stream contract; async adds a fourth independently delayed path. -/
def spec (L : Nat) (async : Bool) (ins : Streams) (T : Nat) : Streams :=
  if async then #[streamSpec L ins T 0,streamSpec L ins T 1,
    streamSpec L ins T 2,streamSpec L ins T 3]
  else #[streamSpec L ins T 0,streamSpec L ins T 1,streamSpec L ins T 2]

/-- Total resolved-family contract, preserving rejection separately from empty success. -/
def contract (p : Config) (ins : Streams) (T : Nat) : Except String Streams :=
  if p.nInputs = 0 then .ok #[]
  else if p.latency < 0 then .error negativeLatencyError
  else .ok (spec p.delay p.asyncOn ins T)

/-- Cleanup preserves every connected generated node and wire. -/
theorem drawing_clean (L : Nat) (async : Bool) :
    (drawing L async).clean = drawing L async := by
  apply Netlist.clean_eq_self
  · intro b q hb j hj
    cases async <;>
      simp only [drawing,Bool.false_eq_true,↓reduceIte,
        List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hb
    · rcases hb with h | h | h | h | h | h | h | h | h <;> cases h
      all_goals simp only [Prim.arity] at hj
      all_goals try omega
      all_goals have hj0 : j = 0 := by omega
      all_goals subst j; simp [drawing,Netlist.driver]
    · rcases hb with (h | h | h | h | h | h | h | h | h) | (h | h | h) <;> cases h
      all_goals simp only [Prim.arity] at hj
      all_goals try omega
      all_goals have hj0 : j = 0 := by omega
      all_goals subst j; simp [drawing,Netlist.driver]
  · intro b q hb
    cases async <;>
      simp only [drawing,Bool.false_eq_true,↓reduceIte,
        List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hb
    · rcases hb with h | h | h | h | h | h | h | h | h <;>
        cases h <;> simp [drawing]
    · rcases hb with (h | h | h | h | h | h | h | h | h) | (h | h | h) <;>
        cases h <;> simp [drawing]

def inputPrefix (ins : Streams) (T k : Nat) : Stream :=
  (List.range (T+1)).toArray.map fun t => sample ins k t

private def stage (L : Nat) (ins : Streams) (T k : Nat) : Streams :=
  runBlockStreams ins T (.delay L true) [inputPrefix ins T k]

private def stream (L : Nat) (ins : Streams) (T k : Nat) : Stream :=
  (stage L ins T k)[0]?.getD (Array.replicate (T+1) none)

private def streams (L : Nat) (async : Bool) (ins : Streams) (T : Nat) : Streams :=
  if async then #[stream L ins T 0,stream L ins T 1,stream L ins T 2,stream L ins T 3]
  else #[stream L ins T 0,stream L ins T 1,stream L ins T 2]

private def state1 (L : Nat) (async : Bool) (ins : Streams) (T : Nat) : RunState :=
  #[some #[inputPrefix ins T 0],some #[inputPrefix ins T 1],
    some #[inputPrefix ins T 2],none,none,none,
    some (stage L ins T 0),some (stage L ins T 1),some (stage L ins T 2)] ++
    if async then #[some #[inputPrefix ins T 3],some (stage L ins T 3),
      some #[stream L ins T 3]] else #[]

private def state2 (L : Nat) (async : Bool) (ins : Streams) (T : Nat) : RunState :=
  #[some #[inputPrefix ins T 0],some #[inputPrefix ins T 1],
    some #[inputPrefix ins T 2],some #[stream L ins T 0],
    some #[stream L ins T 1],some #[stream L ins T 2],
    some (stage L ins T 0),some (stage L ins T 1),some (stage L ins T 2)] ++
    if async then #[some #[inputPrefix ins T 3],some (stage L ins T 3),
      some #[stream L ins T 3]] else #[]

set_option maxRecDepth 4096 in
private theorem scan0 (L : Nat) (async : Bool) (ins : Streams) (T : Nat) :
    runScan (drawing L async) ins T
      (Array.replicate (drawing L async).blocks.length none) = (state1 L async ins T,true) := by
  rw [runScan_eq_foldl]
  cases async <;>
    simp [drawing,runStep,runInputs,runPrim,runDrivers,Netlist.driver,
      Prim.arity,List.findIdx?_cons,List.range_succ,runBlockStreams,inputPrefix,sample,
      state1,stage,stream,
      show (Array.replicate 9 none : RunState) = #[none,none,none,none,none,none,none,none,none] from rfl,
      show (Array.replicate 12 none : RunState) = #[none,none,none,none,none,none,none,none,none,none,none,none] from rfl]

set_option maxRecDepth 4096 in
private theorem scan1 (L : Nat) (async : Bool) (ins : Streams) (T : Nat) :
    runScan (drawing L async) ins T (state1 L async ins T) = (state2 L async ins T,true) := by
  rw [runScan_eq_foldl]
  cases async <;>
    simp [drawing,runStep,runInputs,runPrim,runDrivers,Netlist.driver,
      Prim.arity,List.findIdx?_cons,List.range_succ,runBlockStreams,inputPrefix,sample,
      state1,state2,stage,stream]

private theorem schedule (L : Nat) (async : Bool) (ins : Streams) (T : Nat) :
    runSchedule (drawing L async) ins T = state2 L async ins T := by
  let states := fun k => if k = 0 then Array.replicate (drawing L async).blocks.length none
    else if k = 1 then state1 L async ins T else state2 L async ins T
  have h := runSchedule_of_scans (drawing L async) ins T 2 states
    (by simp [drawing]) (by simp [states])
    (by
      intro i hi
      interval_cases i
      · simpa [states] using scan0 L async ins T
      · simpa [states] using scan1 L async ins T)
    (by cases async <;> simp [states,state2,drawing])
    (by
      intro i hi
      cases async <;> simp [drawing] at hi
      · interval_cases i <;> simp [states,state2]
      · interval_cases i <;> simp [states,state2])
  simpa [states] using h

private theorem drawing_run_streams (L : Nat) (async : Bool) (ins : Streams) (T : Nat) :
    (drawing L async).run ins T = streams L async ins T := by
  rw [run_eq_schedule,schedule]
  cases async <;> simp [runCollect,drawing,state2,streams,List.findIdx?_cons,List.range_succ]

private theorem stream_eq_spec (L : Nat) (ins : Streams) (T k : Nat) :
    stream L ins T k = streamSpec L ins T k := by
  apply Array.ext
  · simp [stream,stage,runBlockStreams,streamSpec]
  · intro t ht ht'
    have h : t < T+1 := by simpa [streamSpec] using ht'
    have hp : t-L < T+1 := by omega
    simp [stream,stage,runBlockStreams,inputPrefix,streamSpec,sampleSpec,h,hp]
    cases sample ins k t <;> rfl

/-- Independent complete node-stream state in the initializer's source order.
All input, delay, and output nodes are accounted for, including optional absence. -/
def modelState (L : Nat) (async : Bool) (ins : Streams) (T : Nat) : RunState :=
  #[some #[inputPrefix ins T 0],some #[inputPrefix ins T 1],
    some #[inputPrefix ins T 2],some #[streamSpec L ins T 0],
    some #[streamSpec L ins T 1],some #[streamSpec L ins T 2],
    some #[streamSpec L ins T 0],some #[streamSpec L ins T 1],
    some #[streamSpec L ins T 2]] ++
    if async then #[some #[inputPrefix ins T 3],some #[streamSpec L ins T 3],
      some #[streamSpec L ins T 3]] else #[]

private theorem stage_eq_spec (L : Nat) (ins : Streams) (T k : Nat) :
    stage L ins T k = #[streamSpec L ins T k] := by
  rw [← stream_eq_spec]
  simp [stage,stream,runBlockStreams]

/-- Exact complete state of the actual public runner's scheduler, not an assumed
child behavior or a separate reference execution. -/
theorem scheduler_state (L : Nat) (async : Bool) (ins : Streams) (T : Nat) :
    runSchedule (drawing L async) ins T = modelState L async ins T := by
  rw [schedule]
  cases async <;> simp [state2,modelState,stream_eq_spec,stage_eq_spec]

/-- Bridge from the real iterative public runner to the independent
closed-form contract, for all latencies, horizons, ports, optional values, and types. -/
theorem drawing_run_spec (L : Nat) (async : Bool) (ins : Streams) (T : Nat) :
    (drawing L async).run ins T = spec L async ins T := by
  rw [drawing_run_streams]
  cases async <;> simp [streams,spec,stream_eq_spec]

theorem empty_run (ins : Streams) (T : Nat) : empty.run ins T = #[] := by
  rw [run_eq_schedule]
  simp [empty,runCollect]

/-- Exhaustive generation partition. In particular empty success has priority over
negative aggregate latency, and no positivity restriction is placed on nonzero nInputs. -/
theorem generation_partition (p : Config) :
    generate p = if p.nInputs = 0 then .ok empty
      else if p.latency < 0 then .error negativeLatencyError
      else .ok (drawing p.delay p.asyncOn) := by
  unfold generate
  split_ifs <;> (try rw [drawing_clean]) <;> rfl

/-- The complete family theorem has no signal-presence, typing, positivity,
child-correctness, scheduling, or implementation/specification assumptions. -/
theorem complete_contract (p : Config) (ins : Streams) (T : Nat) :
    execute p ins T = contract p ins T := by
  rw [execute,generation_partition]
  unfold contract
  split_ifs <;> simp [Except.map,empty_run,drawing_run_spec]

theorem empty_priority (p : Config) (hz : p.nInputs = 0) (ins : Streams) (T : Nat) :
    generate p = .ok empty ∧ execute p ins T = .ok #[] := by
  simp [generation_partition,complete_contract,contract,hz]

theorem negative_aggregate (p : Config) (hn : p.nInputs ≠ 0) (hl : p.latency < 0) :
    generate p = .error negativeLatencyError := by
  simp [generation_partition,hn,hl]

theorem generated_nonempty (p : Config) (hn : p.nInputs ≠ 0) (hl : 0 ≤ p.latency) :
    generate p = .ok (drawing p.delay p.asyncOn) := by
  simp [generation_partition,hn,show ¬p.latency < 0 by omega]

/-- The bridge also states the repository's error-collapsing library interface explicitly. -/
theorem sem_contract (p : Config) (fuel T : Nat) (ins : Streams) :
    Netlist.sem fuel (generate p) ins T =
      if p.nInputs = 0 ∨ p.latency < 0 then #[] else spec p.delay p.asyncOn ins T := by
  rw [generation_partition]
  by_cases hz : p.nInputs = 0
  · simp [hz,Netlist.sem,empty_run]
  · by_cases hl : p.latency < 0 <;> simp [hz,hl,Netlist.sem,drawing_run_spec]

/-- The natural latency is an exact signed-to-natural conversion on the accepted domain. -/
theorem delay_exact (p : Config) (hl : 0 ≤ p.latency) : (p.delay : Int) = p.latency := by
  simp [Config.delay,Int.toNat_of_nonneg hl]

theorem async_exact (p : Config) : p.asyncOn = true ↔ p.async = "on" := by
  simp [Config.asyncOn]

theorem source_default_latency : sourceDefaults.latency = 6 := by decide

theorem mask_default_empty (ins : Streams) (T : Nat) :
    execute maskDefaults ins T = .ok #[] := by
  simpa [maskDefaults] using (empty_priority maskDefaults rfl ins T).2

/-- `bram_latency` is present in the parameter API but behaviorally unused. -/
theorem bram_irrelevant (p : Config) (b : Int) :
    generate {p with bramLatency := b} = generate p := by rfl

/-- All nonzero lane counts, including negatives, select exactly the same graph. -/
theorem nonzero_inputs_irrelevant (p : Config) (n : Int) (hp : p.nInputs ≠ 0) (hn : n ≠ 0) :
    generate {p with nInputs := n} = generate p := by
  simp [generation_partition,hp,hn,Config.delay,Config.latency,Config.asyncOn]
  rfl

/-- Graph cardinalities certify that async adds one port pair, delay, and two wires. -/
theorem drawing_shape (L : Nat) (async : Bool) :
    (drawing L async).blocks.length = 3 * portCount async ∧
    (drawing L async).wires.length = 2 * portCount async := by
  cases async <;> simp [drawing,portCount]

/-- The async `en` input is wired only to its own delay; it is not a data clock enable. -/
theorem data_drivers (L : Nat) (async : Bool) :
    (drawing L async).driver .da 1 = some (.ai,1) ∧
    (drawing L async).driver .db 1 = some (.bi,1) ∧
    (drawing L async).driver .dsync 1 = some (.syncIn,1) := by
  cases async <;> simp [drawing,Netlist.driver]

/-- Only source emptiness, the aggregate latency, and the exact async classifier
can distinguish two resolved signed configurations. All parameter interactions
are exhausted by these three observations. -/
theorem configuration_extensionality (p q : Config)
    (hz : p.nInputs = 0 ↔ q.nInputs = 0) (hL : p.latency = q.latency)
    (ha : p.asyncOn = q.asyncOn) : generate p = generate q := by
  have hd : p.delay = q.delay := congrArg Int.toNat hL
  rw [generation_partition,generation_partition,hd,hL,ha]
  by_cases hp : p.nInputs = 0
  · have hq := hz.mp hp
    simp [hp,hq]
  · have hq : q.nInputs ≠ 0 := fun h => hp (hz.mpr h)
    simp [hp,hq]

/-- A constructive source-parameter realization for every natural aggregate latency.
The negative add component is intentional and is not clamped independently. -/
def latencyConfig (n bram : Int) (L : Nat) (async : Bool) : Config :=
  {nInputs := n,addLatency := -1,multLatency := L,convLatency := 0,
   bramLatency := bram,async := if async then "on" else "off"}

theorem latencyConfig_generate (n bram : Int) (L : Nat) (async : Bool) (hn : n ≠ 0) :
    generate (latencyConfig n bram L async) = .ok (drawing L async) := by
  have hL : (latencyConfig n bram L async).latency = (L : Int) := by
    simp only [latencyConfig,Config.latency]
    omega
  have hd : (latencyConfig n bram L async).delay = L := by simp [Config.delay,hL]
  have ha : (latencyConfig n bram L async).asyncOn = async := by
    cases async <;> rfl
  rw [generated_nonempty (latencyConfig n bram L async) hn (by rw [hL]; omega),hd,ha]

end Casper.Blocks.TwiddleCoeffZero

namespace Casper.Blocks.TwiddleCoeffZero
namespace Simulink
open Casper.Simulink

open Casper.HW

variable (p : Config) (ty : Ty)

/-- A and B share an inherited word format. The optional fourth wire is enable/valid. -/
def inputs : Ports :=
  join (bus Bool ty) (bus (PLift (p.asyncOn = true)) flagTy)

def outputs := inputs

def encode (x : Casper.Simulink.Stream (inputs p ty)) (t : Nat) : Bridge.Bank :=
  let base := #[Bridge.history (fun s => (x s).tv (.inl false)) t,
    Bridge.history (fun s => (x s).tv (.inl true)) t,
    Bridge.history (fun s => ⟨flagTy, (x s).sync.toNat⟩) t]
  if h : p.asyncOn then base.push (Bridge.history (fun s => (x s).tv (.inr ⟨h⟩)) t)
  else base

def decode (t : Nat) (ys : Bridge.Bank) : PortFrame (outputs p ty) :=
  ⟨fun i => Bridge.unpack _ (Bridge.read ys (Sum.elim Bool.toNat (fun _ => 3) i) t),
    ((Bridge.read ys 2 t).map TV.bits).getD 0 != 0⟩

def block : SimulinkBlock (inputs p ty) (outputs p ty) :=
  ⟨fun x t => decode p ty t ((execute p (encode p ty x t) t).toOption.getD #[])⟩

theorem spec : Spec (block p ty) (fun x t =>
    decode p ty t ((contract p (encode p ty x t) t).toOption.getD #[])) := by
  intro x
  funext t
  exact congrArg (fun ys => decode p ty t (ys.toOption.getD #[]))
    (complete_contract p (encode p ty x t) t)

theorem sync (hn : p.nInputs ≠ 0) (hl : 0 ≤ p.latency) :
    SyncContract (block p ty) p.delay := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  funext t
  have readSync (k : Nat) (hk : k ≤ t) :
      sample (encode p ty x t) 2 k = some ⟨flagTy, (x k).sync.toNat⟩ := by
    unfold encode
    split <;> simp [sample, Bridge.history, show k < t + 1 by omega]
  change (((sample ((execute p (encode p ty x t) t).toOption.getD #[]) 2 t).map TV.bits).getD 0 != 0) = _
  rw [complete_contract, contract, ite_eq_right hn, ite_eq_right (not_lt.mpr hl)]
  change (((sample (Casper.Blocks.TwiddleCoeffZero.spec p.delay p.asyncOn (encode p ty x t) t) 2 t).map TV.bits).getD 0 != 0) = _
  have hs : sample (Casper.Blocks.TwiddleCoeffZero.spec p.delay p.asyncOn (encode p ty x t) t) 2 t =
      sampleSpec p.delay (encode p ty x t) 2 t := by
    cases h : p.asyncOn <;> simp [sample, Casper.Blocks.TwiddleCoeffZero.spec, streamSpec]
  rw [hs, sampleSpec, readSync t le_rfl]
  by_cases h : p.delay ≤ t
  · simp [h, readSync _ (Nat.sub_le t p.delay), shift, pulses, Bool.toNat]
    cases (x (t - p.delay)).sync <;> rfl
  · simp [h, shift]

end Simulink
end Casper.Blocks.TwiddleCoeffZero
