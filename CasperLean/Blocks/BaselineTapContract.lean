import CasperLean.Core.Ports
import CasperLean.Blocks.BaselineTapModel

namespace CasperLean.BaselineTap
open Casper

/-- Every generated source/destination endpoint is a real port of a generated
node. This is stronger than legal-configuration coverage: topology is total for
all resolved configurations, including both replacement-delay branches. -/
theorem generated_wire_endpoints (c : Config) :
    ∀ wire ∈ generatedWires,
      endpointPresent (generatedNodes c) wire.source false = true ∧
      endpointPresent (generatedNodes c) wire.destination true = true := by
  change ∀ wire ∈ generatedWires, endpointPresent sourceNodes wire.source false = true ∧
    endpointPresent sourceNodes wire.destination true = true
  decide

/-- Configuration changes child parameters, never the complete public/internal
node inventory. In particular an empty or deleted-node model cannot satisfy this. -/
theorem generated_node_inventory (c : Config) :
    (generatedNodes c).map SourceNode.sid = sourceNodes.map SourceNode.sid := by
  rfl

theorem generated_nodes_unique (c : Config) :
    ((generatedNodes c).map SourceNode.sid).Nodup := by
  change (sourceNodes.map SourceNode.sid).Nodup
  decide

/-- Every input of every generated node has exactly one concrete driver. This
includes comparator, selector, delay and CMAC inputs as well as every public
output, so deleting an internal wire cannot pass through vacuous endpoint checks. -/
theorem generated_input_driver_complete (c : Config) :
    ∀ endpoint ∈ (generatedNodes c).flatMap (fun n => nodeEndpoints n true),
      (incomingWires endpoint).length = 1 := by
  change ∀ endpoint ∈ sourceNodes.flatMap (fun n => nodeEndpoints n true),
    (incomingWires endpoint).length = 1
  decide

/-- A concrete nonempty connected route from a real public input drives every
public output. All seven outputs, including valid/reset/sync, are unconditional. -/
theorem public_outputs_have_drivers (c : Config) (port : SourcePort)
    (hp : port ∈ outputPorts) :
    ∃ route, RouteCovers c port route := by
  refine ⟨publicRoute port.sid, ?_⟩
  have routes : ∀ p ∈ outputPorts, RouteCovers c p (publicRoute p.sid) := by
    change ∀ p ∈ outputPorts, GraphRouteCovers sourceNodes p (publicRoute p.sid)
    decide
  exact routes port hp

/-- Public execution and the structural guarantees read the same generated wire
list; the source table is evidence, not an alternate executable route. -/
theorem generated_graph_complete (c : Config) (_h : Legal c) :
    (∀ wire ∈ generatedWires,
      endpointPresent (generatedNodes c) wire.source false = true ∧
      endpointPresent (generatedNodes c) wire.destination true = true) ∧
    (∀ endpoint ∈ (generatedNodes c).flatMap (fun n => nodeEndpoints n true),
      (incomingWires endpoint).length = 1) ∧
    (∀ port ∈ outputPorts, ∃ route, RouteCovers c port route) :=
  ⟨generated_wire_endpoints c, generated_input_driver_complete c,
    fun port hp => public_outputs_have_drivers c port hp⟩

/-- Every layer of the accepted CMAC source drawing has real wire endpoints and
one driver for each input, including its nested packing and accumulator graphs.
The parameters come from this parent's child configuration, for every mode. -/
theorem delegated_cmac_graph_complete (c : Config) :
    dualPolGraphComplete = true ∧
    cmacDrawingComplete (Cmac.Source.drawing810 (DualPolCmac.childConfig (childConfig c))) = true := by
  exact ⟨by decide, by rfl⟩

/-- The selected BRAM branch is the checked accepted drawing, with its full
primitive graph connected and its data output concretely driven by the RAM. -/
theorem delegated_bram_graph_complete (c : Config) (h : Legal c) (hb : useBram c = true) :
    Casper.DelayBram.checked (Delay.bramConfig c.accLen c.bramLatency.toNat) =
      .ok (Casper.DelayBram.drawing c.accLen c.bramLatency.toNat false false) ∧
    primitiveGraphComplete (Casper.DelayBram.drawing c.accLen c.bramLatency.toNat false false) = true ∧
    (Casper.DelayBram.drawing c.accLen c.bramLatency.toNat false false).driver .dout 1 =
      some (.ram, 1) := by
  refine ⟨?_, ?_, ?_⟩
  · exact Casper.DelayBram.checked_active _
      (Delay.bram_has_output c.accLen c.bramLatency.toNat (length_positive c h)
        (delay_legal c h hb) (delay_bram_latency c h hb) (delay_bram_length_limit c h hb))
  · rfl
  · exact (Casper.DelayBram.sync_drivers c.accLen c.bramLatency.toNat false).2.2.2

/-- The selected SLR branch has both internal wires and every primitive port,
with a concrete delay-to-public-output driver for every legal positive length. -/
theorem delegated_slr_graph_complete (c : Config) (h : Legal c) (_hb : useBram c = false) :
    primitiveGraphComplete (Casper.Blocks.delaySlrFull c.accLen false) = true ∧
    (Casper.Blocks.delaySlrFull c.accLen false).driver .dly 1 = some (.din, 1) ∧
    (Casper.Blocks.delaySlrFull c.accLen false).driver .dout 1 = some (.dly, 1) := by
  have hp : c.accLen ≠ 0 := Nat.ne_of_gt (length_positive c h)
  simp [primitiveGraphComplete, Casper.Blocks.delaySlrFull, hp, HW.Netlist.driver,
    HW.Prim.arity, HW.Prim.outPorts]


/- The wire-dependent refinement proofs live with the contract. Graph mutation
checks can therefore elaborate a changed model before testing the contract. -/
theorem wired_front_step_refines (c : Config) (s : FrontState c) (x : Input c) (delayed : Word c) :
    wiredFrontStep c s x delayed = frontStep c s x delayed := by
  simp [wiredFrontStep, wiredSelector, driver, generatedWires, sourceWires, inputData, frontStep]

theorem front_components (c : Config) (initial : Startup c) (input : Nat → Input c) (t : Nat) :
    frontRun c initial input t =
      ⟨count (period c) (fun k => (input k).rst) t, componentRegisters c initial input t⟩ := by
  induction t with
  | zero => rfl
  | succ t ih => simp [frontRun, wired_front_step_refines, ih, frontStep, count, componentRegisters]

theorem front_contract (c : Config) (h : Legal c) (initial : Startup c) (input : Nat → Input c) (t : Nat) :
    frontRun c initial input t = frontSpecification c initial input t := by
  rw [front_components, frontSpecification, count_specification _ (period_positive c h)]
  congr 1
  cases t with
  | zero => rfl
  | succ t =>
    simp only [componentRegisters, specifiedRegisters, count_specification _ (period_positive c h)]
    have hd := Delay.word_contract (useBram c) c.accLen c.bramLatency.toNat (inputWidth c)
      (fun k => (input k).aDel) t (length_positive c h) (delay_legal c h) (delay_bram_latency c h) (delay_bram_length_limit c h)
    simpa [delayedInput, pastInput, inputData, driver, generatedWires, sourceWires] using congrArg
      (fun d => (⟨d, (input t).aNdel, (input t).aEnd,
        if age (fun k => (input k).rst) t % period c < threshold c then (input t).aEnd else (input t).aNdel,
        (input t).rst⟩ : Registers c)) hd

theorem child_trace_contract (c : Config) (h : Legal c) (initial : Startup c) (input : Nat → Input c) :
    actualChildTrace c initial input = specifiedChildTrace c initial input := by
  funext t
  simp only [actualChildTrace, specifiedChildTrace, front_contract c h]

theorem wired_child_refines (c : Config) (s : FrontState c) (x : Input c) :
    wiredChildInput c s x = childInput c s x := by rfl

theorem wired_child_trace_contract (c : Config) (h : Legal c) (initial : Startup c) (input : Nat → Input c) :
    wiredChildTrace c initial input = specifiedChildTrace c initial input := by
  funext t
  rw [wiredChildTrace, wired_child_refines, front_contract c h]
  rfl

theorem wired_assemble_refines (c : Config) (s : FrontState c)
    (out : DualPolCmac.Output (childConfig c)) (x : Input c) :
    wiredAssemble c s out x = assemble c s.registers out x.sync1 := by rfl

/-- Source-aware composition into the independently verified child interpreter. -/
theorem child_composition (c : Config) (h : Legal c) (initial : Startup c)
    (input : Nat → Input c) (t : Nat) :
    DualPolCmac.executeWired (childConfig c) initial.child (wiredChildTrace c initial input) t =
      DualPolCmac.execute (childConfig c) initial.child (specifiedChildTrace c initial input) t := by
  rw [wired_child_trace_contract c h, DualPolCmac.source_execution_refines_execute]

theorem child_output_contract (c : Config) (h : Legal c) (initial : Startup c)
    (input : Nat → Input c) (t : Nat) :
    DualPolCmac.executeWired (childConfig c) initial.child (wiredChildTrace c initial input) t =
      specifiedChildOutput c initial input t := by
  rw [child_composition c h]
  cases t with
  | zero => exact (DualPolCmac.startup_contract _ _ _).1
  | succ t =>
    cases t with
    | zero => exact (DualPolCmac.startup_contract _ _ _).2
    | succ t => exact DualPolCmac.public_output_contract _ _ _ t

/-- Every output, every clock, arbitrary data and independent Boolean reset,
chain-valid and sync histories. The specification uses reset-epoch ages,
original-input history and the accepted independent integer CMAC specification.
It does not call this execution or either child's execution. -/
theorem complete_contract (c : Config) (h : Legal c) (initial : Startup c)
    (input : Nat → Input c) (t : Nat) :
    execute c initial input t = specification c initial input t := by
  unfold execute specification
  rw [wired_assemble_refines, front_contract c h, child_output_contract c h]
  rfl

theorem execute_child_projection (c : Config) (h : Legal c) (initial : Startup c)
    (input : Nat → Input c) (t : Nat) :
    (⟨(execute c initial input t).accOut, (execute c initial input t).validOut⟩ :
      DualPolCmac.Output (childConfig c)) =
      DualPolCmac.execute (childConfig c) initial.child (specifiedChildTrace c initial input) t := by
  unfold execute
  rw [wired_assemble_refines, child_composition c h]
  rfl

theorem child_state_contract (c : Config) (h : Legal c) (initial : Startup c)
    (input : Nat → Input c) (t : Nat) (lane : DualPolCmac.Lane) :
    (childState c initial input t lane).realAcc =
      BitVec.ofInt (DualPolCmac.componentWidth (childConfig c))
        (Cmac.specifiedSums (DualPolCmac.childConfig (childConfig c)) (initial.child lane)
          (DualPolCmac.childTrace (childConfig c) (specifiedChildTrace c initial input) lane) t).1 ∧
    (childState c initial input t lane).imagAcc =
      BitVec.ofInt (DualPolCmac.componentWidth (childConfig c))
        (Cmac.specifiedSums (DualPolCmac.childConfig (childConfig c)) (initial.child lane)
          (DualPolCmac.childTrace (childConfig c) (specifiedChildTrace c initial input) lane) t).2 := by
  unfold childState
  rw [wired_child_trace_contract c h, DualPolCmac.source_execution_refines_run]
  exact DualPolCmac.state_contract _ _ _ t lane

theorem forwarding_contract (c : Config) (h : Legal c) (initial : Startup c)
    (input : Nat → Input c) (t : Nat) :
    (execute c initial input (t + 1)).aDelOut = pastInput c input t ∧
    (execute c initial input (t + 1)).aNdelOut = (input t).aNdel ∧
    (execute c initial input (t + 1)).aEndOut = (input t).aEnd ∧
    (execute c initial input (t + 1)).rstOut = (input t).rst ∧
    (execute c initial input t).syncOut = (input t).sync1 := by
  rw [complete_contract c h, complete_contract c h]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem selection_contract (c : Config) (h : Legal c) (initial : Startup c)
    (input : Nat → Input c) (t : Nat) :
    (frontRun c initial input (t + 1)).registers.selected =
      if age (fun k => (input k).rst) t % period c < threshold c
        then (input t).aEnd else (input t).aNdel := by
  rw [front_contract c h]
  rfl

theorem reset_priority (c : Config) (initial : Startup c) (input : Nat → Input c)
    (t : Nat) (reset : (input t).rst = true) :
    (frontRun c initial input (t + 1)).count = 0 ∧
    (frontRun c initial input (t + 1)).registers.reset = true := by
  simp [frontRun, wired_front_step_refines, frontStep, countStep, reset]

theorem counter_exact (c : Config) (h : Legal c) (initial : Startup c)
    (input : Nat → Input c) (t : Nat) :
    (frontRun c initial input t).count = age (fun k => (input k).rst) t % period c ∧
    (frontRun c initial input t).count < period c ∧
    (frontRun c initial input t).count < 2 ^ counterWidth c := by
  rw [front_contract c h]
  have hb := Nat.mod_lt (age (fun k => (input k).rst) t) (period_positive c h)
  exact ⟨rfl, hb, Nat.lt_of_lt_of_le hb h.2.2.2.1⟩

theorem no_reset_age (t : Nat) : age (fun _ => false) t = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [age, ih]

theorem periodic_selection (c : Config) (h : Legal c) (initial : Startup c)
    (input : Nat → Input c) (quiet : ∀ t, (input t).rst = false) (t : Nat) :
    (frontRun c initial input (t + 1)).registers.selected =
      if t % period c < threshold c then (input t).aEnd else (input t).aNdel := by
  rw [selection_contract c h]
  have hr : (fun k => (input k).rst) = (fun _ => false) := funext quiet
  rw [hr, no_reset_age]

theorem zero_separation_selects_non_delayed (c : Config) (h : Legal c)
    (initial : Startup c) (input : Nat → Input c) (hz : c.antSep = 0) (t : Nat) :
    (frontRun c initial input (t + 1)).registers.selected = (input t).aNdel := by
  rw [selection_contract c h]
  simp [threshold, hz]

theorem large_separation_selects_end (c : Config) (h : Legal c)
    (initial : Startup c) (input : Nat → Input c) (he : period c ≤ threshold c) (t : Nat) :
    (frontRun c initial input (t + 1)).registers.selected = (input t).aEnd := by
  rw [selection_contract c h]
  have hp := Nat.mod_lt (age (fun k => (input k).rst) t) (period_positive c h)
  simp [Nat.lt_of_lt_of_le hp he]

/-- Origin labels are independent of the data payload. -/
inductive OperandSource where | delayed | nonDelayed | endData
  deriving DecidableEq

def delayedOrigin (c : Config) (t : Nat) : Option Nat :=
  if c.accLen + 1 ≤ t then some (t - (c.accLen + 1)) else none

def selectedOrigin (c : Config) (input : Nat → Input c) : Nat → Option (OperandSource × Nat)
  | 0 => none
  | t + 1 => some
      (if age (fun k => (input k).rst) t % period c < threshold c then .endData else .nonDelayed, t)

theorem delayed_delivery (c : Config) (h : Legal c) (initial : Startup c)
    (input : Nat → Input c) (n : Nat) :
    delayedOrigin c (n + c.accLen + 1) = some n ∧
    (execute c initial input (n + c.accLen + 1)).aDelOut = (input n).aDel := by
  constructor
  · simp [delayedOrigin]
  · rw [(forwarding_contract c h initial input (n + c.accLen)).1]
    simp [pastInput]

theorem forwarding_startup (c : Config) (h : Legal c) (initial : Startup c)
    (input : Nat → Input c) (t : Nat) (early : t < c.accLen) :
    (execute c initial input (t + 1)).aDelOut = 0 := by
  rw [(forwarding_contract c h initial input t).1]
  simp [pastInput, early]

theorem delayed_event_identity (c : Config) (i j : Nat) :
    i + c.accLen + 1 = j + c.accLen + 1 ↔ i = j := by omega

theorem delayed_event_order (c : Config) (i j : Nat) :
    i + c.accLen + 1 < j + c.accLen + 1 ↔ i < j := by omega

theorem delayed_origin_unique (c : Config) (t u n : Nat)
    (ht : delayedOrigin c t = some n) (hu : delayedOrigin c u = some n) : t = u := by
  unfold delayedOrigin at ht hu
  split at ht <;> try contradiction
  split at hu <;> try contradiction
  simp only [Option.some.injEq] at ht hu
  omega

theorem selected_event_identity (c : Config) (input : Nat → Input c) (i j : Nat) :
    selectedOrigin c input (i + 1) = selectedOrigin c input (j + 1) ↔ i = j := by
  constructor
  · intro h
    have hh := congrArg (fun x => x.map Prod.snd) h
    simpa [selectedOrigin] using hh
  · intro h; rw [h]

/-- Exact physical lane widths, packing, point and latency from accepted child. -/
theorem numerical_format (c : Config) :
    DualPolCmac.componentWidth (childConfig c) = c.nBits + c.nBits + 1 + Cmac.bitGrowth c.accLen ∧
    Cmac.outputPoint (DualPolCmac.childConfig (childConfig c)) = 2 * (c.nBits : Int) - 2 ∧
    DualPolCmac.latency (childConfig c) = c.multLatency + c.addLatency := by
  exact ⟨rfl, (DualPolCmac.child_format (childConfig c) rfl).2.2.1, rfl⟩

def boundaryStream (c : Config) (initial : Startup c) (input : Nat → Input c) : Nat → Bool :=
  DualPolCmac.specifiedReset (childConfig c) (specifiedChildTrace c initial input)

theorem valid_contract (c : Config) (h : Legal c) (initial : Startup c)
    (input : Nat → Input c) (t : Nat) :
    (execute c initial input (t + 2)).validOut =
      if boundaryStream c initial input t then true else (input t).validIn := by
  unfold execute
  rw [wired_assemble_refines, child_composition c h]
  exact DualPolCmac.valid_formula _ _ _ t

/-- Local output production is guaranteed for every reset and validity history;
no output-side promise is assumed and chain-valid cannot disguise local work. -/
theorem local_progress (c : Config) (h : Legal c) (initial : Startup c)
    (input : Nat → Input c) (deadline : Nat) :
    ∃ t, deadline < t ∧ t ≤ deadline + c.accLen ∧
      boundaryStream c initial input t = true ∧
      (execute c initial input (t + 2)).validOut = true := by
  obtain ⟨t, ht, hb, hr, hv⟩ := DualPolCmac.local_event_progress (childConfig c)
    initial.child (specifiedChildTrace c initial input) (length_positive c h) deadline
  refine ⟨t, ht, hb, ?_, ?_⟩
  · unfold boundaryStream
    rw [← DualPolCmac.reset_refines_specification]
    exact hr
  · unfold execute
    rw [child_composition c h]
    exact hv

def decodeOutput (c : Config) (output : Output c) (lane : DualPolCmac.Lane) : Int × Int :=
  DualPolCmac.decodeOutput (childConfig c) ⟨output.accOut, output.validOut⟩ lane

def pairedVisibility (c : Config) (initial : Startup c) (input : Nat → Input c)
    (t : Nat) (lane : DualPolCmac.Lane) : Int × Int :=
  DualPolCmac.inputVisibility (childConfig c) (specifiedChildTrace c initial input t) lane

def window (c : Config) (initial : Startup c) (input : Nat → Input c)
    (lane : DualPolCmac.Lane) (first length : Nat) : Int × Int :=
  (Cmac.History.intervalSum (fun t => (pairedVisibility c initial input t lane).1) first length,
   Cmac.History.intervalSum (fun t => (pairedVisibility c initial input t lane).2) first length)

/-- Arbitrary repeated resets: the latest child boundary identifies the exact
contributing input pair interval; no-wrap and window length are conclusions. -/
theorem arbitrary_reset_numerical (c : Config) (h : Legal c) (initial : Startup c)
    (input : Nat → Input c) (t first : Nat)
    (selected : DualPolCmac.resetStream (childConfig c) (specifiedChildTrace c initial input) t = true)
    (latest : Cmac.History.lastReset
      (DualPolCmac.resetStream (childConfig c) (specifiedChildTrace c initial input)) t = some first)
    (filled : DualPolCmac.latency (childConfig c) ≤ first) :
    0 < t - first ∧ t - first ≤ c.accLen ∧
    (execute c initial input (t + 2)).validOut = true ∧
    ∀ lane, decodeOutput c (execute c initial input (t + 2)) lane =
      window c initial input lane (first - DualPolCmac.latency (childConfig c)) (t - first) := by
  have hh := DualPolCmac.arbitrary_sync_decoded_contract (childConfig c) (child_legal c h)
    rfl initial.child (specifiedChildTrace c initial input) t first selected latest filled
  unfold execute
  rw [wired_assemble_refines, child_composition c h]
  exact hh

/-- Immutable graph output routes for all seven published ports. -/
theorem source_output_routes :
    driver "2:19#in:1" = "2:12#out:1" ∧ driver "2:20#in:1" = "2:13#out:1" ∧
    driver "2:21#in:1" = "2:14#out:1" ∧ driver "2:22#in:1" = "2:30#out:1" ∧
    driver "2:23#in:1" = "2:30#out:2" ∧ driver "2:24#in:1" = "2:11#out:1" ∧
    driver "2:25#in:1" = "2:7#out:1" := by decide


end CasperLean.BaselineTap


namespace CasperLean.BaselineTap
namespace Simulink
open Casper.Simulink

open Casper

def operands (c : Config) : Ports :=
  join (join (single (packed (inputWidth c)))
             (single (packed (inputWidth c))))
    (single (packed (inputWidth c)))

def inputs (c : Config) : Ports :=
  join (operands c) (join
    (single (packed (DualPolCmac.quadWidth (DualPolCmac.chainWordWidth (childConfig c)))))
    (join (single flagTy) (single flagTy)))

def outputs (c : Config) : Ports :=
  join (operands c) (join
    (single (packed (DualPolCmac.quadWidth (DualPolCmac.resultWordWidth (childConfig c)))))
    (join (single flagTy) (single flagTy)))

def encode (c : Config) (x : Stream (inputs c)) (t : Nat) : Input c :=
  let f := x t
  ⟨f.data (.inl (.inl (.inl ()))), f.data (.inl (.inl (.inr ()))), f.data (.inl (.inr ())),
   f.data (.inr (.inl ())), (f.data (.inr (.inr (.inl ())))).getLsbD 0,
   (f.data (.inr (.inr (.inr ())))).getLsbD 0, some ⟨flagTy, f.sync.toNat⟩⟩

def decode (c : Config) (y : Output c) : PortFrame (outputs c) :=
  ⟨Casper.Simulink.sumCase (Casper.Simulink.sumCase (Casper.Simulink.sumCase (fun _ => y.aDelOut) (fun _ => y.aNdelOut)) (fun _ => y.aEndOut))
    (Casper.Simulink.sumCase (fun _ => y.accOut) (Casper.Simulink.sumCase (fun _ => BitVec.ofBool y.validOut)
      (fun _ => BitVec.ofBool y.rstOut))), y.syncOut.any (·.bits == 1)⟩

def block (c : Config) (initial : Startup c) : SimulinkBlock (inputs c) (outputs c) :=
  ⟨fun x t => decode c (execute c initial (encode c x) t)⟩

theorem spec (c : Config) (h : Legal c) (initial : Startup c) :
    Spec (block c initial) (fun x t => decode c (specification c initial (encode c x) t)) :=
  fun x => funext fun t => congrArg (decode c)
    (complete_contract c h initial (encode c x) t)

theorem sync (c : Config) (h : Legal c) (initial : Startup c) :
    SyncContract (block c initial) 0 := by
  refine ⟨rfl, rfl, fun x => funext fun t => ?_⟩
  rw [spec c h initial x]
  change (some (HW.TV.mk flagTy (x t).sync.toNat)).any (·.bits == 1) = (x t).sync
  cases (x t).sync <;> rfl

end Simulink
end CasperLean.BaselineTap
