import CasperLean.Core.Ports
import CasperLean.Blocks.LastTapRealArithmetic

/-!
# Complete clocked model of `casper_library_pfbs/last_tap_real`

Pinned source: mlib_devel a56efef5066d816749dc5829c07173ad4dae4bdf,
casper_library/casper_library_pfbs.slx, SID 5, systems/system_5.xml.

This is an executable composition of the two Reinterpret primitives, full-width
signed Mult, and the independent sync Delay. Its interpreter is `runCircuit`
with `stateAfter`/`transition`; it does not claim to execute `Netlist.run`.
The contract uses direct input-clock indexing and signed integer arithmetic,
independently of the finite shift-register interpreter. Ghost event identifiers
distinguish equal payloads. They are not physical valid ports. Before fill the
modeled physical values are zero (an explicit `syncZero` for generic sync), while
ghost provenance is absent. Every clock accepts an input: sync is data, not reset,
enable, validity, backpressure, or a gate.
-/

namespace CasperLean.LastTapReal

universe u

/-- Source-level port and wiring metadata for the fixed composite circuit. -/
structure Graph where
  inputs : List (String × Nat)
  outputs : List (String × Nat)
  nodes : List (String × String)
  wires : List (String × Nat × String × Nat)
  attributes : List (String × String × String)
  multLatency : Nat
  syncLatency : Nat
  dataBinaryPoint : Nat
  coeffBinaryPoint : Nat
  useHDL : Bool
  useEmbedded : Bool
  deriving DecidableEq, Repr

/-- The represented topology; the two latency parameters have a single mask source. -/
def generatedGraph (c : Config) : Graph :=
  { inputs := [("din", 1), ("sync", 2), ("coeff", 3)]
    outputs := [("tap_out", 1), ("sync_out", 2)]
    nodes := [("Delay", "xbsIndex_r4/Delay"), ("Mult", "xbsIndex_r4/Mult"),
      ("Reinterpret", "xbsIndex_r4/Reinterpret"),
      ("Reinterpret1", "xbsIndex_r4/Reinterpret")]
    wires := [("din", 1, "Reinterpret1", 1), ("coeff", 1, "Reinterpret", 1),
      ("Reinterpret1", 1, "Mult", 1), ("Reinterpret", 1, "Mult", 2),
      ("Mult", 1, "tap_out", 1), ("sync", 1, "Delay", 1),
      ("Delay", 1, "sync_out", 1)]
    attributes := [("Delay", "en", "off"), ("Delay", "rst", "off"),
      ("Mult", "precision", "Full"), ("Mult", "en", "off"),
      ("Mult", "pipeline", "on"), ("Mult", "optimum_pipeline", "off"),
      ("Reinterpret", "force_arith_type", "on"),
      ("Reinterpret", "arith_type", "Signed  (2's comp)"),
      ("Reinterpret", "force_bin_pt", "on"),
      ("Reinterpret1", "force_arith_type", "on"),
      ("Reinterpret1", "arith_type", "Signed  (2's comp)"),
      ("Reinterpret1", "force_bin_pt", "on")]
    multLatency := c.latency
    syncLatency := c.latency
    dataBinaryPoint := c.dataBinPt
    coeffBinaryPoint := c.coeffBinPt
    useHDL := c.useHDL
    useEmbedded := c.useEmbedded }

/-- All public ports, reachable primitive kinds, and seven source wires. -/
theorem graph_structure (c : Config) :
    (generatedGraph c).inputs = [("din", 1), ("sync", 2), ("coeff", 3)] ∧
    (generatedGraph c).outputs = [("tap_out", 1), ("sync_out", 2)] ∧
    (generatedGraph c).nodes =
      [("Delay", "xbsIndex_r4/Delay"), ("Mult", "xbsIndex_r4/Mult"),
       ("Reinterpret", "xbsIndex_r4/Reinterpret"),
       ("Reinterpret1", "xbsIndex_r4/Reinterpret")] ∧
    (generatedGraph c).wires =
      [("din", 1, "Reinterpret1", 1), ("coeff", 1, "Reinterpret", 1),
       ("Reinterpret1", 1, "Mult", 1), ("Reinterpret", 1, "Mult", 2),
       ("Mult", 1, "tap_out", 1), ("sync", 1, "Delay", 1),
       ("Delay", 1, "sync_out", 1)] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Fixed precision/control choices and resolved parameter forwarding. -/
theorem child_parameters (c : Config) :
    (generatedGraph c).attributes =
      [("Delay", "en", "off"), ("Delay", "rst", "off"),
       ("Mult", "precision", "Full"), ("Mult", "en", "off"),
       ("Mult", "pipeline", "on"), ("Mult", "optimum_pipeline", "off"),
       ("Reinterpret", "force_arith_type", "on"),
       ("Reinterpret", "arith_type", "Signed  (2's comp)"),
       ("Reinterpret", "force_bin_pt", "on"),
       ("Reinterpret1", "force_arith_type", "on"),
       ("Reinterpret1", "arith_type", "Signed  (2's comp)"),
       ("Reinterpret1", "force_bin_pt", "on")] ∧
    (generatedGraph c).multLatency = c.latency ∧
    (generatedGraph c).syncLatency = c.latency ∧
    (generatedGraph c).dataBinaryPoint = c.dataBinPt ∧
    (generatedGraph c).coeffBinaryPoint = c.coeffBinPt ∧
    (generatedGraph c).useHDL = c.raw.useHDL ∧
    (generatedGraph c).useEmbedded = c.raw.useEmbedded := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

namespace Pipeline

/-- Exactly `delay` register cells, each initially without an input event. -/
def Registers (delay : Nat) (α : Type u) := Fin delay → Option α

def initial : Registers delay α := fun _ => none

/-- One clock edge shifts every cell, without a control or payload-dependent gate. -/
def shift (s : Registers delay α) (x : α) : Registers delay α := fun i =>
  if i.val = 0 then some x else s ⟨i.val - 1, by omega⟩

def states (delay : Nat) (input : Nat → α) : Nat → Registers delay α
  | 0 => initial
  | t + 1 => shift (states delay input t) (input t)

/-- Reading latency zero is combinational; positive latency reads the last cell. -/
def read (s : Registers delay α) (current : α) : Option α :=
  if h : delay = 0 then some current else s ⟨delay - 1, by omega⟩

/-- Closed state of every represented register after every arbitrary input prefix. -/
theorem states_closed (delay : Nat) (input : Nat → α) (t : Nat) (i : Fin delay) :
    states delay input t i =
      if i.val < t then some (input (t - 1 - i.val)) else none := by
  induction t generalizing i with
  | zero => simp [states, initial]
  | succ t ih =>
    by_cases hi : i.val = 0
    · simp [states, shift, hi]
    · simp only [states, shift, hi, ↓reduceIte]
      rw [ih]
      have htest : (i.val - 1 < t) ↔ (i.val < t + 1) := by omega
      have hindex : t - 1 - (i.val - 1) = t + 1 - 1 - i.val := by omega
      simp only [htest, hindex]

/-- The recursive registers implement the independent direct-index delay contract. -/
theorem read_states (delay : Nat) (input : Nat → α) (t : Nat) :
    read (states delay input t) (input t) =
      if delay ≤ t then some (input (t - delay)) else none := by
  by_cases hd : delay = 0
  · simp [read, hd]
  · simp only [read, hd, ↓reduceDIte]
    rw [states_closed]
    have htest : delay - 1 < t ↔ delay ≤ t := by omega
    have hindex : t - 1 - (delay - 1) = t - delay := by omega
    simp only [htest, hindex]

theorem states_prefix (delay : Nat) (a b : Nat → α) (n : Nat)
    (h : ∀ t, t < n → a t = b t) : states delay a n = states delay b n := by
  funext i
  rw [states_closed, states_closed]
  split
  · rw [h (n - 1 - i.val) (by omega)]
  · rfl

end Pipeline

/-- Physical inputs: upstream signedness/binary-point metadata is overwritten. -/
structure Input (c : Config) (σ : Type u) where
  din : TaggedWord c.dataWidth
  coeff : TaggedWord c.coeffWidth
  sync : σ

/-- The public typed output plus two ghost event-provenance observations. -/
structure Output (c : Config) (σ : Type u) where
  tapOut : TaggedWord c.outputWidth
  syncOut : σ
  dataEvent : Option Nat
  syncEvent : Option Nat

/-- The actual two-Reinterpret-to-Mult wiring, before registered latency. -/
def datapath (c : Config) (input : Input c σ) : BitVec c.outputWidth :=
  multiply c (reinterpret (generatedGraph c).dataBinaryPoint input.din).bits
    (reinterpret (generatedGraph c).coeffBinaryPoint input.coeff).bits

/-- Discharges both child reinterpretations and the full-precision multiplier. -/
theorem datapath_exact (c : Config) (input : Input c σ) :
    (datapath c input).toInt = input.din.bits.toInt * input.coeff.bits.toInt :=
  multiply_toInt c input.din.bits input.coeff.bits

theorem datapath_dyadic (c : Config) (input : Input c σ) :
    asDyadic c.outputBinPt (datapath c input) =
      (asDyadic c.dataBinPt input.din.bits).mul
        (asDyadic c.coeffBinPt input.coeff.bits) :=
  multiply_dyadic c input.din.bits input.coeff.bits

/-- Independent multiplier and sync registers, with a ghost event tag in each. -/
structure State (c : Config) (σ : Type u) where
  mult : Pipeline.Registers (generatedGraph c).multLatency (Nat × BitVec c.outputWidth)
  sync : Pipeline.Registers (generatedGraph c).syncLatency (Nat × σ)

def initialState (c : Config) : State c σ := ⟨Pipeline.initial, Pipeline.initial⟩

def transition (c : Config) (s : State c σ) (event : Nat) (input : Input c σ) : State c σ :=
  ⟨Pipeline.shift s.mult (event, datapath c input),
   Pipeline.shift s.sync (event, input.sync)⟩

/-- Execute both primitive state machines for the first `t` clocks. -/
def stateAfter (c : Config) (input : Nat → Input c σ) (t : Nat) : State c σ :=
  ⟨Pipeline.states (generatedGraph c).multLatency
      (fun n => (n, datapath c (input n))) t,
   Pipeline.states (generatedGraph c).syncLatency
      (fun n => (n, (input n).sync)) t⟩

theorem stateAfter_zero (c : Config) (input : Nat → Input c σ) :
    stateAfter c input 0 = initialState c := rfl

theorem stateAfter_succ (c : Config) (input : Nat → Input c σ) (t : Nat) :
    stateAfter c input (t + 1) = transition c (stateAfter c input t) t (input t) := rfl

/-- Read represented physical values; empty provenance cells decode to zero. -/
def observe (c : Config) (syncZero : σ) (s : State c σ) (t : Nat)
    (input : Input c σ) : Output c σ :=
  let product := Pipeline.read s.mult (t, datapath c input)
  let sync := Pipeline.read s.sync (t, input.sync)
  { tapOut := ⟨product.elim 0 Prod.snd, true, c.outputBinPt⟩
    syncOut := sync.elim syncZero Prod.snd
    dataEvent := product.map Prod.fst
    syncEvent := sync.map Prod.fst }

/-- Executable family entry point, with one mandatory input tuple on every clock. -/
def runCircuit (c : Config) (syncZero : σ) (input : Nat → Input c σ) (t : Nat) : Output c σ :=
  observe c syncZero (stateAfter c input t) t (input t)

/-- Public specification: direct clock indexing, signed arithmetic, and typed metadata. -/
def PublicContract (c : Config) (syncZero : σ) (input : Nat → Input c σ) (t : Nat)
    (output : Output c σ) : Prop :=
  output.tapOut.bits.toInt =
    (if c.latency ≤ t then
      (input (t - c.latency)).din.bits.toInt * (input (t - c.latency)).coeff.bits.toInt
     else 0) ∧
  output.syncOut = (if c.latency ≤ t then (input (t - c.latency)).sync else syncZero) ∧
  output.dataEvent = (if c.latency ≤ t then some (t - c.latency) else none) ∧
  output.syncEvent = (if c.latency ≤ t then some (t - c.latency) else none) ∧
  output.tapOut.signed = true ∧
  output.tapOut.binaryPoint = (c.raw.bitWidthIn + c.raw.coeffBitWidth - 2)

/-- All live state cells, including their source event identity, for arbitrary histories. -/
theorem state_contract (c : Config) (input : Nat → Input c σ) (t : Nat) :
    (∀ i : Fin c.latency, (stateAfter c input t).mult i =
      if i.val < t then some (t - 1 - i.val, datapath c (input (t - 1 - i.val))) else none) ∧
    (∀ i : Fin c.latency, (stateAfter c input t).sync i =
      if i.val < t then some (t - 1 - i.val, (input (t - 1 - i.val)).sync) else none) := by
  constructor <;> intro i <;> apply Pipeline.states_closed

/-- Startup describes physical zero and absent provenance separately. -/
theorem startup (c : Config) (syncZero : σ) (input : Nat → Input c σ) (t : Nat)
    (h : t < c.latency) :
    runCircuit c syncZero input t =
      ⟨⟨0, true, c.outputBinPt⟩, syncZero, none, none⟩ := by
  unfold runCircuit observe stateAfter
  rw [Pipeline.read_states, Pipeline.read_states]
  simp [generatedGraph, Nat.not_le.mpr h]

/-- At and after fill both independent pipelines select the identical source event. -/
theorem after_fill (c : Config) (syncZero : σ) (input : Nat → Input c σ) (t : Nat)
    (h : c.latency ≤ t) :
    runCircuit c syncZero input t =
      ⟨⟨datapath c (input (t - c.latency)), true, c.outputBinPt⟩,
       (input (t - c.latency)).sync, some (t - c.latency), some (t - c.latency)⟩ := by
  unfold runCircuit observe stateAfter
  rw [Pipeline.read_states, Pipeline.read_states]
  simp [generatedGraph, h]

/-- Complete public contract, quantified over every configuration, history, and clock. -/
theorem stream_contract (c : Config) (syncZero : σ) (input : Nat → Input c σ) (t : Nat) :
    PublicContract c syncZero input t (runCircuit c syncZero input t) := by
  unfold PublicContract
  by_cases h : c.latency ≤ t
  · rw [after_fill c syncZero input t h]
    simp [h, datapath_exact, Config.outputBinPt_eq_masks]
  · rw [startup c syncZero input t (by omega)]
    simp [h, Config.outputBinPt_eq_masks]

/-- No output event is lost: every input is delivered after exactly the configured clocks. -/
theorem delivery_after_latency (c : Config) (syncZero : σ) (input : Nat → Input c σ) (n : Nat) :
    runCircuit c syncZero input (n + c.latency) =
      ⟨⟨datapath c (input n), true, c.outputBinPt⟩,
       (input n).sync, some n, some n⟩ := by
  rw [after_fill c syncZero input (n + c.latency) (by omega)]
  simp

/-- Provenance is exact, including the absence of events during startup. -/
theorem event_identity (c : Config) (syncZero : σ) (input : Nat → Input c σ) (t n : Nat) :
    (runCircuit c syncZero input t).dataEvent = some n ↔ t = n + c.latency := by
  have h := (stream_contract c syncZero input t).2.2.1
  rw [h]
  split <;> simp_all <;> omega

/-- Two clocks carrying the same provenance are the same clock, even with equal payloads. -/
theorem no_duplication (c : Config) (syncZero : σ) (input : Nat → Input c σ)
    (t u n : Nat)
    (ht : (runCircuit c syncZero input t).dataEvent = some n)
    (hu : (runCircuit c syncZero input u).dataEvent = some n) : t = u := by
  have a := (event_identity c syncZero input t n).mp ht
  have b := (event_identity c syncZero input u n).mp hu
  omega

theorem no_reordering (c : Config) (syncZero : σ) (input : Nat → Input c σ)
    (t u n m : Nat)
    (ht : (runCircuit c syncZero input t).dataEvent = some n)
    (hu : (runCircuit c syncZero input u).dataEvent = some m) : t < u ↔ n < m := by
  have a := (event_identity c syncZero input t n).mp ht
  have b := (event_identity c syncZero input u m).mp hu
  omega

theorem sideband_alignment (c : Config) (syncZero : σ) (input : Nat → Input c σ) (t : Nat) :
    (runCircuit c syncZero input t).dataEvent = (runCircuit c syncZero input t).syncEvent := by
  have h := stream_contract c syncZero input t
  exact h.2.2.1.trans h.2.2.2.1.symm

/-- Combinational configurations have no startup bubble and transport arbitrary sync values. -/
theorem latency_zero (c : Config) (syncZero : σ) (input : Nat → Input c σ) (t : Nat)
    (h : c.latency = 0) :
    runCircuit c syncZero input t =
      ⟨⟨datapath c (input t), true, c.outputBinPt⟩, (input t).sync, some t, some t⟩ := by
  rw [after_fill c syncZero input t (by omega)]
  simp [h]

/-- Finite execution is an executable list of the first `clocks` observations. -/
def run (c : Config) (syncZero : σ) (input : Nat → Input c σ) (clocks : Nat) : List (Output c σ) :=
  (List.range clocks).map (runCircuit c syncZero input)

theorem run_length (c : Config) (syncZero : σ) (input : Nat → Input c σ) (clocks : Nat) :
    (run c syncZero input clocks).length = clocks := by simp [run]

/-- Outputs before a prefix boundary never depend on later inputs. -/
theorem prefix_consistency (c : Config) (syncZero : σ) (a b : Nat → Input c σ)
    (n : Nat) (h : ∀ t, t < n → a t = b t) :
    ∀ t, t < n → runCircuit c syncZero a t = runCircuit c syncZero b t := by
  intro t ht
  by_cases hd : c.latency ≤ t
  · rw [after_fill c syncZero a t hd, after_fill c syncZero b t hd]
    rw [h (t - c.latency) (by omega)]
  · rw [startup c syncZero a t (by omega), startup c syncZero b t (by omega)]

theorem state_prefix_consistency (c : Config) (a b : Nat → Input c σ)
    (n : Nat) (h : ∀ t, t < n → a t = b t) : stateAfter c a n = stateAfter c b n := by
  have hm : ∀ t, t < n → (t, datapath c (a t)) = (t, datapath c (b t)) := by
    intro t ht; rw [h t ht]
  have hs : ∀ t, t < n → (t, (a t).sync) = (t, (b t).sync) := by
    intro t ht; rw [h t ht]
  unfold stateAfter
  rw [Pipeline.states_prefix _ _ _ n hm, Pipeline.states_prefix _ _ _ n hs]

/-- Draining a finite input window requires clock service through its last latency. -/
theorem drain (c : Config) (syncZero : σ) (input : Nat → Input c σ) (count : Nat) :
    ∀ n, n < count → n + c.latency < count + c.latency ∧
      (runCircuit c syncZero input (n + c.latency)).dataEvent = some n ∧
      (runCircuit c syncZero input (n + c.latency)).syncOut = (input n).sync := by
  intro n hn
  rw [delivery_after_latency]
  exact ⟨by omega, rfl, rfl⟩

/-- Nonvacuity for every configuration, including one-bit words and arbitrary sync history. -/
def productiveInput (c : Config) (sync : Nat → σ) (t : Nat) : Input c σ :=
  ⟨⟨BitVec.allOnes c.dataWidth, false, -7⟩,
   ⟨BitVec.allOnes c.coeffWidth, false, 19⟩, sync t⟩

theorem productive_history (c : Config) (syncZero : σ) (sync : Nat → σ) (n : Nat) :
    (runCircuit c syncZero (productiveInput c sync) (n + c.latency)).tapOut.bits.toInt = 1 ∧
    (runCircuit c syncZero (productiveInput c sync) (n + c.latency)).syncOut = sync n ∧
    (runCircuit c syncZero (productiveInput c sync) (n + c.latency)).dataEvent = some n := by
  rw [delivery_after_latency]
  simp only [datapath_exact, productiveInput]
  rw [BitVec.toInt_allOnes, BitVec.toInt_allOnes]
  simp [c.dataWidth_pos, c.coeffWidth_pos]

/-- A sync low value transports a nonzero product; it never gates the datapath. -/
theorem sync_not_enable (c : Config) (n : Nat) :
    (runCircuit c false (productiveInput c (fun _ => false))
      (n + c.latency)).tapOut.bits.toInt = 1 ∧
    (runCircuit c false (productiveInput c (fun _ => false))
      (n + c.latency)).dataEvent = some n := by
  have h := productive_history c false (fun _ => false) n
  exact ⟨h.1, h.2.2⟩

/-- A parameterized witness distinguishes zero latency from any positive latency. -/
theorem positive_latency_startup_witness (c : Config) (h : 0 < c.latency) :
    (runCircuit c false (productiveInput c (fun _ => true)) 0).dataEvent = none ∧
    (runCircuit c false (productiveInput c (fun _ => true)) c.latency).dataEvent = some 0 ∧
    (runCircuit c false (productiveInput c (fun _ => true)) c.latency).tapOut.bits.toInt = 1 := by
  rw [startup c false (productiveInput c (fun _ => true)) 0 h]
  have hp := productive_history c false (fun _ => true) 0
  simpa using And.intro hp.2.2 hp.1

/-- Retyping across implementation choices preserves every incoming bit and metadata field. -/
def Input.withImplementation (input : Input c σ) (hdl embedded : Bool) :
    Input (c.withImplementation hdl embedded) σ :=
  ⟨input.din, input.coeff, input.sync⟩

def Output.withImplementation (output : Output c σ) (hdl embedded : Bool) :
    Output (c.withImplementation hdl embedded) σ :=
  ⟨output.tapOut, output.syncOut, output.dataEvent, output.syncEvent⟩

/-- All four multiplier implementation choices have the same represented clocked behavior. -/
theorem implementation_invariant (c : Config) (syncZero : σ)
    (input : Nat → Input c σ) (hdl embedded : Bool) (t : Nat) :
    runCircuit (c.withImplementation hdl embedded) syncZero
      (fun n => (input n).withImplementation hdl embedded) t =
      (runCircuit c syncZero input t).withImplementation hdl embedded := by
  by_cases h : c.latency ≤ t
  · rw [after_fill (c.withImplementation hdl embedded) syncZero _ t h,
      after_fill c syncZero input t h]
    rfl
  · have hlt : t < c.latency := by omega
    rw [startup (c.withImplementation hdl embedded) syncZero _ t hlt,
      startup c syncZero input t hlt]
    rfl

end CasperLean.LastTapReal

namespace CasperLean.LastTapReal
namespace Simulink
open Casper.Simulink

def inputs (c : Config) : Ports :=
  join (single (packed c.dataWidth)) (single (packed c.coeffWidth))

def outputs (c : Config) : Ports := single (signedTy c.outputWidth c.outputBinPt)

def encode (c : Config) (x : Stream (inputs c)) (t : Nat) : Input c Bool :=
  ⟨⟨(x t).data (.inl ()), false, 0⟩, ⟨(x t).data (.inr ()), false, 0⟩, (x t).sync⟩

def block (c : Config) : SimulinkBlock (inputs c) (outputs c) :=
  ⟨fun x t =>
    let y := runCircuit c false (encode c x) t
    ⟨fun _ => y.tapOut.bits, y.syncOut⟩⟩

theorem spec (c : Config) (x : Stream (inputs c)) (t : Nat) :
    (((block c).run x t).data ()).toInt =
      if c.latency ≤ t then
        ((x (t - c.latency)).data (.inl ())).toInt * ((x (t - c.latency)).data (.inr ())).toInt
      else 0 :=
  (stream_contract c false (encode c x) t).1

theorem sync (c : Config) : SyncContract (block c) c.latency :=
  ⟨rfl, rfl, fun x => funext fun t => (stream_contract c false (encode c x) t).2.1⟩

end Simulink
end CasperLean.LastTapReal
