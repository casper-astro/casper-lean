import CasperLean.Core.Ports
import CasperLean.Blocks.FftBiplexReal4xModel
import CasperLean.Blocks.BiRealUnscr4xEncoding
import CasperLean.Blocks.DelayBramFamilyContract

/-!
Independent public contract for the parent represented circuit. The relation
uses quotient/remainder packing fields, the accepted core cascade contract,
the independent accepted unscrambler wire/history contract, and the literal
MSB-relative output field specification. It never invokes the parent execute
function or the executable parent packing/slicing functions.

The complete theorem covers every resolved configuration, coefficient/policy
environment, and unbounded input history. It does not assert an ideal DFT,
global event conservation through arbitrary resynchronization, or alignment
of core overflow with the later unscrambler outputs.
-/
namespace Casper.Blocks.FftBiplexReal4x

open Casper.HW

/-- Independent requirements indexed by a stream within a group. All ports
are one-based. Data and packer node coordinates are zero-based. -/
def requiredGroup (g : Nat) : List SourceWire :=
  [(⟨.dataIn (4*g),1⟩, ⟨.pack (2*g),1⟩),
   (⟨.dataIn (4*g+1),1⟩, ⟨.pack (2*g),2⟩),
   (⟨.pack (2*g),1⟩, ⟨.evenBus,g+1⟩),
   (⟨.dataIn (4*g+2),1⟩, ⟨.pack (2*g+1),1⟩),
   (⟨.dataIn (4*g+3),1⟩, ⟨.pack (2*g+1),2⟩),
   (⟨.pack (2*g+1),1⟩, ⟨.oddBus,g+1⟩),
   (⟨.debus 0,g+1⟩, ⟨.dataOut (4*g),1⟩),
   (⟨.debus 1,g+1⟩, ⟨.dataOut (4*g+1),1⟩),
   (⟨.debus 2,g+1⟩, ⟨.dataOut (4*g+2),1⟩),
   (⟨.debus 3,g+1⟩, ⟨.dataOut (4*g+3),1⟩)]

def requiredGraph (p : Parameters) : Graph :=
  if p.nInputs = 0 ∨ p.fftSize = 0 then ⟨[],[],[],[]⟩ else
  let n := p.nInputs.toNat
  ⟨[.sync, .shift, .syncOut, .overflow, .evenBus, .oddBus, .core, .unscr,
    .debus 0,.debus 1,.debus 2,.debus 3] ++ (List.range n).flatMap (fun g =>
      [.pack (2*g),.pack (2*g+1),.dataIn (4*g),.dataOut (4*g),
       .dataIn (4*g+1),.dataOut (4*g+1),.dataIn (4*g+2),.dataOut (4*g+2),
       .dataIn (4*g+3),.dataOut (4*g+3)]) ++ (if p.async then [.enable,.valid] else []),
   [(⟨.sync,1⟩,⟨.core,1⟩),(⟨.shift,1⟩,⟨.core,2⟩),
    (⟨.evenBus,1⟩,⟨.core,3⟩),(⟨.oddBus,1⟩,⟨.core,4⟩),
    (⟨.core,1⟩,⟨.unscr,1⟩),(⟨.core,2⟩,⟨.unscr,2⟩),(⟨.core,3⟩,⟨.unscr,3⟩),
    (⟨.core,4⟩,⟨.overflow,1⟩),(⟨.unscr,1⟩,⟨.syncOut,1⟩),
    (⟨.unscr,2⟩,⟨.debus 0,1⟩),(⟨.unscr,3⟩,⟨.debus 1,1⟩),
    (⟨.unscr,4⟩,⟨.debus 2,1⟩),(⟨.unscr,5⟩,⟨.debus 3,1⟩)] ++
    (List.range n).flatMap requiredGroup ++
    (if p.async then [(⟨.enable,1⟩,⟨.core,5⟩),(⟨.core,5⟩,⟨.unscr,4⟩),
      (⟨.unscr,6⟩,⟨.valid,1⟩)] else []),
   [(.sync,1),(.shift,2)] ++ (List.range (4*n)).map (fun k => (.dataIn k,3+k)) ++
    (if p.async then [(.enable,4*n+3)] else []),
   [(.syncOut,1)] ++ (List.range (4*n)).map (fun k => (.dataOut k,2+k)) ++
    [(.overflow,4*n+2)] ++ (if p.async then [(.valid,4*n+3)] else [])⟩

theorem generated_graph_complete (p : Parameters) :
    generatedGraph p = requiredGraph p := by
  by_cases h : p.nInputs = 0 ∨ p.fftSize = 0 <;>
    simp only [generatedGraph, sourceNodes, sourceWires, inputPorts, outputPorts,
      requiredGraph, h, ↓reduceIte] <;> rfl

def sliceSpecification (c : Config) (group : Nat) :
    Except Nat Nat → Except Nat (Option TV)
  | .error diagnostic => .error diagnostic
  | .ok bits => .ok (Packing.fieldSpecification c.outputWidth group
      (some ⟨{ w := c.unscr.mirror.totalWidth }, bits⟩))

/-- A destination has a unique driver in the source edge table. Values at
both named endpoints agree, after the indicated boundary conversion. -/
def EdgeRouted {α : Type} (edges : List SourceWire) (src dst : SourcePort)
    (driver receiver : α) : Prop :=
  edges.filter (fun edge => edge.2 == dst) = [(src, dst)] ∧ receiver = driver

def CoreInputRouting (async : Bool) (x : Input) (bus : Bool → TV)
    (i : BiplexCoreFamily.Input) : Prop :=
  EdgeRouted fixedWires ⟨.sync, 1⟩ ⟨.core, 1⟩ x.sync i.sync ∧
  EdgeRouted fixedWires ⟨.shift, 1⟩ ⟨.core, 2⟩ x.shift i.shift ∧
  EdgeRouted fixedWires ⟨.evenBus, 1⟩ ⟨.core, 3⟩ (bus false).bits i.pol1 ∧
  EdgeRouted fixedWires ⟨.oddBus, 1⟩ ⟨.core, 4⟩ (bus true).bits i.pol2 ∧
  (async = true → EdgeRouted asyncWires ⟨.enable, 1⟩ ⟨.core, 5⟩ x.enable i.enable)

def UnscrInputRouting (async : Bool) (o : BiplexCoreFamily.StageOutput)
    (i : Casper.BiRealUnscr4x.Inputs) (t : Nat) : Prop :=
  EdgeRouted fixedWires ⟨.core, 1⟩ ⟨.unscr, 1⟩ (o.sync.getD false) (i.sync t) ∧
  EdgeRouted fixedWires ⟨.core, 2⟩ ⟨.unscr, 2⟩ (BiplexCoreFamily.wordBits o.plus) (i.even t) ∧
  EdgeRouted fixedWires ⟨.core, 3⟩ ⟨.unscr, 3⟩ (BiplexCoreFamily.wordBits o.minus) (i.odd t) ∧
  (async = true → EdgeRouted asyncWires ⟨.core, 5⟩ ⟨.unscr, 4⟩
    ((o.valid.getD none).getD false) (i.en t))

/-- Each literal graph edge identifies the public port recovered by the
quotient or remainder of its packer's actual output word. -/
theorem numbered_pair_routing (g width : Nat) (input : Nat → Nat) (positive : 0 < width) :
    let even := (Packing.pairWord width input false g).bits
    let odd := (Packing.pairWord width input true g).bits
    (((⟨.dataIn (4 * g), 1⟩, ⟨.pack (2 * g), 1⟩) ∈ groupInputWires g) ∧
      even / 2 ^ width = input (4 * g) % 2 ^ width) ∧
    (((⟨.dataIn (4 * g + 1), 1⟩, ⟨.pack (2 * g), 2⟩) ∈ groupInputWires g) ∧
      even % 2 ^ width = input (4 * g + 1) % 2 ^ width) ∧
    (((⟨.dataIn (4 * g + 2), 1⟩, ⟨.pack (2 * g + 1), 1⟩) ∈ groupInputWires g) ∧
      odd / 2 ^ width = input (4 * g + 2) % 2 ^ width) ∧
    (((⟨.dataIn (4 * g + 3), 1⟩, ⟨.pack (2 * g + 1), 2⟩) ∈ groupInputWires g) ∧
      odd % 2 ^ width = input (4 * g + 3) % 2 ^ width) := by
  obtain ⟨er, ei, orEdge, oi⟩ := source_input_pairs g
  have even := Packing.pair_word_contract width input false g positive
  have odd := Packing.pair_word_contract width input true g positive
  exact ⟨⟨er, even.2.2.2.1⟩, ⟨ei, even.2.2.1⟩, ⟨orEdge, odd.2.2.2.1⟩, ⟨oi, odd.2.2.1⟩⟩

theorem core_input_routing (c : Config) (input : Inputs) (t : Nat) :
    CoreInputRouting c.source.async (input t) (inputBuses c input t) (coreInput c input t) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩

theorem unscr_input_routing (async : Bool) (trace : BiplexCoreFamily.Trace) (t : Nat) :
    UnscrInputRouting async (trace.values t) (History.coreOutputInputs trace) t :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩

structure SourceContract (c : Config) (environment : Environment c)
    (input : Inputs) (wires : Wires c) : Prop where
  inputPacking : ∀ time odd, Packing.InputPackingContract c.lanes c.inputWidth
    (input time).data odd (wires.buses time odd)
  coreRouting : ∀ t, CoreInputRouting c.source.async (input t) (wires.buses t) (wires.coreInputs t)
  coreContract : BiplexCoreFamily.FamilyContract c.core environment wires.coreInputs wires.core
  unscrRouting : ∀ t, UnscrInputRouting c.source.async (wires.core.values t) wires.unscrInputs t
  unscrContract : Casper.BiRealUnscr4x.SourceContract c.unscr wires.unscrInputs wires.unscr
  syncOutput : ∀ t, EdgeRouted fixedWires ⟨.unscr, 1⟩ ⟨.syncOut, 1⟩
    (wires.unscr.outputs t).sync (wires.outputs t).sync
  dataOutput : ∀ (t : Nat) (port : OutputPort c), EdgeRouted fixedWires
    ⟨.unscr, (streamOf port).val + 2⟩ ⟨.debus (streamOf port).val, 1⟩
    (sliceSpecification c (groupOf port) ((wires.unscr.outputs t).data (streamOf port)).value)
    ((wires.outputs t).data port)
  overflowOutput : ∀ t, EdgeRouted fixedWires ⟨.core, 4⟩ ⟨.overflow, 1⟩
    (wires.core.values t).overflow (wires.outputs t).overflow
  validOutput : ∀ t, (wires.outputs t).valid = (wires.unscr.outputs t).valid ∧
    (c.source.async = true → EdgeRouted asyncWires ⟨.unscr, 6⟩ ⟨.valid, 1⟩
      (wires.unscr.outputs t).valid (wires.outputs t).valid)

private theorem debus_driver : ∀ stream : Fin 4,
    fixedWires.filter (fun edge => edge.2 == ⟨.debus stream.val, 1⟩) =
      [(⟨.unscr, stream.val + 2⟩, ⟨.debus stream.val, 1⟩)] := by decide

theorem slice_value_specification (c : Config) (group : Nat) (value : Except Nat Nat) :
    sliceValue c group value = sliceSpecification c group value := by
  cases value with
  | error diagnostic => rfl
  | ok bits =>
      change Except.ok (Packing.extract c.outputWidth group
        (some ⟨{ w := c.unscr.mirror.totalWidth }, bits⟩)) =
          Except.ok (Packing.fieldSpecification c.outputWidth group
            (some ⟨{ w := c.unscr.mirror.totalWidth }, bits⟩))
      exact congrArg Except.ok (Packing.extract_specification _ _ _)

/-- All child correctness facts are proved conclusions. The environment stores
only resolved numerical coefficient data and primitive selector policies. -/
theorem complete_contract (c : Config) (environment : Environment c) (input : Inputs) :
    SourceContract c environment input (execute c environment input) := by
  constructor
  · intro time odd
    exact Packing.input_packing_contract c.lanes c.inputWidth (input time).data odd
      c.input_width_positive
  · exact core_input_routing c input
  · exact BiplexCoreFamily.family_contract c.core environment (coreInput c input)
  · exact unscr_input_routing c.source.async (coreExecution c environment input)
  · exact Casper.BiRealUnscr4x.complete_contract c.unscr (unscrInput c environment input)
  · exact fun _ => ⟨rfl, rfl⟩
  · exact fun _ port => ⟨debus_driver (streamOf port), slice_value_specification c (groupOf port) _⟩
  · exact fun _ => ⟨rfl, rfl⟩
  · exact fun _ => ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩

theorem resolved_source_contract (p : Parameters) (c : Config)
    (resolved : compile p = .live c) (environment : Environment c) (input : Inputs) :
    c.source = p ∧ SourceContract c environment input (execute c environment input) :=
  ⟨compile_source p c resolved, complete_contract c environment input⟩

theorem public_data_specification (c : Config) (environment : Environment c)
    (input : Inputs) (time : Nat) (port : OutputPort c) :
    (run c environment input time).data port =
      sliceSpecification c (groupOf port)
        ((Casper.BiRealUnscr4x.run c.unscr (unscrInput c environment input) time).data
          (streamOf port)).value :=
  ((complete_contract c environment input).dataOutput time port).2

def validLatency (c : Config) (environment : Environment c) : Nat :=
  History.coreValidLatency c.core environment + Casper.BiRealUnscr4x.validLatency c.unscr

/-- Every original input clock has this exact final valid-delivery clock after
fill. Arbitrary preceding stalls and synchronization histories are included. -/
theorem public_valid_delivery (c : Config) (environment : Environment c)
    (input : Inputs) (event : Nat) :
    (run c environment input (event + validLatency c environment)).valid =
      if c.unscr.mirror.async then
        some (if c.source.async then (input event).enable else true) else none := by
  change (Casper.BiRealUnscr4x.run c.unscr
    (History.coreOutputInputs (BiplexCoreFamily.execute c.core environment (coreInput c input)))
    (event + (History.coreValidLatency c.core environment +
      Casper.BiRealUnscr4x.validLatency c.unscr))).valid = _
  rw [← Nat.add_assoc]
  simpa only [c.core_async, coreInput, wireCore] using
    History.composed_valid_delivery c.core environment (coreInput c input) c.unscr
      (mode_agreement c) event

/-- Parent-facing visibility and value: synchronous mode has no dvalid port;
asynchronous mode reports the original public enable at this exact age. -/
theorem source_valid_delivery (c : Config) (environment : Environment c)
    (input : Inputs) (event : Nat) :
    (run c environment input (event + validLatency c environment)).valid =
      if c.source.async then some (input event).enable else none := by
  rw [public_valid_delivery, c.mirror_async]
  cases c.source.async <;> rfl

theorem public_valid_port_shape (c : Config) (environment : Environment c)
    (input : Inputs) (time : Nat) :
    (run c environment input time).valid.isSome = c.source.async := by
  change (Casper.BiRealUnscr4x.run c.unscr (unscrInput c environment input) time).valid.isSome = _
  rw [Casper.BiRealUnscr4x.valid_timing, c.mirror_async]
  cases c.source.async <;> rfl

theorem valid_delivery_no_duplication (c : Config) (environment : Environment c)
    (first second : Nat)
    (same : first + validLatency c environment = second + validLatency c environment) :
    first = second := by omega

theorem valid_delivery_preserves_order (c : Config) (environment : Environment c)
    (first second : Nat) :
    first + validLatency c environment < second + validLatency c environment ↔ first < second := by
  omega

/-- Whether this requested parent Slice fits the actual child word. Width
mismatches are a source fact and are not hidden by padding the upstream bus. -/
def fieldFits (c : Config) (group : Nat) : Prop :=
  group * (2 * c.outputWidth) + 2 * c.outputWidth ≤ c.unscr.mirror.totalWidth

instance (c : Config) (group : Nat) : Decidable (fieldFits c group) := inferInstanceAs
  (Decidable (group * (2 * c.outputWidth) + 2 * c.outputWidth ≤ c.unscr.mirror.totalWidth))

theorem source_field_fit_classification (c : Config) (group : Nat) :
    fieldFits c group ↔ group * (2 * c.outputWidth) + 2 * c.outputWidth ≤
      2 * c.lanes *
        (Casper.BiRealUnscr4x.effectiveWidth (unscrParameters c.source)).toNat := by
  unfold fieldFits
  rw [c.child_bus_width]

theorem all_fields_fit_of_aligned_width (c : Config)
    (aligned : Casper.BiRealUnscr4x.effectiveWidth (unscrParameters c.source) =
      outputComponentWidth c.source) (port : OutputPort c) :
    fieldFits c (groupOf port) := by
  have group := output_group_in_range c port
  unfold fieldFits
  rw [c.child_bus_width, aligned]
  change groupOf port * (2 * c.outputWidth) + 2 * c.outputWidth ≤
    2 * c.lanes * c.outputWidth
  calc
    groupOf port * (2 * c.outputWidth) + 2 * c.outputWidth =
        (groupOf port + 1) * (2 * c.outputWidth) := by
      rw [Nat.add_mul, Nat.one_mul]
    _ ≤ c.lanes * (2 * c.outputWidth) :=
      Nat.mul_le_mul_right _ (by omega)
    _ = 2 * c.lanes * c.outputWidth := by ac_rfl

theorem fixed_fields_fit (c : Config) (fixed : floating c.source = false)
    (port : OutputPort c) : fieldFits c (groupOf port) :=
  all_fields_fit_of_aligned_width c (fixed_child_component_width c.source fixed) port

theorem aligned_float_fields_fit (c : Config) (floatMode : floating c.source = true)
    (aligned : inputComponentWidth c.source = outputComponentWidth c.source)
    (port : OutputPort c) : fieldFits c (groupOf port) :=
  all_fields_fit_of_aligned_width c
    ((floating_child_component_width c.source floatMode).trans aligned) port

theorem slice_diagnostic_preserved (c : Config) (group diagnostic : Nat) :
    sliceValue c group (.error diagnostic) = .error diagnostic := rfl

theorem live_unscr_outputs_ok (c : Config) (environment : Environment c)
    (input : Inputs) (time : Nat) (stream : Casper.BiRealUnscr4x.Stream) :
    ∃ bits, (((execute c environment input).unscr.outputs time).data stream).value = .ok bits ∧
      bits < 2 ^ c.unscr.mirror.totalWidth :=
  (Casper.BiRealUnscr4x.productive_history c.unscr
    (unscrInput c environment input) 0).2 stream time

theorem public_present_metadata (c : Config) (environment : Environment c)
    (input : Inputs) (time : Nat) (port : OutputPort c) (word : TV)
    (present : (run c environment input time).data port = .ok (some word)) :
    word.ty = { w := 2 * c.outputWidth } ∧ word.bits < 2 ^ (2 * c.outputWidth) := by
  change sliceValue c (groupOf port)
    ((Casper.BiRealUnscr4x.run c.unscr (unscrInput c environment input) time).data
      (streamOf port)).value = .ok (some word) at present
  cases value : ((Casper.BiRealUnscr4x.run c.unscr
      (unscrInput c environment input) time).data (streamOf port)).value with
  | error diagnostic => simp [sliceValue, Except.map, value] at present
  | ok bits =>
      have extracted : Packing.extract c.outputWidth (groupOf port)
          (some (childWord c bits)) = some word := by
        simpa [sliceValue, Except.map, value] using present
      exact Packing.extract_word_metadata _ _ _ _ extracted

theorem public_unsigned_binary_point_zero (c : Config) (environment : Environment c)
    (input : Inputs) (time : Nat) (port : OutputPort c) (word : TV)
    (present : (run c environment input time).data port = .ok (some word)) :
    word.ty.w = 2 * c.outputWidth ∧ word.ty.arith = .unsigned ∧
      word.ty.bp = 0 ∧ word.ty.bool = false := by
  rw [(public_present_metadata c environment input time port word present).1]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Every supported unscrambler configuration produces a numerical bus at
every clock. Parent optional absence is exactly a Slice-width overrun, not an
invented physical-valid signal. Startup and all stall histories are covered. -/
theorem public_field_coverage (c : Config) (environment : Environment c)
    (input : Inputs) (time : Nat) (port : OutputPort c) :
    ∃ word : Option TV, (run c environment input time).data port = .ok word ∧
      word.isSome = decide (fieldFits c (groupOf port)) := by
  obtain ⟨bits, value, _⟩ :=
    (Casper.BiRealUnscr4x.productive_history c.unscr
      (unscrInput c environment input) 0).2 (streamOf port) time
  refine ⟨Packing.extract c.outputWidth (groupOf port) (some (childWord c bits)), ?_, ?_⟩
  · change sliceValue c (groupOf port)
      ((Casper.BiRealUnscr4x.run c.unscr (unscrInput c environment input) time).data
        (streamOf port)).value = _
    simp [sliceValue, Except.map, value]
  · exact Packing.extract_coverage _ _ _

theorem fitting_output_produces_word (c : Config) (environment : Environment c)
    (input : Inputs) (time : Nat) (port : OutputPort c)
    (fits : fieldFits c (groupOf port)) :
    ∃ word : TV, (run c environment input time).data port = .ok (some word) ∧
      word.ty = { w := 2 * c.outputWidth } ∧ word.bits < 2 ^ (2 * c.outputWidth) := by
  obtain ⟨word, value, present⟩ := public_field_coverage c environment input time port
  cases word with
  | none => simp [fits] at present
  | some word =>
      exact ⟨word, value, public_present_metadata c environment input time port word value⟩

theorem overrun_output_is_missing (c : Config) (environment : Environment c)
    (input : Inputs) (time : Nat) (port : OutputPort c)
    (overrun : ¬ fieldFits c (groupOf port)) :
    (run c environment input time).data port = .ok none := by
  obtain ⟨word, value, present⟩ := public_field_coverage c environment input time port
  cases word with
  | none => exact value
  | some word => simp [overrun] at present

theorem public_sync_history (c : Config) (environment : Environment c)
    (input : Inputs) (time : Nat) :
    (run c environment input time).sync =
      Casper.BiRealUnscr4x.Controls.tapSpec c.unscr.mirror.totalLatency false
        (fun event => if Casper.BiRealUnscr4x.asynchronous c.unscr.raw then
          Casper.BiRealUnscr4x.syncSpecification c.unscr
            (Casper.BiRealUnscr4x.execute c.unscr (unscrInput c environment input)).front
            (Casper.BiRealUnscr4x.execute c.unscr (unscrInput c environment input)).hilberts event &&
          (Casper.BiRealUnscr4x.execute c.unscr (unscrInput c environment input)).hilberts.enable event
        else Casper.BiRealUnscr4x.syncSpecification c.unscr
          (Casper.BiRealUnscr4x.execute c.unscr (unscrInput c environment input)).front
          (Casper.BiRealUnscr4x.execute c.unscr (unscrInput c environment input)).hilberts event) time :=
  Casper.BiRealUnscr4x.sync_timing c.unscr (unscrInput c environment input) time

theorem unscr_arithmetic_history (c : Config) (environment : Environment c)
    (input : Inputs) (time : Nat) :
    let wires := (execute c environment input).unscr
    wires.hilberts.first time = Casper.BiRealUnscr4x.arithmeticSpecification c.unscr
      (fun event => wires.muxes.mux event 0) (fun event => wires.muxes.mux event 1) time ∧
    wires.hilberts.second time = Casper.BiRealUnscr4x.arithmeticSpecification c.unscr
      (fun event => wires.muxes.mux event 2) (fun event => wires.muxes.mux event 3) time :=
  ⟨(complete_contract c environment input).unscrContract.firstHilbert time,
    (complete_contract c environment input).unscrContract.secondHilbert time⟩

/-- Exact event identity adds the parent output-group identity to the complete
accepted unscrambler route. Equal payload values are irrelevant. -/
structure PublicEvent where
  group : Nat
  child : Casper.BiRealUnscr4x.Identity.PublicEvents
  deriving DecidableEq

def publicIdentity (c : Config) (environment : Environment c) (input : Inputs)
    (port : OutputPort c) (time : Nat) : Option PublicEvent :=
  if fieldFits c (groupOf port) then
    (Casper.BiRealUnscr4x.Identity.publicIdentity c.unscr
      (unscrInput c environment input) (streamOf port) time).map
      (fun child => ⟨groupOf port, child⟩)
  else none

theorem public_identity_parts (c : Config) (environment : Environment c)
    (input : Inputs) (port : OutputPort c) (time : Nat) (event : PublicEvent)
    (identified : publicIdentity c environment input port time = some event) :
    fieldFits c (groupOf port) ∧ event.group = groupOf port ∧
      Casper.BiRealUnscr4x.Identity.publicIdentity c.unscr
        (unscrInput c environment input) (streamOf port) time = some event.child := by
  unfold publicIdentity at identified
  split at identified
  next fits =>
    obtain ⟨child, present, equality⟩ := Casper.BiRealUnscr4x.Identity.map_some _ _ _ identified
    cases equality
    exact ⟨fits, rfl, present⟩
  next => cases identified

theorem public_identity_contract (c : Config) (environment : Environment c)
    (input : Inputs) (port : OutputPort c) (time : Nat) (event : PublicEvent)
    (identified : publicIdentity c environment input port time = some event) :
    event.group < c.lanes ∧
    Casper.BiRealUnscr4x.Identity.Admitted c.unscr
      (unscrInput c environment input) event.child.component.pair ∧
    event.child.mirror.stream = streamOf port ∧
    (run c environment input time).data port = sliceSpecification c event.group
      (Casper.BiRealUnscr4x.Identity.publicValue c.unscr
        (unscrInput c environment input) event.child) := by
  obtain ⟨_, group, childIdentity⟩ :=
    public_identity_parts c environment input port time event identified
  have child := Casper.BiRealUnscr4x.Identity.publicIdentity_correct c.unscr
    (unscrInput c environment input) (streamOf port) time event.child childIdentity
  refine ⟨?_, child.1, child.2.1, ?_⟩
  · rw [group]
    exact output_group_in_range c port
  · rw [public_data_specification, child.2.2, group]

theorem public_event_no_duplication (c : Config) (environment : Environment c)
    (input : Inputs) (first second : OutputPort c) (time later : Nat) (event : PublicEvent)
    (left : publicIdentity c environment input first time = some event)
    (right : publicIdentity c environment input second later = some event) :
    time = later ∧ first = second := by
  obtain ⟨_, firstGroup, firstChild⟩ :=
    public_identity_parts c environment input first time event left
  obtain ⟨_, secondGroup, secondChild⟩ :=
    public_identity_parts c environment input second later event right
  have unique := Casper.BiRealUnscr4x.Identity.publicIdentity_no_duplication c.unscr
    (unscrInput c environment input) (streamOf first) (streamOf second)
    time later event.child firstChild secondChild
  exact ⟨unique.1, output_port_injective c first second
    (firstGroup.symm.trans secondGroup) unique.2⟩

/-- Each admitted unscrambler operand names a core-output clock and bus.
Attach that actual core trace's arithmetic ancestry, retaining absent-word
substitution as an explicit constructor rather than fabricating root events. -/
def coreAncestry (c : Config) (environment : Environment c) (input : Inputs)
    (event : PublicEvent) : BiplexCoreFamily.Lineage × BiplexCoreFamily.Lineage :=
  (BiplexCoreFamily.resolveOrigin (coreExecution c environment input)
      (some ⟨event.child.component.pair.left.clock, event.child.component.pair.left.odd⟩),
   BiplexCoreFamily.resolveOrigin (coreExecution c environment input)
      (some ⟨event.child.component.pair.right.clock, event.child.component.pair.right.odd⟩))

theorem core_ancestry_present (c : Config) (environment : Environment c)
    (input : Inputs) (event : PublicEvent) (left right : BiplexCoreFamily.PackedWord)
    (leftPresent : BiplexCoreFamily.selectedWord
      ((coreExecution c environment input).values event.child.component.pair.left.clock)
      event.child.component.pair.left.odd = some left)
    (rightPresent : BiplexCoreFamily.selectedWord
      ((coreExecution c environment input).values event.child.component.pair.right.clock)
      event.child.component.pair.right.odd = some right) :
    (coreAncestry c environment input event).1 =
      (coreExecution c environment input).lineage event.child.component.pair.left.clock
        event.child.component.pair.left.odd ∧
    (coreAncestry c environment input event).2 =
      (coreExecution c environment input).lineage event.child.component.pair.right.clock
        event.child.component.pair.right.odd :=
  ⟨BiplexCoreFamily.present_wire_preserves_lineage _ _ _ _ leftPresent,
    BiplexCoreFamily.present_wire_preserves_lineage _ _ _ _ rightPresent⟩

theorem absent_left_ancestry_is_explicit (c : Config) (environment : Environment c)
    (input : Inputs) (event : PublicEvent)
    (absent : BiplexCoreFamily.selectedWord
      ((coreExecution c environment input).values event.child.component.pair.left.clock)
      event.child.component.pair.left.odd = none) :
    BiplexCoreFamily.wordBits (BiplexCoreFamily.selectedWord
      ((coreExecution c environment input).values event.child.component.pair.left.clock)
      event.child.component.pair.left.odd) = 0 ∧
    (coreAncestry c environment input event).1 =
      .absentWire event.child.component.pair.left.clock event.child.component.pair.left.odd :=
  BiplexCoreFamily.absent_wire_is_explicit _ _ _ absent

theorem absent_right_ancestry_is_explicit (c : Config) (environment : Environment c)
    (input : Inputs) (event : PublicEvent)
    (absent : BiplexCoreFamily.selectedWord
      ((coreExecution c environment input).values event.child.component.pair.right.clock)
      event.child.component.pair.right.odd = none) :
    BiplexCoreFamily.wordBits (BiplexCoreFamily.selectedWord
      ((coreExecution c environment input).values event.child.component.pair.right.clock)
      event.child.component.pair.right.odd) = 0 ∧
    (coreAncestry c environment input event).2 =
      .absentWire event.child.component.pair.right.clock event.child.component.pair.right.odd :=
  BiplexCoreFamily.absent_wire_is_explicit _ _ _ absent

/-- Input-side service is deliberately stated at the original public enable.
It imposes no correct-child-output assumption and leaves sync arbitrary. -/
def RootService (input : Inputs) : Prop :=
  ∃ start, ∀ time, start ≤ time → (input time).enable = true

theorem root_service_to_core (c : Config) (input : Inputs) (service : RootService input) :
    History.RootService (coreInput c input) := service

/-- Every fitting parent output eventually carries admitted ancestry from
arbitrarily late core-output events. The core contract separately records
each such event's full root-input arithmetic Lineage tree. No global claim
that every root event survives arbitrary resynchronization is made. -/
theorem eventual_public_ancestry (c : Config) (environment : Environment c)
    (input : Inputs) (service : RootService input) (cutoff : Nat) :
    ∃ fill, ∀ time, fill ≤ time → ∀ port : OutputPort c,
      fieldFits c (groupOf port) → ∃ event : PublicEvent,
        publicIdentity c environment input port time = some event ∧
        Casper.BiRealUnscr4x.Progress.PairAfter cutoff event.child.component.pair ∧
        Casper.BiRealUnscr4x.Identity.Admitted c.unscr
          (unscrInput c environment input) event.child.component.pair ∧
        (run c environment input time).data port = sliceSpecification c event.group
          (Casper.BiRealUnscr4x.Identity.publicValue c.unscr
            (unscrInput c environment input) event.child) := by
  obtain ⟨fill, delivered⟩ := History.composed_productive_ancestry c.core environment
    (coreInput c input) c.unscr (mode_agreement c) (root_service_to_core c input service) cutoff
  refine ⟨fill, ?_⟩
  intro time late port fits
  obtain ⟨child, identity, after, admitted, _, value⟩ := delivered time late (streamOf port)
  refine ⟨⟨groupOf port, child⟩, ?_, after, admitted, ?_⟩
  · simp [publicIdentity, fits, unscrInput, coreExecution, identity]
  · rw [public_data_specification]
    simpa only [unscrInput, coreExecution] using
      congrArg (sliceSpecification c (groupOf port)) value

theorem continuously_enabled_service (input : Inputs)
    (enabled : ∀ time, (input time).enable = true) : RootService input :=
  ⟨0, fun time _ => enabled time⟩

theorem illegal_latency_precedes_cache (p : Parameters)
    (hm : p.maskMatches = true) (hn : p.nInputs ≠ 0) (hs : 0 < p.fftSize)
    (hl : p.bramLatency < 0) :
    compile p = .outside .negativeLatency := by
  have ha : Active p := by
    simp [Active, reuseDrawing, hm, hn, ne_of_gt hs, Int.not_le.mpr hl]
  exact (compile_outside_iff p _).mpr
    ⟨ha, fun h => (Int.not_le.mpr hl) h.2.2.2.2.1, by simp [boundaryReason, hl, Int.not_lt.mpr hs.le]⟩

theorem invalid_code_before_core (p : Parameters) (ha : Active p) (hs : 0 < p.fftSize)
    (hl : 0 ≤ p.bramLatency) (hf : validFormat p) (i : Nat)
    (hi : BiplexCoreFamily.multiplierStopIndex (normalizedMultipliers p) = some i) :
    compile p = .outside (.multiplier (i+1)) := by
  refine (compile_outside_iff p _).mpr ⟨ha, ?_, ?_⟩
  · intro h
    rw [h.2.2.2.2.2.2.1] at hi
    contradiction
  · simp [boundaryReason, Int.not_lt.mpr hs.le, Int.not_lt.mpr hl, hf, hi]

theorem bram_exact (p : Parameters) :
    bramDelays p = true ↔
      meetsPow2Threshold ((halfSize p : Int) * 2 * inputComponentWidth p * p.nInputs)
        p.delaysBitLimit = true ∧ 1 ≤ p.bramLatency ∧
      p.bramLatency + 2 ≤ (halfSize p : Int) := by
  unfold bramDelays addressCount
  rw [Bool.and_eq_true, decide_eq_true_eq]
  apply and_congr_right
  intro _
  split <;> omega

theorem admitted_first_delay (c : Config) :
    firstDelayWidthFits c.source ∧
    BiplexCoreFamily.stageWidth c.core.source 0 = inputComponentWidth c.source := by
  have he := c.core.first_width
  rw [(configured_children c).1, core_effective_width] at he
  rw [(configured_children c).1, firstDelayWidthFits, he]
  exact ⟨le_refl _, rfl⟩

theorem wrapper_cap_refusal (p : Parameters) (ha : Active p) (hd : ParentDomain p)
    (hs : 2 ≤ p.fftSize) (hf : floating p = false) (hg : p.bitgrowth = true)
    (hw : p.maxBits < p.inputBitWidth) :
    compile p = .coreResult (.sourceFailure 0 .maxBitsBelowInput) := by
  refine (compile_core_result_iff p _).mpr ⟨ha, hd, ?_, fun _ h => nomatch h⟩
  apply BiplexCoreFamily.fixed_cap_rejected _ ha.2.2 hs hf
  · simp [coreParameters, effectiveGrowth, hf, hg]
  · simpa [coreParameters, inputComponentWidth, hf] using hw

theorem field_layout (c : Config) (port : OutputPort c) :
    c.unscr.mirror.totalWidth = 2 * c.lanes * c.outputWidth ∧ fieldFits c (groupOf port) := by
  refine ⟨?_, all_fields_fit_of_aligned_width c (all_child_widths c.source) port⟩
  rw [c.child_bus_width, all_child_widths]
  rfl

theorem full_width_output (c : Config) (environment : Environment c)
    (input : Inputs) (time : Nat) (port : OutputPort c) :
    ∃ word : Casper.HW.TV, (run c environment input time).data port = .ok (some word) ∧
      word.ty = { w := 2 * c.outputWidth } ∧ word.bits < 2 ^ (2 * c.outputWidth) :=
  fitting_output_produces_word c environment input time port (field_layout c port).2

theorem every_float_stage (c : Config) (stage : FftStageNFamily.Config)
    (h : stage ∈ c.core.stages) (hf : floating c.source = true) :
    stage.source.inputBitWidth = inputComponentWidth c.source ∧
    stage.source.binPtIn = 0 ∧ stage.source.bitgrowth = false ∧
    FftStageNFamily.dataPathWidth stage.source = inputComponentWidth c.source * c.source.nInputs * 2 ∧
    stage.butterfly.source.inputBitWidth = inputComponentWidth c.source := by
  have hfc : c.core.source.floating = true := by rw [(configured_children c).1]; exact hf
  have e := BiplexCoreFamily.resolved_float_buffers c.core stage h hfc
  rw [(configured_children c).1, core_effective_width] at e
  exact e

theorem every_stage_memory (c : Config) (stage : FftStageNFamily.Config)
    (h : stage ∈ c.core.stages) :
    ∃ i < c.source.fftSize.toNat,
      (FftStageNFamily.effectiveBram stage.source = true ↔
        1 ≤ c.source.bramLatency ∧ BiplexCoreFamily.stageGap c.core.source i > c.source.delaysBitLimit ∧
        c.source.bramLatency < (2 ^ (BiplexCoreFamily.stageGap c.core.source i).toNat : Nat)) ∧
      (FftStageNFamily.effectiveBram stage.source = true →
        0 < FftStageNFamily.stageGap stage.source ∧
        (∃ width, FftStageNFamily.selectedLayout stage.source = some width) ∧
        (FftStageNFamily.delayDepth stage.source ≤ 131072 →
          FftStageNFamily.dataPathWidth stage.source ≤ 7344)) := by
  obtain ⟨i,hi,hr⟩ := c.core.stage_source stage h
  have hm := BiplexCoreFamily.ready_stage_bram _ _ _ hr
  rw [(configured_children c).1] at hi hm ⊢
  exact ⟨i, hi, hm, BiplexCoreFamily.resolved_ram_layout stage⟩

theorem forward_unscrambler (c : Config) :
    Casper.BiRealUnscr4x.delayBramLatency c.unscr.raw = c.source.bramLatency ∧
    c.unscr.raw.addLatency = c.source.addLatency ∧
    c.unscr.raw.convLatency = c.source.convLatency ∧
    (Casper.BiRealUnscr4x.mirrorRaw c.unscr.raw).binPtIn = effectiveBinPt c.source ∧
    (Casper.BiRealUnscr4x.mirrorRaw c.unscr.raw).inputBitwidth = outputComponentWidth c.source := by
  rw [c.unscrSource, Casper.BiRealUnscr4x.bram_latency_forwarded,
    (Casper.BiRealUnscr4x.normalized_mirror_parameters _).1,
    (Casper.BiRealUnscr4x.normalized_mirror_parameters _).2.1, all_child_widths]
  refine ⟨rfl, rfl, rfl, ?_, rfl⟩
  cases h : floating c.source <;>
    simp [Casper.BiRealUnscr4x.effectivePoint, unscrParameters, effectiveBinPt, h]

theorem reorder_and_sync (c : Config) :
    Casper.ReorderFamily.outputDelay c.unscr.even = Casper.ReorderFamily.outputDelay c.unscr.odd ∧
    Casper.BiRealUnscr4x.syncPipelineLatency c.unscr.raw =
      ((c.unscr.hilbert.addLatency + c.unscr.hilbert.convLatency : Nat) : Int) + 1 +
        (if c.source.async then 1 else 0) := by
  refine ⟨Casper.BiRealUnscr4x.front_reorder_latencies_aligned _, ?_⟩
  rw [Casper.BiRealUnscr4x.resolved_hilbert_latency,
    Casper.BiRealUnscr4x.sync_arithmetic_alignment, c.unscr_async]

/-- Exact real selector values after a successful binary64 round trip.
Only equality with 0, 1 or 2 affects the generated multiplier decisions.
The raw values remain separate for cache equality. -/
structure Selectors where
  mult : List Rat
  shifts : List Rat
  deriving DecidableEq

def multCode (x : Rat) : Int :=
  if x = 0 then 0 else if x = 1 then 1 else if x = 2 then 2 else -1

def shiftCode (x : Rat) : Int := if x = 1 then 1 else 0

def decoded (p : Parameters) (s : Selectors) : Parameters :=
  { p with multSpec := s.mult.map multCode, shiftSchedule := s.shifts.map shiftCode }

def selectorKey (s : Selectors) : Nat × Nat × Selectors := (3, 2, s)

def cacheHit (old : Nat × Nat × Selectors) (s : Selectors) (otherMatch : Bool) : Bool :=
  otherMatch && decide (old = selectorKey s)

theorem selector_cache_exact (version draw : Nat) (old s : Selectors) (other : Bool) :
    cacheHit (version, draw, old) s other = true ↔
      other = true ∧ version = 3 ∧ draw = 2 ∧ old.mult = s.mult ∧ old.shifts = s.shifts := by
  cases old
  cases s
  simp [cacheHit, selectorKey]

theorem mult_code_exact (x : Rat) :
    (multCode x = 0 ↔ x = 0) ∧ (multCode x = 1 ↔ x = 1) ∧
    (multCode x = 2 ↔ x = 2) ∧ (multCode x = -1 ↔ x ≠ 0 ∧ x ≠ 1 ∧ x ≠ 2) := by
  unfold multCode
  split_ifs <;> simp_all

theorem selector_transmission (p : Parameters) (s : Selectors) (i : Nat) (x : Rat)
    (hs : s.shifts[i]? = some x) :
    (coreParameters (decoded p s)).multSpec =
      BiplexCoreFamily.normalizeMultiplierSpec p.fftSize.toNat (s.mult.map multCode) ∧
    BiplexCoreFamily.shiftChoice (coreParameters (decoded p s)) i =
      some (p.hardcodeShifts && decide (x = 1)) := by
  refine ⟨rfl, ?_⟩
  cases h : p.hardcodeShifts <;>
    simp [BiplexCoreFamily.shiftChoice, coreParameters, decoded, h, hs, shiftCode]

open Casper.ButterflyDirectFamily in
def editedChildren (p : Parameters) (core unscr : EditorState)
    (oldCore : BiplexCoreFamily.Parameters) (oldUnscr : Casper.BiRealUnscr4x.RawConfig) :=
  (applyChildEdit { core with parentHit := reuseDrawing p } oldCore (coreParameters p) (coreParameters p),
   applyChildEdit { unscr with parentHit := reuseDrawing p } oldUnscr (unscrParameters p) (unscrParameters p))

open Casper.ButterflyDirectFamily in
theorem independent_child_edits (p : Parameters) (core unscr : EditorState)
    (oldCore : BiplexCoreFamily.Parameters) (oldUnscr : Casper.BiRealUnscr4x.RawConfig) :
    editedChildren p core unscr oldCore oldUnscr =
    (if reuseDrawing p || (core.childPresent && (core.libraryMatch || core.forceReuse) && core.childHit)
     then oldCore else coreParameters p,
     if reuseDrawing p || (unscr.childPresent && (unscr.libraryMatch || unscr.forceReuse) && unscr.childHit)
     then oldUnscr else unscrParameters p) := by
  simp [editedChildren, cache_paths, retained]

open Casper.BiRealUnscr4x in
theorem generated_delay_forwarding (c : Config) (h : usesBram c.unscr.raw = true) :
    generatedDelay c.unscr.raw .delay0 =
      some ⟨.bram, Casper.BiRealUnscr4x.halfSize c.unscr.raw, some c.source.bramLatency, c.source.async⟩ ∧
    generatedDelay c.unscr.raw .delay1 = generatedDelay c.unscr.raw .delay0 := by
  obtain ⟨_,_,a,b⟩ := generated_bram_latency_forwarded c.unscr.raw h
  have hl : c.unscr.raw.bramLatency = c.source.bramLatency := by rw [c.unscrSource]; rfl
  rw [a, b, hl, c.unscr_async]
  exact ⟨rfl,rfl⟩

open Casper.BiRealUnscr4x in
theorem enabled_latency_one (c : Config) (h : usesBram c.unscr.raw = true)
    (ha : c.source.async = true) (hl : c.source.bramLatency = 1)
    (dsp : Bool) (ins : Casper.DelayBram.Inputs) (t : Nat) :
    let D := Casper.BiRealUnscr4x.halfSize c.unscr.raw
    generatedDelay c.unscr.raw .delay0 = some ⟨.bram, D, some 1, true⟩ ∧
    Casper.DelayBram.execute ⟨D,1,dsp,true⟩ ins t = #[Casper.DelayBram.optionalRamArray D 1 true ins t] ∧
    ((Casper.DelayBram.execute ⟨D,1,dsp,true⟩ ins t)[0]!).size = t+1 := by
  have ring := (selected_bram_domain _ h).2
  rw [(forward_unscrambler c).1, hl] at ring
  have bound := c.unscr.domain.delayBound
  have draw := (generated_delay_forwarding c h).1
  rw [ha, hl] at draw
  exact ⟨draw, (Casper.DelayBram.latency_one_output _ (by omega) (by omega) dsp ins t).2⟩

open Casper.ButterflyDirectFamily in
theorem wrapper_resolved_error_and_round_even (c : Config) (stage : FftStageNFamily.Config)
    (_member : stage ∈ c.core.stages) (cv : BusConvertFamily.Configuration)
    (hc : stage.butterfly.converter = some cv) (l : BusConvertFamily.LaneConfig) (hl : l ∈ cv.lanes) :
    (stage.butterfly.source.overflow = "Error" ∨ stage.butterfly.source.overflow = "Flag as error" → l.overflow = .error) ∧
    (stage.butterfly.source.quantization = "Round  (unbiased: Even Values)" → l.quantization = .roundEven) :=
  BiplexCoreFamily.stage_resolved_error_and_round_even stage cv hc l hl

open Casper.ButterflyDirectFamily in
theorem wrapper_resolved_rounding_flag (c : Config) (stage : FftStageNFamily.Config)
    (_member : stage ∈ c.core.stages) (cv : BusConvertFamily.Configuration)
    (hc : stage.butterfly.converter = some cv) (input : BiplexCoreFamily.PackedWord)
    (pre : List BusConvertFamily.LaneConfig) (l : BusConvertFamily.LaneConfig)
    (post : List BusConvertFamily.LaneConfig) (layout : cv.lanes = pre ++ l :: post) :
    (numericConvert cv input).flags[pre.length]? = some true ↔
      ¬ ComplexConvert.InSignedRange l.nOut
        (ComplexConvert.requantize l.quantization
          (ComplexConvert.signedDecode l.nIn
            (sliceComponent input (pre.map (·.nIn)).sum l.nIn)) l.bpIn l.bpOut) :=
  BiplexCoreFamily.stage_resolved_rounding_flag stage cv hc input pre l post layout

open Casper.ButterflyDirectFamily in
theorem wrapper_generated_dsp48_adders (c : Config) (stage : FftStageNFamily.Config)
    (_member : stage ∈ c.core.stages) (h : stage.butterfly.source.dsp48Adders = true) :
    stage.butterfly.plus.implementation = "DSP48 core" ∧ stage.butterfly.minus.implementation = "DSP48 core" ∧
    stage.butterfly.plus.latency = 2 ∧ stage.butterfly.minus.latency = 2 :=
  BiplexCoreFamily.stage_generated_dsp48_adders stage h

open Casper.ButterflyDirectFamily in
theorem wrapper_delegated_converter_popups (c : Config) (stage : FftStageNFamily.Config)
    (_member : stage ∈ c.core.stages) (v : BusConvertFamily.Configuration)
    (hv : stage.butterfly.converter = some v) :
    v.of = true ∧ ∀ lane ∈ v.lanes,
      let q := BusConvertFamily.convertOfSentQuantizationLabel lane.quantization
      let o := BusConvertFamily.convertOfSentOverflowLabel lane.overflow
      q ∈ BusConvertFamily.convertOfQuantizationOptions ∧
      o ∈ BusConvertFamily.convertOfOverflowOptions ∧
      BusConvertFamily.convertOfNormalizedQuantization q =
        BusConvertFamily.parentQuantizationLabel lane.quantization ∧
      BusConvertFamily.convertOfNormalizedOverflow o =
        BusConvertFamily.vendorConvertOverflowLabel
          (BusConvertFamily.parentOverflowLabel lane.overflow) :=
  BiplexCoreFamily.stage_delegated_converter_popups stage v hv

open Casper.ButterflyDirectFamily Casper.TwiddleStage2 in
theorem wrapper_delegated_stage_widths (c : Config) (stage : FftStageNFamily.Config)
    (_member : stage ∈ c.core.stages) (s : TwiddleStage2.Config)
    (hs : stage.butterfly.twiddle = .stageTwo s) (hf : stage.butterfly.source.floating = true) :
    let w := Casper.ButterflyDirectFamily.outputComponentWidth stage.butterfly.source
    (s.widthTail + 1 : Int) = w ∧
    (mungeArgs s.lanes (componentWidth s.raw) false).lookup "div_size" =
      some (.vector (List.replicate (2*s.lanes) w)) ∧
    (mungeArgs s.lanes (componentWidth s.raw) true).lookup "div_size" =
      some (.vector (List.replicate (2*s.lanes) w)) ∧
    (negateArgs s.raw).lookup "n_bits_in" = some (.vector (List.replicate s.lanes w)) ∧
    (negateArgs s.raw).lookup "n_vectors" = some (.scalar s.raw.nInputs) ∧
    (parentParams s.raw).lookup "bus_expand" =
      some [("mode", .text "divisions of equal size"), ("outputNum", .scalar 2),
        ("outputWidth", .scalar (w*s.raw.nInputs)), ("outputBinaryPt", .scalar 0),
        ("outputArithmeticType", .scalar 0)] :=
  BiplexCoreFamily.stage_delegated_stage_widths stage s hs hf

open Casper.ButterflyDirectFamily Casper.TwiddleStage2 in
theorem wrapper_delegated_stage_delay (c : Config) (stage : FftStageNFamily.Config)
    (_member : stage ∈ c.core.stages) (s : TwiddleStage2.Config)
    (hs : stage.butterfly.twiddle = .stageTwo s) (input : Nat → Casper.ButterflyDirectFamily.Input) (t : Nat) :
    (s.total : Int) = stage.butterfly.source.bramLatency +
      (stage.butterfly.source.multLatency + stage.butterfly.source.convLatency + effectiveAddLatency stage.butterfly.source) ∧
    (negateArgs s.raw).lookup "csp_latency" = some (.scalar (1 + stage.butterfly.source.convLatency)) ∧
    TwiddleStage2.execute s (stageHistory s input) (t + s.total) =
      deliveredCycle s (stageHistory s input) t :=
  BiplexCoreFamily.stage_delegated_stage_delay stage s hs input t

open Casper.ButterflyDirectFamily Casper.TwiddleGeneralFamily in
theorem wrapper_delegated_general_widths (c : Config) (stage : FftStageNFamily.Config)
    (_member : stage ∈ c.core.stages) (g : TwiddleGeneralFamily.Config)
    (hg : stage.butterfly.twiddle = .general g) (hf : stage.butterfly.source.floating = true) (u : Casper.ButterflyDirectFamily.Input) :
    let x := generalInputs (fun _ => u) 0
    let carrier := (packedInput g.source x).bits
    let side := carrier % 2 ^ sideWidth g.source
    g.source.dataWidth = (outputBusWidth stage.butterfly.source).toNat ∧
    (preSplit g.source).widths = .row [outputBusWidth stage.butterfly.source,
      outputBusWidth stage.butterfly.source + 1 + if stage.butterfly.source.async then 1 else 0] ∧
    (postSplit g.source).widths = .row
      ([1, outputBusWidth stage.butterfly.source] ++ if stage.butterfly.source.async then [1] else []) ∧
    (carrier / 2 ^ sideWidth g.source) % 2 ^ g.source.dataWidth = u.bi % 2 ^ g.source.dataWidth ∧
    unpackAi g.source side = u.ai % 2 ^ g.source.dataWidth ∧
    unpackSync g.source side = u.sync ∧
    (stage.butterfly.source.async = true → unpackEnable side = u.enable) :=
  BiplexCoreFamily.stage_delegated_general_widths stage g hg hf u

open Casper.ButterflyDirectFamily Casper.TwiddleGeneralFamily in
theorem wrapper_delegated_general_error (c : Config) (stage : FftStageNFamily.Config)
    (_member : stage ∈ c.core.stages) (g : TwiddleGeneralFamily.Config)
    (hg : stage.butterfly.twiddle = .general g)
    (he : stage.butterfly.source.overflow = "Error" ∨ stage.butterfly.source.overflow = "Flag as error") :
    g.overflowCode = 2 ∧
    (stage.butterfly.source.floating = true → g.multiplier.parameters.overflow = .scalar 2) ∧
    (stage.butterfly.source.floating = false →
      ∃ v, g.converter = some v ∧
        (converterParameters g.source g.rounding 2).resolve = .ok (.circuit v)) :=
  BiplexCoreFamily.stage_delegated_general_error stage g hg he

open Casper.ButterflyDirectFamily Casper.TwiddleGeneralFamily in
theorem wrapper_delegated_even_selector (c : Config) (stage : FftStageNFamily.Config)
    (_member : stage ∈ c.core.stages) (g : TwiddleGeneralFamily.Config)
    (hg : stage.butterfly.twiddle = .general g) (hf : stage.butterfly.source.floating = true)
    (hq : stage.butterfly.source.quantization = "Round  (unbiased: Even Values)") :
    let m := g.multiplier.parameters
    m.quantization = .scalar 2 ∧
    ∀ i < stage.butterfly.source.nInputs.toNat,
      BusMultFamily.quantToken
        ((BusMultFamily.fpCmultLabels m.quantization stage.butterfly.source.nInputs.toNat).linear i) =
          some .roundEven :=
  BiplexCoreFamily.stage_delegated_even_selector stage g hg hf hq

open Casper.ButterflyDirectFamily Casper.TwiddleGeneralFamily in
theorem wrapper_delegated_post_pipeline (c : Config) (stage : FftStageNFamily.Config)
    (_member : stage ∈ c.core.stages) (g : TwiddleGeneralFamily.Config)
    (hg : stage.butterfly.twiddle = .general g) :
    (postPipelineLatency g.source : Int) = max 0 stage.butterfly.source.addPipeLatency ∧
    g.multiplier.miscDelay = some g.multiplier.dataDelay ∧
    postMultiplierLatency g = stage.butterfly.source.addPipeLatency.toNat + conversionLatency g ∧
    (0 < stage.butterfly.source.addPipeLatency →
      Casper.TwiddleGeneralFamily.wire .multiplier 1 .productPipeline 1 ∈ TwiddleGeneralFamily.generatedWires (.general g) ∧
      Casper.TwiddleGeneralFamily.wire .multiplier 2 .miscPipeline 1 ∈ TwiddleGeneralFamily.generatedWires (.general g)) :=
  BiplexCoreFamily.stage_delegated_post_pipeline stage g hg

open Casper.ButterflyDirectFamily Casper.TwiddleGeneralFamily in
theorem wrapper_delegated_redraw (c : Config) (stage : FftStageNFamily.Config)
    (_member : stage ∈ c.core.stages) (g : TwiddleGeneralFamily.Config)
    (hg : stage.butterfly.twiddle = .general g) (hf : stage.butterfly.source.floating = false)
    (old : BusMultFamily.Params) :
    let m := redrawMultiplierParameters old g.source g.rounding g.overflowCode
    m = g.multiplier.parameters ∧ m.floatingPoint = false ∧ m.inputVecA = 1 ∧ m.inputVecB = 1 ∧
    m.pipelineCmultEn = pipelineMultEnabled g.source ∧
    m.pipelineLatency = effectiveMultPipeLatency g.source :=
  BiplexCoreFamily.stage_delegated_redraw stage g hg hf old

open Casper.ButterflyDirectFamily Casper.TwiddleGeneralFamily in
theorem wrapper_delegated_shared_memory (c : Config) (stage : FftStageNFamily.Config)
    (_member : stage ∈ c.core.stages) (g : TwiddleGeneralFamily.Config)
    (hg : stage.butterfly.twiddle = .general g) (l : CoeffGenFamily.LookupConfig)
    (hl : g.coefficient = .lookup l) (plan : CoeffGenFamily.StoragePlan)
    (raw : Blocks.CosinFamily.RawConfig) (child : Blocks.CosinFamily.Config)
    (hr : Blocks.CosinFamily.resolveRaw raw = .active child)
    (hmode : l.mode = .cosin plan raw child hr) :
    (∃ mb, l.multipleBits = some mb ∧ plan = CoeffGenFamily.storagePlan
      (coefficientParameters (generalParameters stage.butterfly.source) g.rounding) l.analysis l.tableBits mb ∧
      raw = CoeffGenFamily.cosinRaw l.source l.tableBits mb plan) ∧
    plan.sharedNBrams = plan.sharedVolume / 18432 ∧
    (l.tableBits ≤ 6 → plan.decimatedNBrams = plan.sharedNBrams) :=
  BiplexCoreFamily.stage_delegated_shared_memory stage g hg l hl plan raw child hr hmode

open Casper.ButterflyDirectFamily Casper.TwiddleGeneralFamily in
theorem wrapper_delegated_wide_rom (c : Config) (stage : FftStageNFamily.Config)
    (_member : stage ∈ c.core.stages) (g : TwiddleGeneralFamily.Config)
    (hg : stage.butterfly.twiddle = .general g) :
    g.coefficient.source = coefficientParameters (generalParameters stage.butterfly.source) g.rounding ∧
    (∀ o, g.coefficient = .oscillator o → ∀ samples address,
      FeedbackOsc.physicalTable o.child samples address =
        FeedbackOsc.quantizedPair o.childParameters.nBits.toNat
          (samples (FeedbackOsc.burstIndex o.child address)) ∧
        FeedbackOsc.CodeFits o.childParameters.nBits.toNat
          (FeedbackOsc.physicalTable o.child samples address)) ∧
    (∀ l, g.coefficient = .lookup l →
      ∀ plan raw child (hr : Blocks.CosinFamily.resolveRaw raw = .active child),
      l.mode = .cosin plan raw child hr →
      ∀ (coeffs : Blocks.CosinFamily.Coefficients) (k : Fin (Blocks.CosinFamily.lookupDepth child)),
        child.tableBits ≠ 0 → Blocks.CosinFamily.paired child = true → child.format = .fixed →
        (Blocks.CosinFamily.generate child (Blocks.CosinFamily.constructedImages child coeffs)).rom[k.val]? =
          some (Blocks.CosinFamily.quantizeFixed child.width child.binaryPoint
            (Blocks.CosinFamily.dyadicRational (coeffs (Blocks.CosinFamily.coefficientRequest child false k.val))) *
            2^child.width + Blocks.CosinFamily.quantizeFixed child.width child.binaryPoint
            (Blocks.CosinFamily.dyadicRational (coeffs (Blocks.CosinFamily.coefficientRequest child true k.val))))) :=
  BiplexCoreFamily.stage_delegated_wide_rom stage g hg

open Casper.ButterflyDirectFamily Casper.TwiddleGeneralFamily in
theorem wrapper_delegated_quarter_turn (c : Config) (stage : FftStageNFamily.Config)
    (_member : stage ∈ c.core.stages) (q : QuarterTurnConfig)
    (hq : stage.butterfly.twiddle = .quarterTurn q) :
    let w := Casper.ButterflyDirectFamily.outputComponentWidth stage.butterfly.source
    stage.butterfly.source.floating = true ∧ stage.butterfly.source.coeffs = [1] ∧
    (rotationSplit q.source).widths =
      .row ((List.replicate stage.butterfly.source.nInputs.toNat [1, w - 1, w]).flatten) ∧
    ((stage.butterfly.source.overflow = "Error" ∨ stage.butterfly.source.overflow = "Flag as error") → q.overflowCode = 2) ∧
    TwiddleGeneralFamily.PubliclyDriven (.quarterTurn q) :=
  BiplexCoreFamily.stage_delegated_quarter_turn stage q hq


open Casper.BiRealUnscr4x Casper.Blocks.HilbertFamily in
theorem wrapper_floating_packed_contract (c : Config) (a b : Nat)
    (hm : c.unscr.hilbert.mode ≠ .fixed) :
    GraphNode.hilbert0 ∈ (Casper.BiRealUnscr4x.generatedGraph c.unscr).nodes ∧
    GraphNode.hilbert1 ∈ (Casper.BiRealUnscr4x.generatedGraph c.unscr).nodes ∧
    generatedHilbert c.unscr.raw .hilbert0 = some (hilbertRaw c.unscr.raw) ∧
    generatedHilbert c.unscr.raw .hilbert1 = some (hilbertRaw c.unscr.raw) ∧
    FloatingPackedContract c.unscr.hilbert a b (hilbertPair c.unscr.hilbert a b) :=
  Casper.BiRealUnscr4x.generated_floating_packed_contract c.unscr a b hm

open Casper.BiRealUnscr4x Casper.Blocks.HilbertFamily in
theorem wrapper_fixed_full_scale_half_difference (c : Config)
    (hm : c.unscr.hilbert.mode = .fixed) (i : Fin c.unscr.hilbert.lanes) :
    GraphNode.hilbert0 ∈ (Casper.BiRealUnscr4x.generatedGraph c.unscr).nodes ∧
    generatedHilbert c.unscr.raw .hilbert0 = some (hilbertRaw c.unscr.raw) ∧
    ((executeFixed (halfRange (c.unscr.hilbert.width-1))
      (⟨fun _ => ⟨-(halfRange (c.unscr.hilbert.width-1)), 0⟩,
        fun _ => ⟨halfRange (c.unscr.hilbert.width-1)-1, 0⟩⟩ : Frame Int c.unscr.hilbert.lanes)).odd i).im =
      halfRange (c.unscr.hilbert.width-1)-1 :=
  Casper.BiRealUnscr4x.generated_fixed_full_scale_half_difference c.unscr hm i

end Casper.Blocks.FftBiplexReal4x

namespace Casper.Blocks.FftBiplexReal4x
namespace Simulink
open Casper.Simulink

open Casper.Blocks Casper.HW

variable (c : Config) (env : Environment c)

def inputs : Ports :=
  join (bus (Fin (4 * c.lanes)) (packed c.inputWidth))
    (join (single (unsignedTy c.source.fftSize.toNat))
      (bus (PLift (c.source.async = true)) flagTy))

def outputs : Ports :=
  join (bus (OutputPort c) (packed (2 * c.outputWidth)))
    (join (single (packed (BiplexCoreFamily.finalOverflowWidth
      c.core.source.nInputs.toNat c.core.stages))) (bus (PLift (c.source.async = true)) flagTy))

def encode (x : Casper.Simulink.Stream (inputs c)) (t : Nat) : Input :=
  { data := fun k => if h : k < 4 * c.lanes then
      ((x t).data (.inl ⟨k, h⟩)).toNat else 0
    sync := (x t).sync
    shift := ((x t).data (.inr (.inl ()))).toNat
    enable := if h : c.source.async then (x t).data (.inr (.inr ⟨h⟩)) != 0 else true }

def decode (y : Output c) : PortFrame (outputs c) :=
  ⟨fun i => BitVec.ofNat _ (Sum.elim
    (fun k : (OutputPort c) => (((y.data k).toOption.join).map TV.bits).getD 0)
    (Sum.elim (fun _ => (y.overflow.map (·.bits)).getD 0)
      (fun _ => (y.valid.getD false).toNat)) i), y.sync⟩

def block : SimulinkBlock (inputs c) (outputs c) :=
  ⟨fun x => decode c ∘ run c env (encode c x)⟩

theorem spec (x : Casper.Simulink.Stream (inputs c)) :
    ∃ w, SourceContract c env (encode c x) w ∧
      (block c env).run x = decode c ∘ w.outputs :=
  ⟨_, complete_contract c env (encode c x), rfl⟩

end Simulink
end Casper.Blocks.FftBiplexReal4x
