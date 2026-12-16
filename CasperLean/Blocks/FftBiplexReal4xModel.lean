import CasperLean.Blocks.FftBiplexReal4xConfig
import CasperLean.Blocks.FftBiplexReal4xPacking
import CasperLean.Blocks.FftBiplexReal4xHistory

/-!
Executable parent circuit. The finite public lane interface is assembled from
the accepted core cascade and real unscrambler. Packing uses the actual
reinterpret/concat/slice primitive semantics; no extra clock is introduced.
Missing core numerical words become zero and missing controls become false at
the total-input child boundary. An arithmetic diagnostic remains an error;
insufficient slicer width remains an absent optional model word.
-/
namespace Casper.Blocks.FftBiplexReal4x

open Casper.HW

structure Input where
  sync : Bool := false
  shift : Nat := 0
  data : Nat → Nat := fun _ => 0
  enable : Bool := true

abbrev Inputs := Nat → Input
abbrev Environment (c : Config) := BiplexCoreFamily.Environment c.core.stages
abbrev OutputPort (c : Config) := Fin (4 * c.lanes)

def groupOf {c : Config} (port : OutputPort c) : Nat := port.val / 4
def streamOf {c : Config} (port : OutputPort c) : Casper.BiRealUnscr4x.Stream :=
  ⟨port.val % 4, Nat.mod_lt _ (by decide)⟩

def inputBuses (c : Config) (input : Inputs) (t : Nat) (odd : Bool) : TV :=
  Packing.packedBus c.lanes c.inputWidth (input t).data odd

/-- Executable assignments to the core input record. -/
def wireCore (input : Inputs) (buses : Nat → Bool → TV)
    (t : Nat) : BiplexCoreFamily.Input :=
  { sync := (input t).sync, shift := (input t).shift,
    pol1 := (buses t false).bits, pol2 := (buses t true).bits,
    enable := (input t).enable }

def coreInput (c : Config) (input : Inputs) : Nat → BiplexCoreFamily.Input :=
  wireCore input (inputBuses c input)

/-- Packing keeps its resolved component type. The core seed retains the
payload and tags both input buses with the resolved component width. -/
theorem core_seed_input_boundary (c : Config) (input : Inputs) (t : Nat) (odd : Bool) :
    let bus := inputBuses c input t odd
    let seed := BiplexCoreFamily.seedValues c.core.source (coreInput c input) t
    bus.ty.w = 2 * c.lanes * c.inputWidth ∧
      BiplexCoreFamily.selectedWord seed odd =
        some ⟨2 * c.lanes * c.inputWidth, bus.bits⟩ := by
  dsimp only
  constructor
  · exact (Packing.packed_width c.lanes c.inputWidth (input t).data odd).trans (by ac_rfl)
  · cases odd <;> simp only [BiplexCoreFamily.selectedWord, BiplexCoreFamily.seedValues,
      (configured_children c).1, core_effective_width] <;> rfl

theorem core_input_width_agrees_iff (c : Config) :
    2 * c.lanes * c.inputWidth = 2 * c.lanes * c.source.inputBitWidth.toNat ↔
      inputComponentWidth c.source = c.source.inputBitWidth := by
  have lanes := c.lanes_positive
  have width := c.domain.2.2.1
  constructor
  · intro h
    have hw := Nat.mul_left_cancel (show 0 < 2 * c.lanes by omega) h
    unfold Config.inputWidth at hw
    omega
  · intro h
    unfold Config.inputWidth
    rw [h]

theorem fixed_core_input_width (c : Config) (fixed : floating c.source = false) :
    2 * c.lanes * c.inputWidth = 2 * c.lanes * c.source.inputBitWidth.toNat :=
  (core_input_width_agrees_iff c).2 (by simp [inputComponentWidth, fixed])

theorem floating_core_input_width (c : Config)
    (floatMode : floating c.source = true) :
    2 * c.lanes * c.inputWidth =
      2 * c.lanes * (selectedExponent c.source + selectedFraction c.source).toNat := by
  simp [Config.inputWidth, inputComponentWidth, floatMode]

def coreExecution (c : Config) (environment : Environment c) (input : Inputs) :
    BiplexCoreFamily.Trace :=
  BiplexCoreFamily.execute c.core environment (coreInput c input)

def unscrInput (c : Config) (environment : Environment c) (input : Inputs) :
    Casper.BiRealUnscr4x.Inputs :=
  History.coreOutputInputs (coreExecution c environment input)

/-- The width is the actual accepted child's public bus width. It is not
replaced by the parent's requested sum of output slice widths. -/
def childWord (c : Config) (bits : Nat) : TV :=
  ⟨{ w := c.unscr.mirror.totalWidth }, bits⟩

def sliceValue (c : Config) (group : Nat) (value : Except Nat Nat) :
    Except Nat (Option TV) :=
  value.map fun bits => Packing.extract c.outputWidth group (some (childWord c bits))

structure Output (c : Config) where
  sync : Bool
  data : OutputPort c → Except Nat (Option TV)
  overflow : Option BiplexCoreFamily.PackedWord
  valid : Option Bool

def outputAt (c : Config) (core : BiplexCoreFamily.Trace)
    (unscr : Casper.BiRealUnscr4x.Wires) (t : Nat) : Output c :=
  { sync := (unscr.outputs t).sync
    data := fun port => sliceValue c (groupOf port)
      ((unscr.outputs t).data (streamOf port)).value
    overflow := (core.values t).overflow
    valid := (unscr.outputs t).valid }

structure Wires (c : Config) where
  buses : Nat → Bool → TV
  coreInputs : Nat → BiplexCoreFamily.Input
  core : BiplexCoreFamily.Trace
  unscrInputs : Casper.BiRealUnscr4x.Inputs
  unscr : Casper.BiRealUnscr4x.Wires
  outputs : Nat → Output c

def executeCore (c : Config) (buses : Nat → Bool → TV)
    (environment : Environment c) (inputs : Nat → BiplexCoreFamily.Input) : Wires c :=
  let core := BiplexCoreFamily.execute c.core environment inputs
  let downstream := History.coreOutputInputs core
  let unscr := Casper.BiRealUnscr4x.execute c.unscr downstream
  ⟨buses, inputs, core, downstream, unscr, outputAt c core unscr⟩

def execute (c : Config) (environment : Environment c) (input : Inputs) : Wires c :=
  executeCore c (inputBuses c input) environment (coreInput c input)

def run (c : Config) (environment : Environment c) (input : Inputs) (t : Nat) : Output c :=
  (execute c environment input).outputs t

theorem execution_components (c : Config) (environment : Environment c) (input : Inputs) :
    (execute c environment input).buses = inputBuses c input ∧
    (execute c environment input).core = coreExecution c environment input ∧
    (execute c environment input).unscr =
      Casper.BiRealUnscr4x.execute c.unscr (unscrInput c environment input) :=
  ⟨rfl, rfl, rfl⟩

theorem core_control_wiring (c : Config) (input : Inputs) (t : Nat) :
    (coreInput c input t).sync = (input t).sync ∧
    (coreInput c input t).shift = (input t).shift ∧
    (coreInput c input t).enable = (input t).enable := ⟨rfl, rfl, rfl⟩

theorem mode_agreement (c : Config) :
    Casper.BiRealUnscr4x.asynchronous c.unscr.raw = c.core.source.async :=
  c.unscr_async.trans c.core_async.symm

theorem output_group_in_range (c : Config) (port : OutputPort c) : groupOf port < c.lanes := by
  have hp := port.isLt
  simp only [groupOf]
  omega

theorem output_port_identity (c : Config) (port : OutputPort c) :
    4 * groupOf port + (streamOf port).val = port.val := by
  simp only [groupOf, streamOf]
  omega

theorem output_port_injective (c : Config) (a b : OutputPort c)
    (hg : groupOf a = groupOf b) (hs : streamOf a = streamOf b) : a = b := by
  apply Fin.ext
  have va := output_port_identity c a
  have vb := output_port_identity c b
  have hv := congrArg Fin.val hs
  omega

theorem overflow_value_at_core_clock (c : Config) (environment : Environment c)
    (input : Inputs) (t : Nat) :
    (run c environment input t).overflow =
      ((BiplexCoreFamily.execute c.core environment (coreInput c input)).values t).overflow := rfl


/-- Parent inventory on a draw, in public, arithmetic and adaptation groups. -/
def sourceNodes (p : Parameters) : List SourceNode :=
  if p.nInputs = 0 ∨ p.fftSize = 0 then []
  else [.sync, .shift, .syncOut, .overflow, .evenBus, .oddBus, .core, .unscr] ++
    (List.range 4).map SourceNode.debus ++
    (List.range p.nInputs.toNat).flatMap (fun g =>
      [.pack (2*g), .pack (2*g+1)] ++ (List.range 4).flatMap
        (fun k => [.dataIn (4*g+k), .dataOut (4*g+k)])) ++
    if p.async then [.enable, .valid] else []

structure Graph where
  nodes : List SourceNode
  wires : List SourceWire
  inputs : List (SourceNode × Nat)
  outputs : List (SourceNode × Nat)

def generatedGraph (p : Parameters) : Graph :=
  ⟨sourceNodes p, sourceWires p, inputPorts p, outputPorts p⟩

end Casper.Blocks.FftBiplexReal4x
