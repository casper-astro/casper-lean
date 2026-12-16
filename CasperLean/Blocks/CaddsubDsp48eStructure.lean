import CasperLean.Blocks.CaddsubDsp48eCircuit

/-! The resolved 32-node source graph and its specialized interpreter.
The generic repository Netlist has no DSP48E/TWO24 or Flag-as-error constructor.
Here a fuel-bounded combinational evaluator follows the literal source wires
around the registered DSP boundary. Generated-stage and transition theorems
connect that evaluator to the registered Circuit implementation. The external
source checker validates the pinned snapshots and configuration inventory;
the XML-to-Lean literal-table transcription is separately reviewed, not proved
by Lean's kernel or by that snapshot checker. -/
namespace Casper.CaddsubDsp48e
open Casper.HW Casper.Fixed

private theorem except_ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f) = f a := rfl

private theorem except_map_ok {ε α β : Type} (a : α) (f : α → β) :
    (f <$> (Except.ok a : Except ε α)) = Except.ok (f a) := rfl

attribute [local simp] except_ok_bind except_map_ok

inductive NodeId where
  | a_re
  | a_im
  | b_re
  | b_im
  | DSP48E
  | Reinterpret_A
  | Reinterpret_B
  | Reinterpret_C
  | Slice_A
  | Slice_B
  | alumode
  | carryin
  | carryinsel
  | cast_c_im
  | cast_c_re
  | concat_a
  | concat_b
  | opmode
  | realign_a_im
  | realign_a_re
  | realign_b_im
  | realign_b_re
  | reinterp_a_im
  | reinterp_a_re
  | reinterp_b_im
  | reinterp_b_re
  | reinterp_c_im
  | reinterp_c_re
  | slice_c_im
  | slice_c_re
  | c_re
  | c_im
  deriving DecidableEq, Repr

/-- Original SID order in system_5.xml, with prefix 5:. -/
def sourceNodeOrder : List NodeId :=
  [.a_re, .a_im, .b_re, .b_im, .DSP48E, .Reinterpret_A, .Reinterpret_B, .Reinterpret_C, .Slice_A, .Slice_B, .alumode, .carryin, .carryinsel, .cast_c_im, .cast_c_re, .concat_a, .concat_b, .opmode, .realign_a_im, .realign_a_re, .realign_b_im, .realign_b_re, .reinterp_a_im, .reinterp_a_re, .reinterp_b_im, .reinterp_b_re, .reinterp_c_im, .reinterp_c_re, .slice_c_im, .slice_c_re, .c_re, .c_im]

def nodeName : NodeId → String
  | .a_re => "a_re"
  | .a_im => "a_im"
  | .b_re => "b_re"
  | .b_im => "b_im"
  | .DSP48E => "DSP48E"
  | .Reinterpret_A => "Reinterpret_A"
  | .Reinterpret_B => "Reinterpret_B"
  | .Reinterpret_C => "Reinterpret_C"
  | .Slice_A => "Slice_A"
  | .Slice_B => "Slice_B"
  | .alumode => "alumode"
  | .carryin => "carryin"
  | .carryinsel => "carryinsel"
  | .cast_c_im => "cast_c_im"
  | .cast_c_re => "cast_c_re"
  | .concat_a => "concat_a"
  | .concat_b => "concat_b"
  | .opmode => "opmode"
  | .realign_a_im => "realign_a_im"
  | .realign_a_re => "realign_a_re"
  | .realign_b_im => "realign_b_im"
  | .realign_b_re => "realign_b_re"
  | .reinterp_a_im => "reinterp_a_im"
  | .reinterp_a_re => "reinterp_a_re"
  | .reinterp_b_im => "reinterp_b_im"
  | .reinterp_b_re => "reinterp_b_re"
  | .reinterp_c_im => "reinterp_c_im"
  | .reinterp_c_re => "reinterp_c_re"
  | .slice_c_im => "slice_c_im"
  | .slice_c_re => "slice_c_re"
  | .c_re => "c_re"
  | .c_im => "c_im"

structure Wire where
  source : NodeId
  sourcePort : Nat
  target : NodeId
  targetPort : Nat
  deriving DecidableEq, Repr

/-- Every branch of every SLX Line is expanded. List order is the source order. -/
def sourceWires : List Wire :=
  [
    ⟨.cast_c_im, 1, .c_im, 1⟩,
    ⟨.cast_c_re, 1, .c_re, 1⟩,
    ⟨.reinterp_a_re, 1, .concat_a, 1⟩,
    ⟨.reinterp_b_im, 1, .concat_b, 2⟩,
    ⟨.reinterp_b_re, 1, .concat_b, 1⟩,
    ⟨.reinterp_a_im, 1, .concat_a, 2⟩,
    ⟨.concat_b, 1, .Slice_B, 1⟩,
    ⟨.concat_b, 1, .Slice_A, 1⟩,
    ⟨.Reinterpret_C, 1, .DSP48E, 3⟩,
    ⟨.reinterp_c_im, 1, .cast_c_im, 1⟩,
    ⟨.reinterp_c_re, 1, .cast_c_re, 1⟩,
    ⟨.slice_c_im, 1, .reinterp_c_im, 1⟩,
    ⟨.slice_c_re, 1, .reinterp_c_re, 1⟩,
    ⟨.DSP48E, 1, .slice_c_im, 1⟩,
    ⟨.DSP48E, 1, .slice_c_re, 1⟩,
    ⟨.Slice_A, 1, .Reinterpret_A, 1⟩,
    ⟨.Slice_B, 1, .Reinterpret_B, 1⟩,
    ⟨.concat_a, 1, .Reinterpret_C, 1⟩,
    ⟨.b_im, 1, .realign_b_im, 1⟩,
    ⟨.a_im, 1, .realign_a_im, 1⟩,
    ⟨.carryinsel, 1, .DSP48E, 7⟩,
    ⟨.carryin, 1, .DSP48E, 6⟩,
    ⟨.alumode, 1, .DSP48E, 5⟩,
    ⟨.opmode, 1, .DSP48E, 4⟩,
    ⟨.Reinterpret_B, 1, .DSP48E, 2⟩,
    ⟨.Reinterpret_A, 1, .DSP48E, 1⟩,
    ⟨.b_re, 1, .realign_b_re, 1⟩,
    ⟨.a_re, 1, .realign_a_re, 1⟩,
    ⟨.realign_a_re, 1, .reinterp_a_re, 1⟩,
    ⟨.realign_a_im, 1, .reinterp_a_im, 1⟩,
    ⟨.realign_b_re, 1, .reinterp_b_re, 1⟩,
    ⟨.realign_b_im, 1, .reinterp_b_im, 1⟩
  ]

structure DspParameters where
  simd : String
  directA : Bool
  directB : Bool
  useC : Bool
  aRegisters : Nat
  bRegisters : Nat
  cRegister : Bool
  pRegister : Bool
  controlRegisters : Bool
  resets : List Bool
  enables : List Bool
  cascadeInputs : List Bool
  sidebandOutputs : List Bool
  deriving DecidableEq, Repr

def dspParameters : DspParameters :=
  { simd := "TWO24", directA := true, directB := true, useC := true,
    aRegisters := 1, bRegisters := 1, cRegister := true, pRegister := true,
    controlRegisters := true,
    resets := [false, false, false, false, false, false, false, false, false, false],
    enables := [false, false, false, false, false, false, false, false, false, false, false, false],
    cascadeInputs := [false, false, false],
    sidebandOutputs := [false, false, false, false, false, false, false, false, false, false] }

inductive NodeDescriptor where
  | inport (port : Nat)
  | outport (port : Nat)
  | convert (cfg : CastCfg) (latency : Nat) (enable : Bool)
  | reinterpret (signed : Bool) (bp : Int)
  | concat
  | slice (width lowBit : Nat)
  | constant (width value : Nat)
  | dsp (parameters : DspParameters)
  deriving DecidableEq, Repr

def alignmentCfg (c : Config) : CastCfg :=
  { width := 24, bp := c.tmpBp, rounding := .truncate, overflow := .wrap }

def descriptor (c : Config) : NodeId → NodeDescriptor
  | .a_re => .inport 1
  | .a_im => .inport 2
  | .b_re => .inport 3
  | .b_im => .inport 4
  | .DSP48E => .dsp dspParameters
  | .Reinterpret_A | .Reinterpret_B | .Reinterpret_C => .reinterpret true 0
  | .Slice_A => .slice 30 18
  | .Slice_B => .slice 18 0
  | .alumode => .constant 4 (if c.subtract then 3 else 0)
  | .carryin => .constant 1 0
  | .carryinsel => .constant 3 0
  | .cast_c_im | .cast_c_re => .convert c.output c.latency false
  | .concat_a | .concat_b => .concat
  | .opmode => .constant 7 51
  | .realign_a_im | .realign_a_re | .realign_b_im | .realign_b_re =>
      .convert (alignmentCfg c) 0 false
  | .reinterp_a_im | .reinterp_a_re | .reinterp_b_im | .reinterp_b_re =>
      .reinterpret false 0
  | .reinterp_c_im | .reinterp_c_re => .reinterpret true c.tmpBp
  | .slice_c_im => .slice 24 0
  | .slice_c_re => .slice 24 24
  | .c_re => .outport 1
  | .c_im => .outport 2

structure GeneratedGraph where
  nodes : NodeId → NodeDescriptor
  wires : List Wire

def generateGraph (c : Config) : GeneratedGraph :=
  { nodes := descriptor c, wires := sourceWires }

def unsignedWord (width value : Nat) : TV :=
  ⟨{ w := width, arith := .unsigned, bp := 0 }, value⟩

def signedWord (width : Nat) (bp : Int) (value : Nat) : TV :=
  ⟨{ w := width, arith := .signed, bp := bp }, value⟩

/-- Convert primitive used by the graph evaluator. Latency is implemented by
register transitions, not by this combinational operation. -/
def convertValue (cfg : CastCfg) (v : TV) : Except String TV := do
  let z ← checkedFit cfg (requant cfg.rounding.quant v.val v.ty.bp cfg.bp)
  pure ⟨outputTy cfg, toBits cfg.width z⟩

def readWire (g : GeneratedGraph) (readNode : NodeId → Except String TV)
    (target : NodeId) (port : Nat) : Except String TV :=
  match g.wires.find? (fun w => w.target == target && w.targetPort == port) with
  | none => .error "caddsub_dsp48e: missing represented wire"
  | some w =>
      if w.sourcePort = 1 then readNode w.source
      else .error "caddsub_dsp48e: invalid represented source port"

/-- The DSP's combinational output is its old P register. Its registered
input-side arithmetic is evaluated separately by evaluateDSP below. -/
def evaluateNode (g : GeneratedGraph) (x : Input) (p : Nat) :
    Nat → NodeId → Except String TV
  | 0, _ => .error "caddsub_dsp48e: combinational fuel exhausted"
  | fuel + 1, node =>
    let read := readWire g (evaluateNode g x p fuel) node
    match g.nodes node with
    | .inport port => match port with
      | 1 => .ok x.aRe
      | 2 => .ok x.aIm
      | 3 => .ok x.bRe
      | 4 => .ok x.bIm
      | _ => .error "caddsub_dsp48e: invalid input port"
    | .outport _ => read 1
    | .convert cfg _ _ => do convertValue cfg (← read 1)
    | .reinterpret signed bp => do
      let v ← read 1
      pure ⟨{ w := v.ty.w, arith := if signed then .signed else .unsigned, bp := bp }, v.bits⟩
    | .concat => do
      let hi ← read 1
      let lo ← read 2
      pure (unsignedWord (hi.ty.w + lo.ty.w) (hi.bits * 2^lo.ty.w + lo.bits))
    | .slice width lowBit => do
      let v ← read 1
      pure (unsignedWord width (v.bits / 2^lowBit % 2^width))
    | .constant width value => .ok (unsignedWord width value)
    | .dsp _ => .ok (signedWord 48 0 p)

/-- Evaluation follows the graph up to the three registered DSP data inputs.
Fuel 8 exceeds every input-side combinational path. -/
def evaluateAlignment (g : GeneratedGraph) (x : Input) : Except String PackedInputs := do
  let a ← readWire g (evaluateNode g x 0 8) .DSP48E 1
  let b ← readWire g (evaluateNode g x 0 8) .DSP48E 2
  let c ← readWire g (evaluateNode g x 0 8) .DSP48E 3
  pure ⟨c.bits, a.bits, b.bits⟩

def unusedInput : Input :=
  ⟨unsignedWord 1 0, unsignedWord 1 0, unsignedWord 1 0, unsignedWord 1 0⟩

/-- Checks the generated constant control inputs and executes the TWO24
primitive on the old A/B/C registers. No desired result is assumed. -/
def evaluateDSP (g : GeneratedGraph) (x : PackedInputs) : Except String Nat := do
  let op ← readWire g (evaluateNode g unusedInput 0 2) .DSP48E 4
  let al ← readWire g (evaluateNode g unusedInput 0 2) .DSP48E 5
  let ci ← readWire g (evaluateNode g unusedInput 0 2) .DSP48E 6
  let cs ← readWire g (evaluateNode g unusedInput 0 2) .DSP48E 7
  match g.nodes .DSP48E with
  | .dsp d =>
      if d.simd = "TWO24" ∧ d.directA ∧ d.directB ∧ d.useC ∧
          op.bits = 51 ∧ ci.bits = 0 ∧ cs.bits = 0 then
        if al.bits = 0 then .ok (dspTwo24 false x.c x.a x.b)
        else if al.bits = 3 then .ok (dspTwo24 true x.c x.a x.b)
        else .error "caddsub_dsp48e: unsupported ALUMODE"
      else .error "caddsub_dsp48e: unsupported DSP controls"
  | _ => .error "caddsub_dsp48e: missing DSP node"

/-- Both public outputs are computed from the same old P register. -/
def evaluateCasts (g : GeneratedGraph) (p : Nat) : Except String (TV × TV) := do
  let re ← evaluateNode g unusedInput p 8 .c_re
  let im ← evaluateNode g unusedInput p 8 .c_im
  pure (re, im)

/-- Per-target source lists in input port order, independent of SLX Line order.
Every source has one output. Include the public sinks and all seven DSP inputs. -/
def expectedDrivers : NodeId → List NodeId
  | .realign_a_re => [.a_re]
  | .realign_a_im => [.a_im]
  | .realign_b_re => [.b_re]
  | .realign_b_im => [.b_im]
  | .reinterp_a_re => [.realign_a_re]
  | .reinterp_a_im => [.realign_a_im]
  | .reinterp_b_re => [.realign_b_re]
  | .reinterp_b_im => [.realign_b_im]
  | .concat_a => [.reinterp_a_re, .reinterp_a_im]
  | .concat_b => [.reinterp_b_re, .reinterp_b_im]
  | .Slice_A | .Slice_B => [.concat_b]
  | .Reinterpret_A => [.Slice_A]
  | .Reinterpret_B => [.Slice_B]
  | .Reinterpret_C => [.concat_a]
  | .DSP48E => [.Reinterpret_A, .Reinterpret_B, .Reinterpret_C, .opmode,
      .alumode, .carryin, .carryinsel]
  | .slice_c_re | .slice_c_im => [.DSP48E]
  | .reinterp_c_re => [.slice_c_re]
  | .reinterp_c_im => [.slice_c_im]
  | .cast_c_re => [.reinterp_c_re]
  | .cast_c_im => [.reinterp_c_im]
  | .c_re => [.cast_c_re]
  | .c_im => [.cast_c_im]
  | .a_re | .a_im | .b_re | .b_im | .opmode | .alumode | .carryin | .carryinsel => []

/-- Every target has precisely the specified drivers. Checking the entire
filtered list also rules out extra ports, duplicate edges and multiple drivers. -/
theorem generated_wires_exact (c : Config) (target : NodeId) :
    (((generateGraph c).wires.filter (·.target == target)).insertionSort
      (fun x y => x.targetPort ≤ y.targetPort)) =
      (expectedDrivers target).zipIdx.map (fun (src, i) => ⟨src, 1, target, i+1⟩) := by
  dsimp only [generateGraph]
  cases target <;> decide

/-- Ordered SID, name and parameter table evaluated on the actual graph.
This checks even metadata that is unobservable in an arithmetic result. -/
theorem generated_nodes_exact (c : Config) :
    sourceNodeOrder.map (fun n => (n, nodeName n, (generateGraph c).nodes n)) =
    [(.a_re, "a_re", .inport 1), (.a_im, "a_im", .inport 2),
     (.b_re, "b_re", .inport 3), (.b_im, "b_im", .inport 4),
     (.DSP48E, "DSP48E", .dsp ⟨"TWO24", true, true, true, 1, 1, true, true, true,
       List.replicate 10 false, List.replicate 12 false, List.replicate 3 false,
       List.replicate 10 false⟩),
     (.Reinterpret_A, "Reinterpret_A", .reinterpret true 0),
     (.Reinterpret_B, "Reinterpret_B", .reinterpret true 0),
     (.Reinterpret_C, "Reinterpret_C", .reinterpret true 0),
     (.Slice_A, "Slice_A", .slice 30 18), (.Slice_B, "Slice_B", .slice 18 0),
     (.alumode, "alumode", .constant 4 (if c.subtract then 3 else 0)),
     (.carryin, "carryin", .constant 1 0), (.carryinsel, "carryinsel", .constant 3 0),
     (.cast_c_im, "cast_c_im", .convert c.output c.latency false),
     (.cast_c_re, "cast_c_re", .convert c.output c.latency false),
     (.concat_a, "concat_a", .concat), (.concat_b, "concat_b", .concat),
     (.opmode, "opmode", .constant 7 51),
     (.realign_a_im, "realign_a_im", .convert ⟨24, c.tmpBp, .truncate, .wrap⟩ 0 false),
     (.realign_a_re, "realign_a_re", .convert ⟨24, c.tmpBp, .truncate, .wrap⟩ 0 false),
     (.realign_b_im, "realign_b_im", .convert ⟨24, c.tmpBp, .truncate, .wrap⟩ 0 false),
     (.realign_b_re, "realign_b_re", .convert ⟨24, c.tmpBp, .truncate, .wrap⟩ 0 false),
     (.reinterp_a_im, "reinterp_a_im", .reinterpret false 0),
     (.reinterp_a_re, "reinterp_a_re", .reinterpret false 0),
     (.reinterp_b_im, "reinterp_b_im", .reinterpret false 0),
     (.reinterp_b_re, "reinterp_b_re", .reinterpret false 0),
     (.reinterp_c_im, "reinterp_c_im", .reinterpret true c.tmpBp),
     (.reinterp_c_re, "reinterp_c_re", .reinterpret true c.tmpBp),
     (.slice_c_im, "slice_c_im", .slice 24 0), (.slice_c_re, "slice_c_re", .slice 24 24),
     (.c_re, "c_re", .outport 1), (.c_im, "c_im", .outport 2)] := by rfl

theorem source_graph_shape (c : Config) :
    sourceNodeOrder.length = 32 ∧ sourceWires.length = 32 ∧
    (sourceNodeOrder.map nodeName).take 4 = ["a_re", "a_im", "b_re", "b_im"] ∧
    (sourceNodeOrder.map nodeName).drop 30 = ["c_re", "c_im"] ∧
    (generateGraph c).wires = sourceWires := by exact ⟨by decide, by decide, by decide, by decide, rfl⟩

/-- The graph has neither hidden extra nodes nor omitted source nodes. -/
theorem source_nodes_complete (n : NodeId) : n ∈ sourceNodeOrder := by
  cases n <;> decide

theorem source_nodes_distinct : sourceNodeOrder.Nodup := by decide

/-- Public node descriptors agree with the four input and two output names. -/
theorem generated_port_parameters (c : Config) :
    descriptor c .a_re = .inport 1 ∧ descriptor c .a_im = .inport 2 ∧
    descriptor c .b_re = .inport 3 ∧ descriptor c .b_im = .inport 4 ∧
    descriptor c .c_re = .outport 1 ∧ descriptor c .c_im = .outport 2 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Reinterpretation changes metadata only; these two concatenation inputs
therefore place real in the high half and imaginary in the low half. -/
theorem generated_lane_wiring (c : Config) (read : NodeId → Except String TV) :
    readWire (generateGraph c) read .concat_a 1 = read .reinterp_a_re ∧
    readWire (generateGraph c) read .concat_a 2 = read .reinterp_a_im ∧
    readWire (generateGraph c) read .concat_b 1 = read .reinterp_b_re ∧
    readWire (generateGraph c) read .concat_b 2 = read .reinterp_b_im ∧
    readWire (generateGraph c) read .DSP48E 1 = read .Reinterpret_A ∧
    readWire (generateGraph c) read .DSP48E 2 = read .Reinterpret_B ∧
    readWire (generateGraph c) read .DSP48E 3 = read .Reinterpret_C := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem generated_alignment_parameters (c : Config) :
    descriptor c .realign_a_re = .convert (alignmentCfg c) 0 false ∧
    descriptor c .realign_a_im = .convert (alignmentCfg c) 0 false ∧
    descriptor c .realign_b_re = .convert (alignmentCfg c) 0 false ∧
    descriptor c .realign_b_im = .convert (alignmentCfg c) 0 false ∧
    alignmentCfg c = ⟨24, c.tmpBp, .truncate, .wrap⟩ := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem generated_output_parameters (c : Config) :
    descriptor c .cast_c_re = .convert c.output c.latency false ∧
    descriptor c .cast_c_im = .convert c.output c.latency false ∧
    descriptor c .reinterp_c_re = .reinterpret true c.tmpBp ∧
    descriptor c .reinterp_c_im = .reinterpret true c.tmpBp := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem generated_dsp_parameters (c : Config) :
    descriptor c .DSP48E = .dsp dspParameters ∧
    descriptor c .opmode = .constant 7 51 ∧
    descriptor c .alumode = .constant 4 (if c.subtract then 3 else 0) ∧
    descriptor c .carryin = .constant 1 0 ∧
    descriptor c .carryinsel = .constant 3 0 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem generated_registers_and_controls :
    dspParameters.aRegisters = 1 ∧ dspParameters.bRegisters = 1 ∧
    dspParameters.cRegister = true ∧ dspParameters.pRegister = true ∧
    dspParameters.controlRegisters = true ∧
    (∀ b ∈ dspParameters.resets, b = false) ∧
    (∀ b ∈ dspParameters.enables, b = false) ∧
    (∀ b ∈ dspParameters.cascadeInputs, b = false) ∧
    (∀ b ∈ dspParameters.sidebandOutputs, b = false) := by decide

/-- The first stage is computed through Convert/Reinterpret/Concat/Slice and
literal wire lookup; equality is not assumed in the graph interpreter. -/
theorem generated_alignment_correct (c : Config) (x : Input) :
    evaluateAlignment (generateGraph c) x = .ok (alignInput c x) := by
  simp [evaluateAlignment, evaluateNode, generateGraph, descriptor, readWire,
    sourceWires, convertValue, alignmentCfg, checkedFit, Rounding.quant, outputTy,
    unsignedWord, alignInput, realign, pack, sliceA, sliceB]

/-- The 30/18 split reconstructs packed b, with real in the upper 24 bits. -/
theorem generated_packing (c : Config) (x : Input) :
    joinAB (alignInput c x).a (alignInput c x).b =
      pack (realign c.tmpBp x.bRe) (realign c.tmpBp x.bIm) ∧
    highLane (alignInput c x).c = realign c.tmpBp x.aRe ∧
    lowLane (alignInput c x).c = realign c.tmpBp x.aIm := by
  simp only [alignInput]
  exact ⟨split_join _ (pack_lt _ _ (realign_lt _ _) (realign_lt _ _)),
    highLane_pack _ _ (realign_lt _ _) (realign_lt _ _),
    lowLane_pack _ _ (realign_lt _ _)⟩

theorem generated_alu_correct (c : Config) (x : PackedInputs) :
    evaluateDSP (generateGraph c) x = .ok (alu c x) := by
  cases h : c.subtract <;>
    simp [evaluateDSP, readWire, sourceWires, generateGraph, descriptor,
      evaluateNode, unsignedWord, dspParameters, alu, h]

theorem generated_casts_correct (c : Config) (p : Nat) :
    evaluateCasts (generateGraph c) p = castPair c.output c.tmpBp p := by
  simp [evaluateCasts, evaluateNode, generateGraph, descriptor, readWire,
    sourceWires, convertValue, unsignedWord, signedWord, castPair, cast,
    lowLane, highLane, TV.val]

/-- The generated register topology must have exactly the source's two DSP
stages. Both final Convert descriptors must declare the same cast delay. -/
def registeredTopology (g : GeneratedGraph) (latency : Nat) : Bool :=
  match g.nodes .DSP48E, g.nodes .cast_c_re, g.nodes .cast_c_im with
  | .dsp d, .convert _ lr er, .convert _ li ei =>
      d.aRegisters == 1 && d.bRegisters == 1 && d.cRegister && d.pRegister &&
      lr == latency && li == latency && !er && !ei
  | _, _, _ => false

theorem generated_topology (c : Config) :
    registeredTopology (generateGraph c) c.latency = true := by
  simp [registeredTopology, generateGraph, descriptor, dspParameters]

/-- A graph transition consumes the described topology, all input wires,
constant DSP controls, output slices/reinterpretations, and final Converts.
The target State retains the exact C/A/B, P and paired output register bank. -/
def generatedStep (c : Config) (x : Option Input) (t : Nat) (old : State c) :
    Except String (State c) := do
  let g := generateGraph c
  if registeredTopology g c.latency then
    let inputs ← match x with
      | none => .ok none
      | some v => do
          let a ← evaluateAlignment g v
          pure (some (⟨some t, a⟩ : Tagged PackedInputs))
    let p ← match old.inputRegisters with
      | none => .ok none
      | some v => do
          let y ← evaluateDSP g v.value
          pure (some (⟨v.origin, y⟩ : Tagged Nat))
    pure {
      inputRegisters := inputs, pRegister := p,
      castRegisters := shiftBank (mapTagged (evaluateCasts g) old.pRegister) old.castRegisters }
  else .error "caddsub_dsp48e: unsupported register topology"

theorem generated_step_correct (c : Config) (x : Option Input) (t : Nat) (old : State c) :
    generatedStep c x t old = .ok (step c x t old) := by
  simp only [generatedStep, generated_topology, ↓reduceIte,
    generated_alignment_correct, generated_alu_correct]
  cases x <;> cases h : old.inputRegisters <;>
    simp [step, admit, mapTagged, castOutput, generated_casts_correct, h]

/-- Explicit zero register convention of the Lean graph interpreter. The
source XML contains no public reset port and this is not a silicon power-on
claim. Static DSP control registers are initialized to their driving constants. -/
def generatedInitial (c : Config) : State c :=
  { inputRegisters := some ⟨none, ⟨0, 0, 0⟩⟩,
    pRegister := some ⟨none, 0⟩,
    castRegisters := fun _ =>
      mapTagged (evaluateCasts (generateGraph c)) (some ⟨none, 0⟩) }

theorem generated_initial_correct (c : Config) : generatedInitial c = initial c := by
  simp [generatedInitial, initial, inputZero, dspZero, boot, castOutput,
    mapTagged, generated_casts_correct]

def generatedStateAt (c : Config) (ins : InputHistory) : Nat → Except String (State c)
  | 0 => .ok (generatedInitial c)
  | t + 1 => do generatedStep c (ins t) t (← generatedStateAt c ins t)

theorem generated_state_correct (c : Config) (ins : InputHistory) (t : Nat) :
    generatedStateAt c ins t = .ok (stateAt c ins t) := by
  induction t with
  | zero => simp [generatedStateAt, generated_initial_correct, stateAt]
  | succ t ih => simp [generatedStateAt, ih, generated_step_correct, stateAt]

def generatedOutput (c : Config) (s : State c) : Result :=
  if h : c.latency = 0 then mapTagged (evaluateCasts (generateGraph c)) s.pRegister
  else s.castRegisters ⟨c.latency - 1, by omega⟩

theorem generated_output_correct (c : Config) (s : State c) :
    generatedOutput c s = output c s := by
  simp [generatedOutput, output, castOutput, mapTagged, generated_casts_correct]

def generatedExecute (c : Config) (ins : InputHistory) (t : Nat) : Except String Result := do
  pure (generatedOutput c (← generatedStateAt c ins t))

/-- Unbounded equivalence of the specialized graph interpreter and the
registered Circuit entry point; all histories and resolved configurations. -/
theorem generated_execute_correct (c : Config) (ins : InputHistory) (t : Nat) :
    generatedExecute c ins t = .ok (execute c ins t) := by
  simp [generatedExecute, generated_state_correct, generated_output_correct, execute]

end Casper.CaddsubDsp48e
