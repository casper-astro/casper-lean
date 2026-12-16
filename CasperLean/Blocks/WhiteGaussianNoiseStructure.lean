import CasperLean.Blocks.WhiteGaussianNoiseModel
import CasperLean.Blocks.U2nStructure

/-!
The source-shaped wrapper inventory for SLX SID 28160. The family source checker
matches the finite tables below to the pinned XML bytes. The Lean bridge proves
closure, unique drivers, complete port coverage, and the interpretation of each
wire by the executable child composition. XML extraction, MATLAB evaluation, and
vendor primitive implementation remain explicit external correspondence steps.
-/
namespace Casper.WhiteGaussianNoise

structure SourceNode where
  sid : Nat
  name : String
  blockType : String
  inputPorts : Nat
  outputPorts : Nat
  deriving DecidableEq, Repr

abbrev SourcePort := Nat × Nat
abbrev SourceWire := SourcePort × SourcePort

def sourceCatalogEntry : String := "casper_library_sources/White Gaussian Noise"
def sourceWrapperSID : Nat := 28160
def sourceSystemMember : String := "simulink/systems/system_28160.xml"

/-- Exact serialized block order. Inport and Outport graph arities are distinct
from the enclosing wrapper's two public inputs and two public outputs. -/
def sourceNodes : List SourceNode :=
  [⟨28161, "seed", "Inport", 0, 1⟩,
   ⟨28162, "ld", "Inport", 0, 1⟩,
   ⟨28210, "tt800_uprng", "Reference", 2, 1⟩,
   ⟨28211, "u2n", "Reference", 1, 2⟩,
   ⟨28165, "n1", "Outport", 1, 0⟩,
   ⟨28166, "n2", "Outport", 1, 0⟩]

/-- Exact serialized line order, using the source's one-based port numbers. -/
def sourceWires : List SourceWire :=
  [((28210, 1), (28211, 1)),
   ((28161, 1), (28210, 1)),
   ((28211, 1), (28165, 1)),
   ((28162, 1), (28210, 2)),
   ((28211, 2), (28166, 1))]

/-- SourceBlock and SourceType values, including the source's spelling. -/
def sourceChildReferences : List (Nat × String × String) :=
  [(28210, "$bdroot/tt800_uprng", "TT800 Uniform Psedo-Random Number Generator"),
   (28211, "$bdroot/u2n", "Uniform to Normal Converter")]

/-- Every behavior-related instance assignment on the two child references. -/
def sourceChildAssignments : List (Nat × String × String) :=
  [(28210, "seed", "seed"),
   (28211, "hideme", "off"),
   (28211, "log_lut_bitwidth", "u2n_log_lut_bitwidth"),
   (28211, "log_lut_binpoint", "u2n_log_lut_binpoint")]

/-- Public mask fields and their literal design-time defaults. -/
def sourceMaskParameters : List (String × String × String) :=
  [("seed", "edit", "hex2dec('32198754')"),
   ("u2n_log_lut_bitwidth", "edit", "9"),
   ("u2n_log_lut_binpoint", "edit", "7")]

def sourceSeedCallback : String :=
  "if str2num(get_param(gcb, 'seed')) == 0\n    error('Seed cannot be zero.')\nend"

/-- No wrapper initializer exists in the pinned mask. Child initialization is
the accepted TT800 initializer; it is not an extra parent validation stage. -/
def sourceWrapperInitialization : Option String := none

def sourceDefaultSeed : Nat := 0x32198754
def sourceDefaultLogWidth : Int := 9
def sourceDefaultLogBinaryPoint : Int := 7

/-- First-port numbering is recorded in bddefaults.xml; second ports are
explicitly numbered in system_28160.xml. The mask display uses these names. -/
def sourcePublicInputs : List (Nat × String × Nat) :=
  [(1, "seed", 28161), (2, "ld", 28162)]

def sourcePublicOutputs : List (Nat × String × Nat) :=
  [(1, "n1", 28165), (2, "n2", 28166)]

def sourceInputPorts : List SourcePort :=
  sourceNodes.flatMap fun node =>
    (List.range node.inputPorts).map fun p => (node.sid, p + 1)

def sourceOutputPorts : List SourcePort :=
  sourceNodes.flatMap fun node =>
    (List.range node.outputPorts).map fun p => (node.sid, p + 1)

theorem source_inventory :
    sourceWrapperSID = 28160 ∧ sourceNodes.length = 6 ∧
    sourceWires.length = 5 ∧ sourceMaskParameters.length = 3 ∧
    sourceChildReferences.length = 2 ∧ sourceChildAssignments.length = 4 ∧
    sourcePublicInputs.length = 2 ∧ sourcePublicOutputs.length = 2 := by decide

theorem source_unique_node_ids : (sourceNodes.map SourceNode.sid).Nodup := by decide

theorem source_wiring_closed :
    sourceWires.all (fun wire =>
      sourceOutputPorts.contains wire.1 && sourceInputPorts.contains wire.2) = true := by
  decide

theorem source_single_drivers : (sourceWires.map Prod.snd).Nodup := by decide

theorem source_every_input_driven :
    sourceInputPorts.all (fun port =>
      sourceWires.any (fun wire => wire.2 == port)) = true := by decide

theorem source_every_output_connected :
    sourceOutputPorts.all (fun port =>
      sourceWires.any (fun wire => wire.1 == port)) = true := by decide

theorem source_public_port_order :
    sourcePublicInputs = [(1, "seed", 28161), (2, "ld", 28162)] ∧
    sourcePublicOutputs = [(1, "n1", 28165), (2, "n2", 28166)] := by decide

theorem source_child_parameter_binding :
    sourceChildAssignments =
      [(28210, "seed", "seed"), (28211, "hideme", "off"),
       (28211, "log_lut_bitwidth", "u2n_log_lut_bitwidth"),
       (28211, "log_lut_binpoint", "u2n_log_lut_binpoint")] ∧
    sourceWrapperInitialization = none := by decide

/-- Literal mask callback transcription; raw MATLAB execution is not part of
this equality. Only the seed field has a callback in the pinned wrapper. -/
theorem source_mask_callback :
    sourceSeedCallback =
      "if str2num(get_param(gcb, 'seed')) == 0\n    error('Seed cannot be zero.')\nend" ∧
    sourceMaskParameters.map (fun p => p.1) =
      ["seed", "u2n_log_lut_bitwidth", "u2n_log_lut_binpoint"] := by decide

/-- This verifies the resolved default values used by the Lean model. It does
not claim that Lean executes MATLAB's hex2dec, str2num, or get_param. -/
theorem source_default_configuration :
    maskDefaults.initialSeed.toNat = sourceDefaultSeed ∧
    maskDefaults.logWidth = sourceDefaultLogWidth ∧
    maskDefaults.logBinaryPoint = sourceDefaultLogBinaryPoint ∧
    sourceDefaultSeed = 840533844 := by decide

/-- The uniform child supplies exactly the fixed input format used to resolve
the normal-converter child; the two configurable radial fields are preserved. -/
theorem source_resolved_child_configuration (c : Config) :
    (childConfig c).inputWidth = 32 ∧ (childConfig c).inputSigned = false ∧
    (childConfig c).inputBinaryPoint = 0 ∧
    (childConfig c).logWidth = c.logWidth ∧
    (childConfig c).logBinaryPoint = c.logBinaryPoint := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Semantic roles annotate source wires without inferring event identity from
payload equality. The role at each end of every edge is checked below. -/
inductive SourceSignal
  | seed | load | uniform | normal1 | normal2
  deriving DecidableEq, Repr

def sourceOutputSignal : Nat → Nat → Option SourceSignal
  | 28161, 1 => some .seed
  | 28162, 1 => some .load
  | 28210, 1 => some .uniform
  | 28211, 1 => some .normal1
  | 28211, 2 => some .normal2
  | _, _ => none

def sourceInputSignal : Nat → Nat → Option SourceSignal
  | 28210, 1 => some .seed
  | 28210, 2 => some .load
  | 28211, 1 => some .uniform
  | 28165, 1 => some .normal1
  | 28166, 1 => some .normal2
  | _, _ => none

theorem source_wire_roles :
    sourceWires.all (fun wire =>
      sourceOutputSignal wire.1.1 wire.1.2 == sourceInputSignal wire.2.1 wire.2.2 &&
      (sourceOutputSignal wire.1.1 wire.1.2).isSome) = true := by decide

inductive SourceValue
  | word32 (value : Casper.Blocks.Tt800Uprng.Word)
  | loadBit (value : Bool)
  | normalWord (value : Option Casper.U2n.Word)

def sourceSignalValue (c : Config) (images : Casper.U2n.Images)
    (input : Nat → Input) (t : Nat) : SourceSignal → SourceValue
  | .seed => .word32 (input t).seed
  | .load => .loadBit (input t).ld
  | .uniform => .word32 (uniformWord c input t)
  | .normal1 => .normalWord (output c images input t).1
  | .normal2 => .normalWord (output c images input t).2

def sourceOutputValue (c : Config) (images : Casper.U2n.Images)
    (input : Nat → Input) (t : Nat) (port : SourcePort) : Option SourceValue :=
  (sourceOutputSignal port.1 port.2).map (sourceSignalValue c images input t)

def sourceInputValue (c : Config) (images : Casper.U2n.Images)
    (input : Nat → Input) (t : Nat) (port : SourcePort) : Option SourceValue :=
  (sourceInputSignal port.1 port.2).map (sourceSignalValue c images input t)

/-- Every inventoried wire carries exactly the same interpreted value at its
source and destination, for arbitrary configurations, images, histories, clocks.
This is a local port-interpretation result, not an independent graph interpreter
or a proof about vendor execution. The nonreflexive behavioral refinement is in
the separate family contract and uses the accepted child correctness results. -/
theorem source_wire_semantics (c : Config) (images : Casper.U2n.Images)
    (input : Nat → Input) (t : Nat) (wire : SourceWire) (h : wire ∈ sourceWires) :
    sourceOutputValue c images input t wire.1 =
      sourceInputValue c images input t wire.2 := by
  simp only [sourceWires, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem source_public_output_semantics (c : Config) (images : Casper.U2n.Images)
    (input : Nat → Input) (t : Nat) :
    sourceInputValue c images input t (28165, 1) =
      some (.normalWord (output c images input t).1) ∧
    sourceInputValue c images input t (28166, 1) =
      some (.normalWord (output c images input t).2) := ⟨rfl, rfl⟩

/-- The source's sole inter-child wire passes the current TT800 word into the
accepted u2n interpreter, with no wrapper register or extra conversion stage. -/
theorem source_child_composition (c : Config) (images : Casper.U2n.Images)
    (input : Nat → Input) (t : Nat) :
    output c images input t =
      Casper.U2n.output (childConfig c) images
        (fun k => some ((Casper.Blocks.Tt800Uprng.run c.initialSeed input k).u.toNat)) t := rfl

/-- The accepted child source mapping evaluates both physical RAM write-enable
connections to zero throughout every wrapper history. -/
theorem source_child_ram_writes_disabled (c : Config) (images : Images)
    (input : Nat → Input) (t : Nat) :
    ((Casper.U2n.inputExpr 28200 3).bind (fun e =>
      Casper.U2n.eval (childConfig c) images (uniformSignal c input) e t)) = some 0 ∧
    ((Casper.U2n.inputExpr 28200 6).bind (fun e =>
      Casper.U2n.eval (childConfig c) images (uniformSignal c input) e t)) = some 0 :=
  Casper.U2n.source_ram_write_enable_values (childConfig c) images (uniformSignal c input) t

/-- Arbitrary memory addresses and data cannot mutate the resolved phase image
because the two source write enables are disabled. This is the existing child
transition model, specialized to the exact memory used by the wrapper. -/
theorem source_child_ram_history (images : Images)
    (addressA addressB dataA dataB : Nat → Nat) (t : Nat) :
    Casper.U2n.sourceRamRun images.sine (fun _ => false) (fun _ => false)
      addressA addressB dataA dataB t = images.sine :=
  Casper.U2n.sourceRamRun_readOnly images.sine addressA addressB dataA dataB t

theorem source_child_ram_read (images : Images)
    (addressA addressB dataA dataB : Nat → Nat) (t query : Nat) :
    Casper.U2n.sineRaw
      (Casper.U2n.sourceRamRun images.sine (fun _ => false) (fun _ => false)
        addressA addressB dataA dataB t) query = Casper.U2n.sineRaw images.sine query :=
  Casper.U2n.source_ram_resolved_read images.sine addressA addressB dataA dataB t query

end Casper.WhiteGaussianNoise
