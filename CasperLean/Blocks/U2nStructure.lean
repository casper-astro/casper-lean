import CasperLean.Blocks.U2nModel

/-!
Structural bridge for the source inventory transcribed from pinned SLX SID 28171.
The source checker independently matches these SID/name/port and wire tables to
all 26 source nodes and all 33 source wires, including the phase subsystem.
The Lean results connect that finite inventory to the executable expression
interpreter. XML extraction and vendor primitive implementations remain external.
-/
namespace Casper.U2n

structure SourceNode where
  sid : Nat
  name : String
  inputPorts : Nat
  outputPorts : Nat
  deriving DecidableEq, Repr

abbrev SourcePort := Nat × Nat
abbrev SourceWire := SourcePort × SourcePort

/-- Exact serialized node order. Public outports are terminals with one input;
Gateway Out diagnostics forward values to Scope and do not drive public outputs. -/
def sourceNodes : List SourceNode :=
  [⟨28172, "u", 0, 1⟩,
   ⟨28203, "Constant2", 0, 1⟩,
   ⟨28204, "Constant3", 0, 1⟩,
   ⟨28173, "Delay", 1, 1⟩,
   ⟨28174, "Delay1", 1, 1⟩,
   ⟨28175, "Delay2", 1, 1⟩,
   ⟨28176, "Gateway Out", 1, 1⟩,
   ⟨28177, "Gateway Out1", 1, 1⟩,
   ⟨28179, "Scope", 2, 0⟩,
   ⟨28181, "bottom_11", 1, 1⟩,
   ⟨28182, "log_lut", 1, 1⟩,
   ⟨28194, "phase_gen", 1, 2⟩,
   ⟨28183, "r_cos", 2, 1⟩,
   ⟨28184, "r_sin", 2, 1⟩,
   ⟨28200, "sincos_lut", 6, 2⟩,
   ⟨28185, "top_11", 1, 1⟩,
   ⟨28186, "n1", 1, 0⟩,
   ⟨28187, "n2", 1, 0⟩,
   ⟨28195, "In1", 0, 1⟩,
   ⟨28189, "BitBasher", 1, 3⟩,
   ⟨28192, "BitBasher1", 3, 1⟩,
   ⟨28193, "Delay3", 1, 1⟩,
   ⟨28191, "Inverter", 1, 1⟩,
   ⟨28190, "Logical", 2, 1⟩,
   ⟨28196, "ph_sin", 1, 0⟩,
   ⟨28197, "ph_cos", 1, 0⟩]

/-- Exact source wire order, using the one-based serialized port numbers. -/
def sourceWires : List SourceWire :=
  [((28183, 1), (28187, 1)),
   ((28183, 1), (28177, 1)),
   ((28184, 1), (28186, 1)),
   ((28184, 1), (28176, 1)),
   ((28182, 1), (28173, 1)),
   ((28172, 1), (28181, 1)),
   ((28172, 1), (28185, 1)),
   ((28185, 1), (28182, 1)),
   ((28177, 1), (28179, 2)),
   ((28176, 1), (28179, 1)),
   ((28173, 1), (28183, 1)),
   ((28173, 1), (28184, 1)),
   ((28174, 1), (28184, 2)),
   ((28175, 1), (28183, 2)),
   ((28181, 1), (28194, 1)),
   ((28194, 1), (28200, 1)),
   ((28200, 1), (28174, 1)),
   ((28200, 2), (28175, 1)),
   ((28194, 2), (28200, 4)),
   ((28203, 1), (28200, 2)),
   ((28203, 1), (28200, 5)),
   ((28204, 1), (28200, 3)),
   ((28204, 1), (28200, 6)),
   ((28189, 1), (28190, 1)),
   ((28189, 3), (28192, 3)),
   ((28189, 2), (28191, 1)),
   ((28189, 2), (28190, 2)),
   ((28191, 1), (28192, 2)),
   ((28190, 1), (28192, 1)),
   ((28193, 1), (28196, 1)),
   ((28195, 1), (28189, 1)),
   ((28195, 1), (28193, 1)),
   ((28192, 1), (28197, 1))]

/-- Expression at each actual source output port. -/
def outputExpr : Nat → Nat → Option Expr
  | 28172, 1 => some (.input)
  | 28203, 1 => some (.constant 0)
  | 28204, 1 => some (.constant 0)
  | 28173, 1 => some (radialDelay)
  | 28174, 1 => some (sineDelay)
  | 28175, 1 => some (cosineDelay)
  | 28176, 1 => some (n1)
  | 28177, 1 => some (n2)
  | 28181, 1 => some (bottom)
  | 28182, 1 => some (radialRom)
  | 28194, 1 => some (phaseSin)
  | 28194, 2 => some (phaseCos)
  | 28183, 1 => some (n2)
  | 28184, 1 => some (n1)
  | 28200, 1 => some (sineRamA)
  | 28200, 2 => some (sineRamB)
  | 28185, 1 => some (top)
  | 28195, 1 => some (bottom)
  | 28189, 1 => some (bit10)
  | 28189, 2 => some (bit9)
  | 28189, 3 => some (low9)
  | 28192, 1 => some (phaseCos)
  | 28193, 1 => some (phaseSin)
  | 28191, 1 => some (phaseInv)
  | 28190, 1 => some (phaseXor)
  | _, _ => none

/-- Expression supplied to each actual source input port. -/
def inputExpr : Nat → Nat → Option Expr
  | 28173, 1 => some (radialRom)
  | 28174, 1 => some (sineRamA)
  | 28175, 1 => some (sineRamB)
  | 28176, 1 => some (n1)
  | 28177, 1 => some (n2)
  | 28179, 1 => some (n1)
  | 28179, 2 => some (n2)
  | 28181, 1 => some (.input)
  | 28182, 1 => some (top)
  | 28194, 1 => some (bottom)
  | 28183, 1 => some (radialDelay)
  | 28183, 2 => some (cosineDelay)
  | 28184, 1 => some (radialDelay)
  | 28184, 2 => some (sineDelay)
  | 28200, 1 => some (phaseSin)
  | 28200, 2 => some (.constant 0)
  | 28200, 3 => some (.constant 0)
  | 28200, 4 => some (phaseCos)
  | 28200, 5 => some (.constant 0)
  | 28200, 6 => some (.constant 0)
  | 28185, 1 => some (.input)
  | 28186, 1 => some (n1)
  | 28187, 1 => some (n2)
  | 28189, 1 => some (bottom)
  | 28192, 1 => some (phaseXor)
  | 28192, 2 => some (phaseInv)
  | 28192, 3 => some (low9)
  | 28193, 1 => some (bottom)
  | 28191, 1 => some (bit9)
  | 28190, 1 => some (bit10)
  | 28190, 2 => some (bit9)
  | 28196, 1 => some (phaseSin)
  | 28197, 1 => some (phaseCos)
  | _, _ => none

def sourceInputPorts : List SourcePort :=
  sourceNodes.flatMap fun node => (List.range node.inputPorts).map fun p => (node.sid, p + 1)

def sourceOutputPorts : List SourcePort :=
  sourceNodes.flatMap fun node => (List.range node.outputPorts).map fun p => (node.sid, p + 1)

def sourcePublicInputs : List (Nat × String) := [(1, "u")]
def sourcePublicOutputs : List (Nat × String) := [(1, "n1"), (2, "n2")]
def sourceControlPorts : List String := []
def sourceSidebandPorts : List String := []

theorem source_inventory_cardinality : sourceNodes.length = 26 ∧
    sourceWires.length = 33 ∧ sourceInputPorts.length = 33 ∧
    sourceOutputPorts.length = 25 := by decide

theorem source_node_ids_unique : (sourceNodes.map (·.sid)).Nodup := by decide

/-- Every declared source input is wired exactly once, including the permanently
zero RAM data/write-enable ports and both diagnostic Scope inputs. -/
theorem source_all_inputs_wired : (sourceWires.map (·.2)).Nodup ∧
    (sourceWires.map (·.2)).toFinset = sourceInputPorts.toFinset := by decide

theorem source_maps_total :
    (sourceInputPorts.all fun p => (inputExpr p.1 p.2).isSome) = true ∧
    (sourceOutputPorts.all fun p => (outputExpr p.1 p.2).isSome) = true := by decide

/-- A shared, present expression for every serialized wire. Neither end can
pass this theorem by having an absent mapping. -/
theorem source_wire_present (w : SourceWire) (hw : w ∈ sourceWires) :
    ∃ e, outputExpr w.1.1 w.1.2 = some e ∧ inputExpr w.2.1 w.2.2 = some e := by
  simp only [sourceWires, List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, rfl⟩

/-- The represented expressions preserve every source connection. -/
theorem source_wiring (w : SourceWire) (hw : w ∈ sourceWires) :
    outputExpr w.1.1 w.1.2 = inputExpr w.2.1 w.2.2 := by
  obtain ⟨e, hs, hd⟩ := source_wire_present w hw
  rw [hs, hd]

/-- Exact hierarchy boundary: the child's In1 receives the parent's phase input,
and the child's two terminal values are the parent's two phase outputs. -/
theorem source_hierarchy :
    inputExpr 28194 1 = outputExpr 28195 1 ∧
    outputExpr 28194 1 = inputExpr 28196 1 ∧
    outputExpr 28194 2 = inputExpr 28197 1 := ⟨rfl, rfl, rfl⟩

/-- No reset, enable, valid/ready, resync, backpressure, or sideband port exists. -/
theorem source_public_interface :
    sourcePublicInputs = [(1, "u")] ∧
    sourcePublicOutputs = [(1, "n1"), (2, "n2")] ∧
    sourceControlPorts = [] ∧ sourceSidebandPorts = [] ∧
    outputExpr 28172 1 = some .input ∧
    inputExpr 28186 1 = some n1 ∧ inputExpr 28187 1 = some n2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Actual public Word outputs evaluate precisely the two mapped terminal values. -/
theorem source_public_execution (c : Config) (images : Images) (input : Signal) (t : Nat) :
    (output c images input t).1 =
      ((inputExpr 28186 1).bind (fun e => eval c images input e t)).map (pack c) ∧
    (output c images input t).2 =
      ((inputExpr 28187 1).bind (fun e => eval c images input e t)).map (pack c) :=
  ⟨rfl, rfl⟩

/-- Source primitive composition, including exact serialized latency settings.
The address-only RAM specialization is justified by the zero-write facts below. -/
theorem source_primitive_composition :
    outputExpr 28203 1 = some (.constant 0) ∧
    outputExpr 28204 1 = some (.constant 0) ∧
    outputExpr 28181 1 = (inputExpr 28181 1).map (.slice 0 11) ∧
    outputExpr 28185 1 = (inputExpr 28185 1).map Expr.top ∧
    outputExpr 28182 1 = (inputExpr 28182 1).map (fun e => .delay 6 (.radial e)) ∧
    outputExpr 28173 1 = (inputExpr 28173 1).map (.delay 1) ∧
    outputExpr 28174 1 = (inputExpr 28174 1).map (.delay 1) ∧
    outputExpr 28175 1 = (inputExpr 28175 1).map (.delay 1) ∧
    outputExpr 28193 1 = (inputExpr 28193 1).map (.delay 1) ∧
    outputExpr 28189 1 = (inputExpr 28189 1).map (.slice 10 1) ∧
    outputExpr 28189 2 = (inputExpr 28189 1).map (.slice 9 1) ∧
    outputExpr 28189 3 = (inputExpr 28189 1).map (.slice 0 9) ∧
    outputExpr 28190 1 = (do
      let a ← inputExpr 28190 1
      let b ← inputExpr 28190 2
      pure (.delay 1 (.xor1 a b))) ∧
    outputExpr 28191 1 = (inputExpr 28191 1).map (fun e => .delay 1 (.invert1 e)) ∧
    outputExpr 28192 1 = (do
      let a ← inputExpr 28192 1
      let b ← inputExpr 28192 2
      let lo ← inputExpr 28192 3
      pure (.concat 9 (.concat 1 a b) lo)) ∧
    outputExpr 28200 1 = (inputExpr 28200 1).map (fun e => .delay 1 (.sine e)) ∧
    outputExpr 28200 2 = (inputExpr 28200 4).map (fun e => .delay 1 (.sine e)) ∧
    outputExpr 28183 1 = (do
      let r ← inputExpr 28183 1
      let s ← inputExpr 28183 2
      pure (.delay 3 (.multiply r s))) ∧
    outputExpr 28184 1 = (do
      let r ← inputExpr 28184 1
      let s ← inputExpr 28184 2
      pure (.delay 3 (.multiply r s))) ∧
    outputExpr 28176 1 = inputExpr 28176 1 ∧
    outputExpr 28177 1 = inputExpr 28177 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Fixed zero on both write-data ports and both write-enable ports. -/
theorem source_ram_write_ports :
    inputExpr 28200 2 = some (.constant 0) ∧
    inputExpr 28200 3 = some (.constant 0) ∧
    inputExpr 28200 5 = some (.constant 0) ∧
    inputExpr 28200 6 = some (.constant 0) := ⟨rfl, rfl, rfl, rfl⟩

/-- The actual interpreter evaluates both write-enable expressions to present
zero on every clock, for every input history, configuration, and table image. -/
theorem source_ram_write_enable_values
    (c : Config) (images : Images) (input : Signal) (t : Nat) :
    ((inputExpr 28200 3).bind (fun e => eval c images input e t)) = some 0 ∧
    ((inputExpr 28200 6).bind (fun e => eval c images input e t)) = some 0 := ⟨rfl, rfl⟩

/-- With both writes disabled, either ordering of the two ports preserves the
whole memory; simultaneous-write priority is therefore inapplicable here. -/
theorem source_ram_disabled_composition (image : Nat → Nat)
    (addressA addressB dataA dataB : Nat) :
    memoryWrite (memoryWrite image false addressA dataA) false addressB dataB = image ∧
    memoryWrite (memoryWrite image false addressB dataB) false addressA dataA = image :=
  ⟨rfl, rfl⟩

/-- A concrete two-port memory transition. Port B is applied last in this
auxiliary operational model. That choice is immaterial on the source's two
hardwired-false write enables; no vendor simultaneous-write rule is claimed. -/
def sourceRamStep (image : Nat → Nat) (enableA enableB : Bool)
    (addressA addressB dataA dataB : Nat) : Nat → Nat :=
  memoryWrite (memoryWrite image enableA addressA dataA) enableB addressB dataB

@[simp] theorem sourceRamStep_disabled (image : Nat → Nat)
    (addressA addressB dataA dataB : Nat) :
    sourceRamStep image false false addressA addressB dataA dataB = image := rfl

/-- Arbitrary finite execution of the concrete two-port memory transitions. -/
def sourceRamRun (image : Nat → Nat) (enableA enableB : Nat → Bool)
    (addressA addressB dataA dataB : Nat → Nat) : Nat → Nat → Nat
  | 0 => image
  | t + 1 => sourceRamStep
      (sourceRamRun image enableA enableB addressA addressB dataA dataB t)
      (enableA t) (enableB t) (addressA t) (addressB t) (dataA t) (dataB t)

/-- Both disabled write ports preserve the whole initial image for arbitrary
addresses, data, and unbounded operation, proved from the two-port transition. -/
theorem sourceRamRun_readOnly (image : Nat → Nat)
    (addressA addressB dataA dataB : Nat → Nat) (t : Nat) :
    sourceRamRun image (fun _ => false) (fun _ => false)
      addressA addressB dataA dataB t = image := by
  induction t with
  | zero => rfl
  | succ t ih => simpa only [sourceRamRun, sourceRamStep_disabled] using ih

/-- The interpreter's immutable, normalized phase-table read agrees with every
read of the actual two-port transition model on the source's disabled writes. -/
theorem source_ram_resolved_read (image : Nat → Nat)
    (addressA addressB dataA dataB : Nat → Nat) (t query : Nat) :
    sineRaw (sourceRamRun image (fun _ => false) (fun _ => false)
      addressA addressB dataA dataB t) query = sineRaw image query := by
  rw [sourceRamRun_readOnly]

/-- Both source RAM output paths have exactly one cycle of read latency and
the same immutable image, with no cross-port correctness hypothesis. -/
theorem source_ram_read_paths (c : Config) (images : Images) (input : Signal) (t : Nat) :
    eval c images input sineRamA t =
      delaySignal 1 (fun s => (eval c images input phaseSin s).map
        (sineRaw images.sine)) t ∧
    eval c images input sineRamB t =
      delaySignal 1 (fun s => (eval c images input phaseCos s).map
        (sineRaw images.sine)) t := ⟨rfl, rfl⟩

/-- Scope is only a diagnostic sink. -/
theorem source_scope_no_outputs (port : Nat) : outputExpr 28179 port = none := by
  rfl

end Casper.U2n
