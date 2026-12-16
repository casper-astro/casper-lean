import CasperLean.Blocks.DecFirPipeline
import CasperLean.Blocks.DecFirSource
import CasperLean.Blocks.DecFirSync

/-!
Clocked hierarchical circuit for the resolved decimating FIR. Each delay is a
cascade of operational one-clock registers; each adder tree is the source's
pair/odd-tail stage construction. Data uses logical unknown/fill `none`, not
a physical valid pin. It has no current-sample guard and is not Netlist.run.
-/
namespace Casper.DecFir

def forwardChain : Nat → Signal → Signal
  | 0, x => x
  | n + 1, x => pipe 1 (forwardChain n x)

def frontExecute (x : Inputs) (col lane : Nat) (side : Side) : Signal :=
  forwardChain col (inputSignal x lane side)

/-- Return from the last forward register, then one backward register in each
later column. The child reverses backward lanes at its tap input. -/
def backExecute (c : Config) (x : Inputs) (col lane : Nat) (side : Side) : Signal :=
  forwardChain (c.columns - 1 - col)
    (forwardChain c.columns (inputSignal x (c.lanes - 1 - lane) side))

def tapExecute (c : Config) (r : ArithmeticResolution) (x : Inputs)
    (col lane : Nat) (side : Side) : Signal :=
  let product := fun w => Casper.FirDblTap.mulValue (productPrecision r col lane side)
    (coefficientWord c r col lane) w
  if c.folded then
    pipe c.multLatency (fun t => mapSample product
      (pipe c.addLatency (fun u => combineSamples
        (Casper.FirDblTap.addValue (r.preSubtract col lane side) (prePrecision r col lane side))
        (frontExecute x col lane side u) (backExecute c x col lane side u)) t))
  else pipe c.multLatency (fun t => mapSample product (frontExecute x col lane side t))

def columnExecute (c : Config) (r : ArithmeticResolution) (x : Inputs)
    (col : Nat) (side : Side) : Signal :=
  treeExec (Casper.FirDblTap.addValue r.treeSubtract r.treePrecision)
    c.addLatency (ceilLog2 c.lanes)
    ((List.range c.lanes).map fun lane => tapExecute c r x col lane side)

def sumExecute (c : Config) (r : ArithmeticResolution) (x : Inputs) (side : Side) : Signal :=
  treeExec (Casper.FirDblTap.addValue r.treeSubtract r.treePrecision)
    c.addLatency (ceilLog2 c.columns)
    ((List.range c.columns).map fun col => columnExecute c r x col side)

def componentExecute (c : Config) (r : ArithmeticResolution) (x : Inputs)
    (side : Side) : Signal :=
  pipe c.convLatency (fun t => mapSample (finalValue c r) (sumExecute c r x side t))

def dataExecute (c : Config) (r : ArithmeticResolution) (x : Inputs) : Signal :=
  fun t => combineSamples (packValue c)
    (componentExecute c r x .real t) (componentExecute c r x .imag t)

/-! Independent public contract: explicitly indexed contributing source events.
No definition in this section calls a data executor or a register interpreter. -/

def inputAtAge (x : Inputs) (age lane : Nat) (side : Side) (frame : Nat) : Sample :=
  if frame < age then none else
    (x lane side (frame - age)).map fun w => ⟨w, [⟨lane, side, frame - age⟩]⟩

def tapFrame (c : Config) (r : ArithmeticResolution) (x : Inputs)
    (col lane : Nat) (side : Side) (frame : Nat) : Sample :=
  let input := if c.folded then
      combineSamples
        (Casper.FirDblTap.addSpec (r.preSubtract col lane side) (prePrecision r col lane side))
        (inputAtAge x col lane side frame)
        (inputAtAge x (c.columns + (c.columns - 1 - col)) (c.lanes - 1 - lane) side frame)
    else inputAtAge x col lane side frame
  mapSample (Casper.FirDblTap.mulSpec (productPrecision r col lane side)
    (coefficientWord c r col lane)) input

def columnFrame (c : Config) (r : ArithmeticResolution) (x : Inputs)
    (col : Nat) (side : Side) (frame : Nat) : Sample :=
  treeValue (Casper.FirDblTap.addSpec r.treeSubtract r.treePrecision)
    (ceilLog2 c.lanes) ((List.range c.lanes).map fun lane => tapFrame c r x col lane side frame)

def sumFrame (c : Config) (r : ArithmeticResolution) (x : Inputs)
    (side : Side) (frame : Nat) : Sample :=
  treeValue (Casper.FirDblTap.addSpec r.treeSubtract r.treePrecision)
    (ceilLog2 c.columns) ((List.range c.columns).map fun col => columnFrame c r x col side frame)

def finalSpec (c : Config) (r : ArithmeticResolution) (x : Word) : Word :=
  Casper.FirDblTap.encode (outputFormat c) r.outputOverflow
    (Casper.FirDblTap.requant c.quantization.toQuant (shiftSpec c r x).format.bp c.outBP
      (Casper.FirDblTap.decode (shiftSpec c r x)))

def componentFrame (c : Config) (r : ArithmeticResolution) (x : Inputs)
    (side : Side) (frame : Nat) : Sample :=
  mapSample (finalSpec c r) (sumFrame c r x side frame)

def frameResult (c : Config) (r : ArithmeticResolution) (x : Inputs) (frame : Nat) : Sample :=
  combineSamples (packValue c)
    (componentFrame c r x .real frame) (componentFrame c r x .imag frame)

def dataSpecification (c : Config) (r : ArithmeticResolution) (x : Inputs) (t : Nat) : Sample :=
  if t < c.pipelineDepth then none else frameResult c r x (t - c.pipelineDepth)

def tapLatency (c : Config) : Nat := (if c.folded then c.addLatency else 0) + c.multLatency
def columnLatency (c : Config) : Nat := tapLatency c + ceilLog2 c.lanes * c.addLatency
def sumLatency (c : Config) : Nat := columnLatency c + c.outerLatency

theorem forward_chain_pipeline (d : Nat) (x : Signal) : forwardChain d x = pipe d x := by
  induction d with
  | zero => rfl
  | succ d ih => rw [forwardChain, ih, pipe_compose]

theorem front_source_history (x : Inputs) (col lane : Nat) (side : Side) :
    frontExecute x col lane side = inputAtAge x col lane side := by
  funext frame
  simp only [frontExecute, forward_chain_pipeline, pipe_history, history, inputAtAge, inputSignal]

theorem back_source_history (c : Config) (x : Inputs) (col lane : Nat) (side : Side) :
    backExecute c x col lane side =
      inputAtAge x (c.columns + (c.columns - 1 - col)) (c.lanes - 1 - lane) side := by
  unfold backExecute
  simp only [forward_chain_pipeline]
  rw [pipe_compose]
  funext frame
  simp only [pipe_history, history, inputAtAge, inputSignal]

theorem tap_execute_contract (c : Config) (r : ArithmeticResolution) (x : Inputs)
    (col lane : Nat) (side : Side) :
    tapExecute c r x col lane side = pipe (tapLatency c) (tapFrame c r x col lane side) := by
  have hm : Casper.FirDblTap.mulValue (productPrecision r col lane side)
      (coefficientWord c r col lane) =
      Casper.FirDblTap.mulSpec (productPrecision r col lane side) (coefficientWord c r col lane) := by
    funext w
    exact Casper.FirDblTap.mulValue_eq_spec _ _ _
  have ha : Casper.FirDblTap.addValue (r.preSubtract col lane side) (prePrecision r col lane side) =
      Casper.FirDblTap.addSpec (r.preSubtract col lane side) (prePrecision r col lane side) := by
    funext a b
    exact Casper.FirDblTap.addValue_eq_spec _ _ _ _
  unfold tapExecute tapFrame tapLatency
  cases hf : c.folded <;>
    simp only [Bool.false_eq_true, ite_false,
      ite_true, Nat.zero_add, hm, ha, front_source_history, back_source_history]
  rw [pipe_map, pipe_compose]

theorem tree_arithmetic_eq (r : ArithmeticResolution) :
    Casper.FirDblTap.addValue r.treeSubtract r.treePrecision =
      Casper.FirDblTap.addSpec r.treeSubtract r.treePrecision := by
  funext a b
  exact Casper.FirDblTap.addValue_eq_spec _ _ _ _

theorem column_execute_contract (c : Config) (r : ArithmeticResolution) (x : Inputs)
    (col : Nat) (side : Side) :
    columnExecute c r x col side = pipe (columnLatency c) (columnFrame c r x col side) := by
  unfold columnExecute
  simp only [tap_execute_contract]
  rw [tree_arithmetic_eq]
  unfold columnFrame
  simpa only [List.map_map, Function.comp_def, columnLatency, columnFrame] using
    tree_uniform_pipeline (Casper.FirDblTap.addSpec r.treeSubtract r.treePrecision)
      (ceilLog2 c.lanes) c.addLatency (tapLatency c)
      ((List.range c.lanes).map fun lane => tapFrame c r x col lane side)

theorem sum_execute_contract (c : Config) (r : ArithmeticResolution) (x : Inputs)
    (side : Side) :
    sumExecute c r x side = pipe (sumLatency c) (sumFrame c r x side) := by
  unfold sumExecute
  simp only [column_execute_contract]
  rw [tree_arithmetic_eq]
  unfold sumFrame
  simpa only [List.map_map, Function.comp_def, sumLatency, Config.outerLatency, sumFrame] using
    tree_uniform_pipeline (Casper.FirDblTap.addSpec r.treeSubtract r.treePrecision)
      (ceilLog2 c.columns) c.addLatency (columnLatency c)
      ((List.range c.columns).map fun col => columnFrame c r x col side)

theorem final_arithmetic_contract (c : Config) (r : ArithmeticResolution) :
    finalValue c r = finalSpec c r := by
  funext x
  unfold finalValue convertValue finalSpec
  rw [shift_arithmetic_contract]

theorem pipeline_depth_arithmetic (c : Config) :
    sumLatency c + c.convLatency = c.pipelineDepth := by
  simp only [sumLatency, columnLatency, tapLatency, Config.pipelineDepth,
    Config.preSyncLatency, Config.outerLatency]
  omega

theorem component_execute_contract (c : Config) (r : ArithmeticResolution) (x : Inputs)
    (side : Side) :
    componentExecute c r x side = pipe c.pipelineDepth (componentFrame c r x side) := by
  unfold componentExecute componentFrame
  rw [sum_execute_contract, final_arithmetic_contract, pipe_map, pipe_compose,
    pipeline_depth_arithmetic]

/-- Principal data theorem: all parameters, all optional histories, all clocks.
There is no assumed output equality, StepContract, or child correctness premise. -/
theorem data_execute_correct (c : Config) (r : ArithmeticResolution) (x : Inputs) (t : Nat) :
    dataExecute c r x t = dataSpecification c r x t := by
  have h : dataExecute c r x = pipe c.pipelineDepth (frameResult c r x) := by
    unfold dataExecute frameResult
    rw [component_execute_contract, component_execute_contract, pipe_combine]
  rw [h, pipe_history]
  rfl

theorem data_delivery (c : Config) (r : ArithmeticResolution) (x : Inputs) (frame : Nat) :
    dataExecute c r x (frame + c.pipelineDepth) = frameResult c r x frame := by
  rw [data_execute_correct]
  have h : ¬ frame + c.pipelineDepth < c.pipelineDepth := by omega
  simp [dataSpecification, h]

theorem data_pipeline_startup (c : Config) (r : ArithmeticResolution) (x : Inputs) (t : Nat)
    (h : t < c.pipelineDepth) : dataExecute c r x t = none := by
  rw [data_execute_correct]
  simp [dataSpecification, h]

end Casper.DecFir
