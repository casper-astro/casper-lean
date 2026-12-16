import CasperLean.Blocks.Cmult4bitSlArithmetic
import CasperLean.Blocks.Cmult4bitSlFixedPoint
import CasperLean.Blocks.Cmult4bitSlProofs

/- Exact resolved drawing of the unstarred SID 146 subsystem.
The XML extraction and Xilinx primitive interpretation are external boundaries;
the graph interpreter and its arithmetic correspondence below are kernel checked. -/
namespace Casper.Cmult4bitSl

def sourceCatalog : String := "casper_library_multipliers/cmult_4bit_sl"
def sourcePin : String := "ae0a1f9e9c6024a59410d6ca41f0443e9f646898"

def sourcePorts : List (String × Nat × Nat) :=
  [("a", 249, 1), ("b", 250, 2), ("c", 251, 3), ("d", 252, 4),
   ("real", 259, 1), ("imag", 260, 2)]

def sourceNodes : List (String × Nat × String) :=
  [("a", 249, "Inport"), ("b", 250, "Inport"),
   ("c", 251, "Inport"), ("d", 252, "Inport"),
   ("ac", 253, "xbsIndex_r4/Mult"), ("ad", 254, "xbsIndex_r4/Mult"),
   ("bc", 255, "xbsIndex_r4/Mult"), ("bd", 256, "xbsIndex_r4/Mult"),
   ("imag_sum", 257, "xbsIndex_r4/AddSub"), ("real_sum", 258, "xbsIndex_r4/AddSub"),
   ("real", 259, "Outport"), ("imag", 260, "Outport")]

def sourceParameters : List (String × Int) :=
  [("mult_latency", 1), ("add_latency", 0)]

def sourceModes : List (Nat × String) :=
  [(257, "Addition"), (258, "Subtraction")]

def sourceWires : List ((Nat × Nat) × (Nat × Nat)) :=
  [((257, 1), (260, 1)), ((258, 1), (259, 1)),
   ((252, 1), (256, 2)), ((252, 1), (254, 2)),
   ((250, 1), (256, 1)), ((250, 1), (255, 1)),
   ((251, 1), (253, 2)), ((251, 1), (255, 2)),
   ((249, 1), (253, 1)), ((249, 1), (254, 1)),
   ((254, 1), (257, 2)), ((255, 1), (257, 1)),
   ((256, 1), (258, 2)), ((253, 1), (258, 1))]

def sourceDriver (destination port : Nat) : Nat :=
  ((sourceWires.find? (fun wire => wire.2 == (destination, port))).map
    (fun wire => wire.1.1)).getD 0

def sourceInput (x : Input) (sid : Nat) : Int :=
  if sid = 249 then x.a else if sid = 250 then x.b else
  if sid = 251 then x.c else if sid = 252 then x.d else 0

def sourceMode (sid : Nat) : String :=
  ((sourceModes.find? (fun entry => entry.1 == sid)).map Prod.snd).getD ""

def sourceNodeValue (x : Input) (env : Nat → Int)
    (node : String × Nat × String) : Int :=
  let sid := node.2.1
  let kind := node.2.2
  let u := env (sourceDriver sid 1)
  let v := env (sourceDriver sid 2)
  if kind = "Inport" then sourceInput x sid
  else if kind = "xbsIndex_r4/Mult" then u * v
  else if kind = "xbsIndex_r4/AddSub" then
    if sourceMode sid = "Subtraction" then u - v else u + v
  else if kind = "Outport" then u else 0

def sourceEvalStep (x : Input) (env : Nat → Int)
    (node : String × Nat × String) : Nat → Int :=
  fun sid => if sid = node.2.1 then sourceNodeValue x env node else env sid

def sourceEnvironment (x : Input) : Nat → Int :=
  sourceNodes.foldl (sourceEvalStep x) (fun _ => 0)

/-- Resolve the two output ports after the four entries for public inputs. -/
def sourceReadout (env : Nat → Int) : Output :=
  let sid := fun port => (((sourcePorts.drop 4).find? (fun p => p.2.2 == port)).map
    (fun p => p.2.1)).getD 0
  ⟨env (sid 1), env (sid 2)⟩

/-- Arbitrary environments can distinguish a public sink from its driver. -/
theorem source_readout (env : Nat → Int) :
    sourceReadout env = ⟨env 259, env 260⟩ := by rfl

def sourceGraph (x : Input) : Output :=
  sourceReadout (sourceEnvironment x)

/-- The latency expression and saved precision, arithmetic, width and binary point
for each primitive. Full precision leaves the last three fields inactive. -/
def sourceSettings : List (Nat × String × String × String × Nat × Nat) :=
  [(253, "mult_latency", "Full", "Signed  (2's comp)", 7, 6),
   (254, "mult_latency", "Full", "Signed  (2's comp)", 7, 6),
   (255, "mult_latency", "Full", "Signed  (2's comp)", 7, 6),
   (256, "mult_latency", "Full", "Signed  (2's comp)", 7, 6),
   (257, "add_latency", "Full", "Unsigned", 8, 2),
   (258, "add_latency", "Full", "Unsigned", 8, 2)]

def sourceDelay (c : Config) (sid : Nat) : Nat :=
  let key := ((sourceSettings.find? (fun row => row.1 == sid)).map
    (fun row => row.2.1)).getD ""
  if key = "mult_latency" then c.multLatency else
  if key = "add_latency" then c.addLatency else 0

/-- The complete interface, topological order, identities and operation selectors. -/
theorem source_node_inventory :
    sourcePorts = [("a", 249, 1), ("b", 250, 2), ("c", 251, 3), ("d", 252, 4),
      ("real", 259, 1), ("imag", 260, 2)] ∧
    sourceNodes = [("a", 249, "Inport"), ("b", 250, "Inport"),
      ("c", 251, "Inport"), ("d", 252, "Inport"),
      ("ac", 253, "xbsIndex_r4/Mult"), ("ad", 254, "xbsIndex_r4/Mult"),
      ("bc", 255, "xbsIndex_r4/Mult"), ("bd", 256, "xbsIndex_r4/Mult"),
      ("imag_sum", 257, "xbsIndex_r4/AddSub"), ("real_sum", 258, "xbsIndex_r4/AddSub"),
      ("real", 259, "Outport"), ("imag", 260, "Outport")] ∧
    sourceModes = [(257, "Addition"), (258, "Subtraction")] ∧
    (sourceNodes.map (fun n => n.2.1)).Nodup := by decide

/-- Check fan-in in destination order, independently of the order of XML branches.
All sources use output 1. Each primitive has two inputs and each sink has one. -/
theorem source_routing :
    sourceWires.length = 14 ∧ (sourceWires.map Prod.snd).Nodup ∧
    sourceWires.all (fun w => w.1.2 == 1) = true ∧
    [253, 254, 255, 256, 257, 258].map (fun sid =>
      (sourceDriver sid 1, sourceDriver sid 2)) =
      [(249, 251), (249, 252), (250, 251), (250, 252), (255, 254), (253, 256)] ∧
    sourceDriver 259 1 = 258 ∧ sourceDriver 260 1 = 257 := by decide

theorem source_child_settings (c : Config) :
    sourceSettings =
      [(253, "mult_latency", "Full", "Signed  (2's comp)", 7, 6),
       (254, "mult_latency", "Full", "Signed  (2's comp)", 7, 6),
       (255, "mult_latency", "Full", "Signed  (2's comp)", 7, 6),
       (256, "mult_latency", "Full", "Signed  (2's comp)", 7, 6),
       (257, "add_latency", "Full", "Unsigned", 8, 2),
       (258, "add_latency", "Full", "Unsigned", 8, 2)] ∧
    [253, 254, 255, 256, 257, 258].map (sourceDelay c) =
      [c.multLatency, c.multLatency, c.multLatency, c.multLatency, c.addLatency, c.addLatency] :=
  ⟨rfl, rfl⟩

/-- The value of every arithmetic child as computed by the wire interpreter. -/
theorem source_child_values (x : Input) :
    sourceEnvironment x 253 = x.a * x.c ∧
    sourceEnvironment x 254 = x.a * x.d ∧
    sourceEnvironment x 255 = x.b * x.c ∧
    sourceEnvironment x 256 = x.b * x.d ∧
    sourceEnvironment x 257 = x.b * x.c + x.a * x.d ∧
    sourceEnvironment x 258 = x.a * x.c - x.b * x.d := by
  simp [sourceEnvironment, sourceNodes, sourceEvalStep, sourceNodeValue,
    sourceInput, sourceDriver, sourceWires, sourceMode, sourceModes]

/-- Sufficient signed encodings for the six exact values on a signed four-bit grid. -/
theorem source_four_bit_widths (x : Input) (hx : FourBitInput x) :
    FitsSigned 8 (sourceEnvironment x 253) ∧ FitsSigned 8 (sourceEnvironment x 254) ∧
    FitsSigned 8 (sourceEnvironment x 255) ∧ FitsSigned 8 (sourceEnvironment x 256) ∧
    FitsSigned 9 (sourceEnvironment x 257) ∧ FitsSigned 8 (sourceEnvironment x 258) := by
  obtain ⟨ac, ad, bc, bd, imag, real⟩ := source_child_values x
  rw [ac, ad, bc, bd, imag, real, Int.add_comm]
  have prod {a b : Int} (ha : FourBit a) (hb : FourBit b) : FitsSigned 8 (a * b) := by
    have h := fourBit_mul_bounds ha hb
    change 0 < 8 ∧ -128 ≤ a * b ∧ a * b < 128
    omega
  obtain ⟨ha, hb, hc, hd⟩ := hx
  exact ⟨prod ha hc, prod ha hd, prod hb hc, prod hb hd,
    (fourBit_outputs_fit_signed_nine x ⟨ha, hb, hc, hd⟩).2,
    fourBit_real_fits_signed_eight x ⟨ha, hb, hc, hd⟩⟩

theorem source_shape : sourceNodes.length = 12 ∧ sourceWires.length = 14 ∧
    sourcePorts.length = 6 ∧ sourceParameters.length = 2 := by decide

theorem source_unique_destinations :
    (sourceWires.map Prod.snd).Nodup := by decide

theorem source_operation_modes :
    sourceMode 257 = "Addition" ∧ sourceMode 258 = "Subtraction" := by decide

theorem source_defaults : sourceParameters = [("mult_latency", 1), ("add_latency", 0)] := rfl

theorem source_model_defaults :
    sourceParameters = [("mult_latency", (libraryDefault.multLatency : Int)),
      ("add_latency", (libraryDefault.addLatency : Int))] := by rfl

theorem source_graph_correct (x : Input) : sourceGraph x = multiplySpec x := by
  rw [sourceGraph, source_readout, sourceEnvironment]
  simp [sourceNodes, sourceEvalStep, sourceNodeValue, sourceInput, sourceDriver,
    sourceWires, sourceMode, sourceModes, multiplySpec, Int.add_comm]

theorem source_execute_contract (c : Config) (input : Nat → Option Input) (t : Nat) :
    execute c input t =
      if totalLatency c ≤ t then
        (input (t - totalLatency c)).map
          (fun x => Sample.mk (t - totalLatency c) (sourceGraph x))
      else none := by
  rw [execute_contract]
  simp only [traceSpec, source_graph_correct]

/-- Observe all four product banks of the recursive execution using the
corresponding child values and per-SID mask delays. -/
theorem source_product_banks (c : Config) (input : Nat → Option Input) (t : Nat) :
    let p := productOutputs c (machineAt c input t).products (inputAt input t)
    let event := fun sid => delayed (sourceDelay c sid)
      (fun k => mapSample (fun x => sourceEnvironment x sid) (inputAt input k)) t
    p.ac = event 253 ∧ p.ad = event 254 ∧ p.bc = event 255 ∧ p.bd = event 256 := by
  rw [machineAt_eq_stateAt]
  dsimp only [stateAt, productOutputs, productsAt]
  simp only [readBank_bankAt]
  have ac (x : Input) := (source_child_values x).1
  have ad (x : Input) := (source_child_values x).2.1
  have bc (x : Input) := (source_child_values x).2.2.1
  have bd (x : Input) := (source_child_values x).2.2.2.1
  simp only [ac, ad, bc, bd, productInputs, multiplyChildren]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Read both result banks separately, including bypass at zero depth. -/
theorem source_sum_banks (c : Config) (input : Nat → Option Input) (t : Nat) :
    let s := machineAt c input t
    let sums := sumInputs (productOutputs c s.products (inputAt input t))
    readBank c.addLatency s.realRegs sums.real =
      delayed (sourceDelay c 253 + sourceDelay c 258)
        (fun k => mapSample (fun x => sourceEnvironment x 258) (inputAt input k)) t ∧
    readBank c.addLatency s.imagRegs sums.imag =
      delayed (sourceDelay c 255 + sourceDelay c 257)
        (fun k => mapSample (fun x => sourceEnvironment x 257) (inputAt input k)) t := by
  rw [machineAt_eq_stateAt]
  change readBank _ (bankAt c.addLatency (fun k => (sumsAt c input k).real) t)
      (sumsAt c input t).real = _ ∧
    readBank _ (bankAt c.addLatency (fun k => (sumsAt c input k).imag) t)
      (sumsAt c input t).imag = _
  have real (x : Input) := (source_child_values x).2.2.2.2.2
  have imag (x : Input) := (source_child_values x).2.2.2.2.1
  rw [readBank_bankAt, readBank_bankAt]
  simp only [real_sum_trace, imag_sum_trace, delayed_compose, real, imag, multiplySpec, Int.add_comm]
  exact ⟨rfl, rfl⟩

/-- Ordinary complex multiplication of two ordered pairs, as in the corrected
Summary and Description. The second pair represents c + di. -/
def ordinaryProduct (z w : Int × Int) : Output :=
  ⟨z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1⟩

theorem documented_product (x : Input) :
    sourceGraph x = ordinaryProduct (x.a, x.b) (x.c, x.d) ∧
    (sourceGraph x).real = x.a * x.c - x.b * x.d ∧
    (sourceGraph x).imag = x.a * x.d + x.b * x.c := by
  rw [source_graph_correct]
  exact ⟨rfl, rfl, rfl⟩

/-- CASPER-342 for every delay and history, including gaps and warm-up.
The input event and both output components are determined in both directions. -/
theorem documented_event_iff (c : Config) (input : Nat → Option Input) (t k : Nat) (y : Output) :
    execute c input t = some ⟨k, y⟩ ↔
      t = k + (c.multLatency + c.addLatency) ∧ ∃ x, input k = some x ∧
        y = sourceGraph x ∧ y = ordinaryProduct (x.a, x.b) (x.c, x.d) := by
  rw [execute, machineAt_eq_stateAt]
  change run c input t = some ⟨k, y⟩ ↔ _
  rw [run_exact_event]
  simp only [source_graph_correct, multiplySpec, ordinaryProduct, and_self, totalLatency]

def alignedHistory (input : Nat → Option FixedInput) : Nat → Option Input :=
  fun t => (input t).map alignedInput

theorem aligned_output_exact (x : FixedInput) :
    outputValue (commonDenominator x * commonDenominator x)
      (multiplySpec (alignedInput x)) = fixedSpec x := by
  simpa only [fixedExecute, children_correct] using fixed_point_contract x

/-- The same two factors on an arbitrary common grid decode to the ordinary
rational product of the original (possibly heterogeneous) fixed-point inputs. -/
theorem documented_fixed_product (x : FixedInput) :
    outputValue (commonDenominator x * commonDenominator x)
      (sourceGraph (alignedInput x)) =
    ⟨fixedValue x.a * fixedValue x.c - fixedValue x.b * fixedValue x.d,
     fixedValue x.a * fixedValue x.d + fixedValue x.b * fixedValue x.c⟩ := by
  rw [source_graph_correct, aligned_output_exact]
  rfl

/-- Logical type metadata is carried by a finite delay bank; it is not recovered
from retrospective access to the source history and is not a physical sideband. -/
def scaleInput (input : Nat → Option FixedInput) (t : Nat) : Option (Sample Nat) :=
  (input t).map fun x => ⟨t, commonDenominator x * commonDenominator x⟩

def scaleStateAt (c : Config) (input : Nat → Option FixedInput) (t : Nat) :
    RegisterBank (Sample Nat) := bankAt (totalLatency c) (scaleInput input) t

def executeFixed (c : Config) (input : Nat → Option FixedInput) (t : Nat) :
    Option (Sample RationalOutput) :=
  zipSample (fun value scale => outputValue scale value)
    (execute c (alignedHistory input) t)
    (readBank (totalLatency c) (scaleStateAt c input t) (scaleInput input t))

def fixedTraceSpec (c : Config) (input : Nat → Option FixedInput) (t : Nat) :
    Option (Sample RationalOutput) :=
  if totalLatency c ≤ t then
    (input (t - totalLatency c)).map fun x => ⟨t - totalLatency c, fixedSpec x⟩
  else none

theorem scaleStateAt_initial (c : Config) (input : Nat → Option FixedInput) :
    scaleStateAt c input 0 = emptyBank := rfl

theorem scaleStateAt_step (c : Config) (input : Nat → Option FixedInput) (t : Nat) :
    scaleStateAt c input (t + 1) =
      shiftBank (totalLatency c) (scaleStateAt c input t) (scaleInput input t) := rfl

theorem scaleStateAt_contents (c : Config) (input : Nat → Option FixedInput) (t k : Nat) :
    scaleStateAt c input t k =
      if k < totalLatency c ∧ k < t then scaleInput input (t - k - 1) else none := by
  exact register_contents (totalLatency c) (scaleInput input) t k

theorem execute_fixed_contract (c : Config) (input : Nat → Option FixedInput) (t : Nat) :
    executeFixed c input t = fixedTraceSpec c input t := by
  unfold executeFixed scaleStateAt
  rw [execute_contract, readBank_bankAt]
  by_cases ht : totalLatency c ≤ t
  · cases hx : input (t - totalLatency c) with
    | none => simp [traceSpec, fixedTraceSpec, delayed, ht, alignedHistory, scaleInput, hx, zipSample]
    | some x =>
      simp [traceSpec, fixedTraceSpec, delayed, ht, alignedHistory, scaleInput, hx,
        zipSample, aligned_output_exact]
  · simp [traceSpec, fixedTraceSpec, delayed, ht, zipSample]

theorem execute_fixed_trace_delivery (c : Config) (input : Nat → Option FixedInput)
    (k : Nat) (x : FixedInput) (h : input k = some x) :
    executeFixed c input (k + totalLatency c) = some ⟨k, fixedSpec x⟩ := by
  rw [execute_fixed_contract]
  simp [fixedTraceSpec, h]

/-- Numerical interpretation is attached to the contributing event, even when
different input samples use different inherited binary points. The scale is
logical type metadata, not an extra physical output port. -/
theorem execute_fixed_delivery (c : Config) (input : Nat → Option FixedInput)
    (k : Nat) (x : FixedInput) (h : input k = some x) :
    execute c (alignedHistory input) (k + totalLatency c) =
      some ⟨k, multiplySpec (alignedInput x)⟩ ∧
    outputValue (commonDenominator x * commonDenominator x)
      (multiplySpec (alignedInput x)) = fixedSpec x := by
  constructor
  · rw [execute_eq_run]
    apply run_delivery
    simp [alignedHistory, h]
  · exact aligned_output_exact x

theorem execute_fixed_event_iff (c : Config) (input : Nat → Option FixedInput)
    (t k : Nat) (out : Output) :
    execute c (alignedHistory input) t = some ⟨k, out⟩ ↔
      t = k + totalLatency c ∧ ∃ x, input k = some x ∧
        out = multiplySpec (alignedInput x) ∧
        outputValue (commonDenominator x * commonDenominator x) out = fixedSpec x := by
  rw [execute_eq_run, run_exact_event]
  constructor
  · rintro ⟨ht, v, hv, hout⟩
    cases hx : input k with
    | none => simp [alignedHistory, hx] at hv
    | some x =>
      have hvalue : alignedInput x = v := by simpa [alignedHistory, hx] using hv
      subst v
      refine ⟨ht, x, rfl, hout, ?_⟩
      rw [hout]
      exact aligned_output_exact x
  · rintro ⟨ht, x, hx, hout, _⟩
    exact ⟨ht, alignedInput x, by simp [alignedHistory, hx], hout⟩

end Casper.Cmult4bitSl
