import CasperLean.Blocks.SpectPowerMask

/-! Hierarchical xBlock netlists. All pins use one-based port numbers.
Every input binding produces a separate wire, including duplicate operands.
Local names are scoped to each instance. Values not given by the MATLAB
blocks (e.g. DSP register defaults) use the represented primitive profile. -/
namespace Casper.SpectPower

structure Libraries where
  basicDelay : Bool
  memoryDelay : Bool
  mult : Bool
  addSub : Bool

def delaySource (l : Libraries) : String :=
  if l.basicDelay then "xbsBasic_r4/Delay" else
  if l.memoryDelay then "xbsMemory_r4/Delay" else "Delay"

def mathSource (found : Bool) (name : String) : String :=
  if found then "xbsMath_r4/" ++ name else name

theorem library_priority (l : Libraries) :
    delaySource l = (if l.basicDelay then "xbsBasic_r4/Delay" else
      if l.memoryDelay then "xbsMemory_r4/Delay" else "Delay") ∧
    mathSource l.mult "Mult" = (if l.mult then "xbsMath_r4/Mult" else "Mult") ∧
    mathSource l.addSub "AddSub" = (if l.addSub then "xbsMath_r4/AddSub" else "AddSub") :=
  ⟨rfl, rfl, rfl⟩

inductive Operation where
  | input | output
  | delay (source : String) (cycles : Nat)
  | instanceOf (generator dependency : String) (args : List Nat) (child : Child)
  | splitter (source : String) (width point : Nat)
  | slice (upper : Bool) (width : Nat)
  | reinterpret (width point : Nat) (signed : Bool)
  | multiply (source : String) (fullPrecision signed : Bool) (width point latency : Nat)
  | addition (source : String) (signed : Bool) (width point latency : Nat)
  | constant (width value : Nat) (signed : Bool)
  | convert (width point latency : Nat) (signed : Bool)
  | dsp (aBits bBits productBits pBits : Nat) (signed pcIn pcOut : Bool)
      (aDelay bDelay mDelay pDelay : Nat)

abbrev Pin := String × Nat
abbrev Wire := Pin × Pin
abbrev Node := String × Operation
abbrev Circuit := List Node × List Wire

structure Binding where
  name : String
  op : Operation
  inputs : List Pin

def drivers (b : Binding) : List Wire :=
  b.inputs.zipIdx.map fun (src, i) => (src, (b.name, i + 1))

def lower (bs : List Binding) : Circuit :=
  (bs.map (fun b => (b.name, b.op)), bs.flatMap drivers)

def one (name : String) : Pin := (name, 1)

def splitNet (w : Nat) : Circuit := lower [
  ⟨"c", .input, []⟩,
  ⟨"slice_re", .slice true w, [one "c"]⟩,
  ⟨"slice_im", .slice false w, [one "c"]⟩,
  ⟨"force_re", .reinterpret w (w - 1) true, [one "slice_re"]⟩,
  ⟨"force_im", .reinterpret w (w - 1) true, [one "slice_im"]⟩,
  ⟨"re", .output, [one "force_re"]⟩, ⟨"im", .output, [one "force_im"]⟩]

theorem split_complete (w : Nat) :
    splitNet w =
      ([("c", .input), ("slice_re", .slice true w), ("slice_im", .slice false w),
        ("force_re", .reinterpret w (w - 1) true), ("force_im", .reinterpret w (w - 1) true),
        ("re", .output), ("im", .output)],
       [(("c",1),("slice_re",1)), (("c",1),("slice_im",1)),
        (("slice_re",1),("force_re",1)), (("slice_im",1),("force_im",1)),
        (("force_re",1),("re",1)), (("force_im",1),("im",1))]) := rfl

def behavioralNet (l : Libraries) (w a m : Nat) : Circuit :=
  let mult := Operation.multiply (mathSource l.mult "Mult") true true (w * 2) (2 * (w - 1)) m
  let square := fun (name : String) (pin : Nat) =>
    Binding.mk name mult [("c_to_ri", pin), ("c_to_ri", pin)]
  lower [
    ⟨"c", .input, []⟩,
    ⟨"c_to_ri", .splitter "casper_library_misc/c_to_ri" w (w - 1), [one "c"]⟩,
    square "imag_square" 2,
    ⟨"power_adder", .addition (mathSource l.addSub "AddSub") false (w * 2) (2 * (w - 1)) a,
      [one "real_square", one "imag_square"]⟩,
    square "real_square" 1,
    ⟨"power", .output, [one "power_adder"]⟩]

theorem behavioral_net_complete (l : Libraries) (w a m : Nat) :
    behavioralNet l w a m =
      ([("c", .input), ("c_to_ri", .splitter "casper_library_misc/c_to_ri" w (w - 1)),
        ("imag_square", .multiply (mathSource l.mult "Mult") true true (2 * w) (2 * (w - 1)) m),
        ("power_adder", .addition (mathSource l.addSub "AddSub") false (2 * w) (2 * (w - 1)) a),
        ("real_square", .multiply (mathSource l.mult "Mult") true true (2 * w) (2 * (w - 1)) m),
        ("power", .output)],
       [(("c",1),("c_to_ri",1)), (("c_to_ri",2),("imag_square",1)),
        (("c_to_ri",2),("imag_square",2)), (("real_square",1),("power_adder",1)),
        (("imag_square",1),("power_adder",2)), (("c_to_ri",1),("real_square",1)),
        (("c_to_ri",1),("real_square",2)), (("power_adder",1),("power",1))]) := by
  unfold behavioralNet
  rw [Nat.mul_comm w 2]
  rfl

def dspNet (w : Nat) (signedOutput : Bool) : Circuit :=
  let const := fun (i width value : Nat) =>
    Binding.mk ("Constant" ++ toString i) (.constant width value false) []
  let cvt := fun (name : String) (width : Nat) (src : String) =>
    Binding.mk name (.convert width 0 0 true) [one src]
  lower [
    ⟨"c", .input, []⟩,
    const 1 4 0, const 2 4 0, const 3 7 21, const 4 3 0,
    const 5 1 0, const 6 7 5, const 7 3 0, const 8 1 0,
    cvt "Convert" 30 "reinterp_real", cvt "Convert2" 30 "reinterp_imag",
    cvt "Convert3" 18 "reinterp_real", cvt "Convert4" 18 "reinterp_imag",
    ⟨"DSP48E_0", .dsp 25 18 43 48 true false true 1 1 1 1,
      [one "Convert2", one "Convert4", one "Constant6",
       one "Constant1", one "Constant8", one "Constant7"]⟩,
    ⟨"DSP48E_1", .dsp 25 18 43 48 true true false 2 2 1 1,
      [one "Convert", one "Convert3", ("DSP48E_0", 2), one "Constant3",
       one "Constant2", one "Constant5", one "Constant4"]⟩,
    ⟨"reinterp_imag", .reinterpret w 0 true, [one "slice_imag"]⟩,
    ⟨"reinterp_power", .reinterpret (2 * w) (2 * (w - 1)) signedOutput, [one "slice_power"]⟩,
    ⟨"reinterp_real", .reinterpret w 0 true, [one "slice_real"]⟩,
    ⟨"slice_imag", .slice false w, [one "c"]⟩,
    ⟨"slice_power", .slice false (2 * w), [one "DSP48E_1"]⟩,
    ⟨"slice_real", .slice true w, [one "c"]⟩,
    ⟨"p", .output, [one "reinterp_power"]⟩]

set_option maxRecDepth 4096 in
theorem dsp_net_complete (w : Nat) (s : Bool) :
    dspNet w s =
      ([("c", .input), ("Constant1", .constant 4 0 false), ("Constant2", .constant 4 0 false),
        ("Constant3", .constant 7 21 false), ("Constant4", .constant 3 0 false),
        ("Constant5", .constant 1 0 false), ("Constant6", .constant 7 5 false),
        ("Constant7", .constant 3 0 false), ("Constant8", .constant 1 0 false),
        ("Convert", .convert 30 0 0 true), ("Convert2", .convert 30 0 0 true),
        ("Convert3", .convert 18 0 0 true), ("Convert4", .convert 18 0 0 true),
        ("DSP48E_0", .dsp 25 18 43 48 true false true 1 1 1 1),
        ("DSP48E_1", .dsp 25 18 43 48 true true false 2 2 1 1),
        ("reinterp_imag", .reinterpret w 0 true),
        ("reinterp_power", .reinterpret (2 * w) (2 * (w - 1)) s),
        ("reinterp_real", .reinterpret w 0 true), ("slice_imag", .slice false w),
        ("slice_power", .slice false (2 * w)), ("slice_real", .slice true w), ("p", .output)],
       [(("reinterp_real",1),("Convert",1)), (("reinterp_imag",1),("Convert2",1)),
        (("reinterp_real",1),("Convert3",1)), (("reinterp_imag",1),("Convert4",1)),
        (("Convert2",1),("DSP48E_0",1)), (("Convert4",1),("DSP48E_0",2)),
        (("Constant6",1),("DSP48E_0",3)), (("Constant1",1),("DSP48E_0",4)),
        (("Constant8",1),("DSP48E_0",5)), (("Constant7",1),("DSP48E_0",6)),
        (("Convert",1),("DSP48E_1",1)), (("Convert3",1),("DSP48E_1",2)),
        (("DSP48E_0",2),("DSP48E_1",3)), (("Constant3",1),("DSP48E_1",4)),
        (("Constant2",1),("DSP48E_1",5)), (("Constant5",1),("DSP48E_1",6)),
        (("Constant4",1),("DSP48E_1",7)), (("slice_imag",1),("reinterp_imag",1)),
        (("slice_power",1),("reinterp_power",1)), (("slice_real",1),("reinterp_real",1)),
        (("c",1),("slice_imag",1)), (("DSP48E_1",1),("slice_power",1)),
        (("c",1),("slice_real",1)), (("reinterp_power",1),("p",1))]) := rfl

def childOp (c : Child) : Operation :=
  match c.kind with
  | .behavioral => .instanceOf "power_behav" "power_behav.m" [c.width, c.addDelay, c.multDelay] c
  | .dsp48e => .instanceOf "power_dsp48e" "power_dsp48e.m" [c.width] c

def childBody (l : Libraries) (s : Bool) (c : Child) : List Circuit :=
  match c.kind with
  | .behavioral => [behavioralNet l c.width c.addDelay c.multDelay, splitNet c.width]
  | .dsp48e => [dspNet c.width s]

def generatedNodes (l : Libraries) (c : Config) : List Node :=
  (inputPorts c).map (fun name => (name, .input)) ++
  (outputPorts c).map (fun name => (name, .output)) ++
  [("sync_delay", .delay (delaySource l) c.syncLatency)] ++
  match laneChild c with
  | none => []
  | some child => (childNames c).map (fun name => (name, childOp child))

def generatedWires (c : Config) : List Wire :=
  [(one "sync_in", one "sync_delay"), (one "sync_delay", one "sync_out")] ++
  (childNames c).zipIdx.flatMap fun (name, i) =>
    [(one ("din_" ++ toString i), one name), (one name, one ("dout_" ++ toString i))]

def generatedBodies (l : Libraries) (s : Bool) (c : Config) : List (String × List Circuit) :=
  match laneChild c with
  | none => []
  | some child => (childNames c).map fun name => (name, childBody l s child)

def expectedChild (c : Config) : Option Operation :=
  match c.mode with
  | .behavioral => some (.instanceOf "power_behav" "power_behav.m"
      [c.width, c.addLatency, c.multLatency] ⟨.behavioral, c.width, c.multLatency, c.addLatency⟩)
  | .dsp48e => some (.instanceOf "power_dsp48e" "power_dsp48e.m" [c.width] ⟨.dsp48e, c.width, 3, 1⟩)
  | .undriven => none

theorem parent_nodes_complete (l : Libraries) (c : Config) :
    generatedNodes l c =
      ([("sync_in", .input)] ++ (List.range c.lanes).map (fun i => ("din_" ++ toString i, .input)) ++
       [("sync_out", .output)] ++ (List.range c.lanes).map (fun i => ("dout_" ++ toString i, .output)) ++
       [("sync_delay", .delay (delaySource l) c.syncLatency)] ++
       match expectedChild c with
       | none => []
       | some op => (List.range c.lanes).map (fun i => ("power" ++ toString (i + 1), op))) := by
  cases h : c.mode <;>
    simp [generatedNodes, childNames, laneChild, expectedChild, childOp, inputPorts, outputPorts,
      h, Function.comp_def, List.append_assoc]

theorem parent_bodies_complete (l : Libraries) (s : Bool) (c : Config) :
    generatedBodies l s c =
      match c.mode with
      | .behavioral => (List.range c.lanes).map fun i => ("power" ++ toString (i + 1),
          [behavioralNet l c.width c.addLatency c.multLatency, splitNet c.width])
      | .dsp48e => (List.range c.lanes).map fun i => ("power" ++ toString (i + 1), [dspNet c.width s])
      | .undriven => [] := by
  cases h : c.mode <;> simp [generatedBodies, laneChild, childBody, childNames, h, Function.comp_def]

theorem parent_wires_complete (c : Config) :
    generatedWires c =
      [(("sync_in",1),("sync_delay",1)), (("sync_delay",1),("sync_out",1))] ++
      if c.mode = .undriven then [] else
        (List.range c.lanes).flatMap (fun i =>
          [(("din_" ++ toString i,1), ("power" ++ toString (i + 1),1)),
           (("power" ++ toString (i + 1),1), ("dout_" ++ toString i,1))]) := by
  have he (n : Nat) :
      ((List.range n).map (fun i => "power" ++ toString (i + 1))).zipIdx =
        (List.range n).map (fun i => ("power" ++ toString (i + 1), i)) := by
    apply List.ext_getElem <;> simp
  cases h : c.mode <;>
    simp only [generatedWires, childNames, h, he, one, List.flatMap_map] <;> simp

/-- Parent interface for the raw unsigned-zero corner case. MATLAB creates
one port pair but never enters the child loop. The sync mode is unchanged. -/
def countedGraph (l : Libraries) (c : Config) (count : LaneCount) : Circuit :=
  let ports := { c with lanes := portCount count }
  let body := { c with lanes := childIterations count }
  ((inputPorts ports).map (fun name => (name, .input)) ++
   (outputPorts ports).map (fun name => (name, .output)) ++
   [("sync_delay", .delay (delaySource l) c.syncLatency)] ++
   (match laneChild body with
    | none => []
    | some child => (childNames body).map (fun name => (name, childOp child))),
   generatedWires body)

theorem counted_graph_regular (l : Libraries) (c : Config) (n : LaneCount)
    (h : n ≠ .unsigned 0) (hc : c.lanes = childIterations n) :
    countedGraph l c n = (generatedNodes l c, generatedWires c) := by
  have hp := (count_partition n).resolve_right (fun h0 => h h0.1)
  unfold countedGraph
  rw [hp.1, ← hc]
  rfl

theorem unsigned_zero_ports (l : Libraries) (c : Config) :
    countedGraph l c (.unsigned 0) =
      ([("sync_in", .input), ("din_0", .input), ("sync_out", .output), ("dout_0", .output),
        ("sync_delay", .delay (delaySource l) c.syncLatency)],
       [(("sync_in",1),("sync_delay",1)), (("sync_delay",1),("sync_out",1))]) := by
  cases h : c.mode <;>
    simp [countedGraph, portCount, childIterations, generatedWires, inputPorts, outputPorts,
      laneChild, childNames, h] <;> decide

end Casper.SpectPower
