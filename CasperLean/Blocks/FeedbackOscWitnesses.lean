import CasperLean.Blocks.FeedbackOscFamily

namespace Casper.FeedbackOsc

/-- Small but nondegenerate source-admitted geometry, with all latency stages
and an eight-address working RAM. The resolved code table distinguishes lanes. -/
def witnessParameters : Parameters :=
  { nBits := 4, rotationBits := 4, phaseStepsBits := 5,
    bramLatency := 0, multLatency := 0, addLatency := 0, convLatency := 0 }

def witnessReferences (a : Nat) : ComplexCode := ⟨7 - (a % 8 : Nat), 0⟩

def witnessClock : ClockConfig :=
  toClockConfig (effective witnessParameters (fullTiming witnessParameters))
    ⟨0, -8⟩ witnessReferences

def enabledInput (t : Nat) : ClockInput := { enable := true, misc := (t : Int) }

def resetInput (t : Nat) : ClockInput :=
  { sync := t == 3, enable := true, misc := (t : Int) }

def repeatedResetInput (_ : Nat) : ClockInput := { sync := true, enable := true }

def stalledInput (t : Nat) : ClockInput :=
  { enable := !(t == 1 || t == 2), misc := (t : Int) }

theorem witness_is_source_admitted :
    resolveConfig witnessParameters = .ready (effective witnessParameters (fullTiming witnessParameters)) := by decide

theorem witness_geometry :
    witnessClock.loopLatency = 6 ∧ witnessClock.outputLatency = 7 ∧ witnessClock.depth = 8 := by decide

theorem witness_reference_words (a : Nat) : CodeFits 4 (witnessReferences a) := by
  have h : a % 8 < 8 := Nat.mod_lt _ (by decide)
  simp only [witnessReferences, CodeFits, SignedFits, pow2]
  omega

theorem reference_and_feedback_witness :
    (clockTrace witnessClock enabledInput 7).coeff = ⟨7, 0⟩ ∧
    (clockTrace witnessClock enabledInput 15).coeff = ⟨0, -7⟩ := by decide

/-- The same delayed sync pulse accompanies the PRE-reset input-cycle count. -/
theorem reset_alignment_witness :
    (clockTrace witnessClock resetInput 10).syncOut = true ∧
    (clockTrace witnessClock resetInput 10).coeff = ⟨4, 0⟩ ∧
    (clockTrace witnessClock resetInput 11).coeff = ⟨7, 0⟩ := by decide

/-- A same-clock write does not forward to the distributed RAM's read port. -/
theorem ram_collision_reads_old_witness :
    (clockTrace witnessClock repeatedResetInput 6).readAddress = 0 ∧
    (clockTrace witnessClock repeatedResetInput 6).writeAddress = 0 ∧
    (clockTrace witnessClock repeatedResetInput 6).writeEnable = true ∧
    (clockTrace witnessClock repeatedResetInput 6).rawRead = zeroCode ∧
    (clockTrace witnessClock repeatedResetInput 6).busOut = ⟨7, 0⟩ ∧
    (clockTrace witnessClock repeatedResetInput 7).rawRead = ⟨7, 0⟩ := by decide

theorem stall_clock_alignment_witness :
    (clockTrace witnessClock stalledInput 7).valid = true ∧
    (clockTrace witnessClock stalledInput 8).valid = false ∧
    (clockTrace witnessClock stalledInput 9).valid = false ∧
    (clockTrace witnessClock stalledInput 10).valid = true ∧
    (clockTrace witnessClock stalledInput 9).miscOut = 2 ∧
    (clockTrace witnessClock stalledInput 10).coeff = ⟨6, 0⟩ := by decide

theorem disabled_reset_witness :
    counterSpec 5 (fun t => if t = 1 then {sync := true, enable := false}
      else {enable := true}) 1 = 1 ∧
    counterSpec 5 (fun t => if t = 1 then {sync := true, enable := false}
      else {enable := true}) 2 = 0 := by decide

end Casper.FeedbackOsc

/-! Ordered instance inventories. Parameters use evaluated mask values. Physical
initializers expose a row function, so the ROM payload is part of the drawing. -/
namespace Casper.FeedbackOsc

structure Instance where
  desc : NodeDescriptor
  params : Arguments
  initVector : Option (Nat → Int) := none

abbrev Nets := List (String × String)

inductive Drawing where
  | system (nodes : List Instance) (wires : Nets) (children : List (String × Drawing))

def block (name kind : String) (params : Arguments) : Instance :=
  ⟨⟨name,kind⟩,params,none⟩

def port (name kind : String) (index : Nat) : Instance :=
  block name kind [("Port",number index)]

def delayNode (name : String) (latency : Int) (retiming : String) : Instance :=
  block name "xbsIndex_r4/Delay" [("reg_retiming",textValue retiming), ("latency",number latency)]

def reinterpretNode (name arith : String) (bp : Int) : Instance :=
  block name "xbsIndex_r4/Reinterpret" [("force_arith_type",textValue "on"), ("arith_type",textValue arith),
    ("force_bin_pt",textValue "on"), ("bin_pt",number bp)]

def riDrawing : Drawing :=
  .system [port "re" "built-in/Inport" 1, port "im" "built-in/Inport" 2,
    block "concat" "xbsIndex_r4/Concat" [("num_inputs",number 2)],
    reinterpretNode "force_im" "Unsigned" 0, reinterpretNode "force_re" "Unsigned" 0,
    port "c" "built-in/Outport" 1]
    [("re/1","force_re/1"), ("im/1","force_im/1"), ("force_re/1","concat/1"),
     ("force_im/1","concat/2"), ("concat/1","c/1")] []

def splitNode (name mode : String) (n : Int) : Instance :=
  block name "xbsIndex_r4/Slice" [("nbits",number n), ("boolean_output",textValue "off"),
    ("mode",textValue mode), ("bit1",number 0), ("base1",textValue "MSB of Input"),
    ("bit0",number 0), ("base0",textValue "LSB of Input")]

def crDrawing (n : Int) : Drawing :=
  .system [port "c" "built-in/Inport" 1, reinterpretNode "force_im" "Signed  (2's comp)" (n-1),
    reinterpretNode "force_re" "Signed  (2's comp)" (n-1),
    splitNode "slice_im" "Lower Bit Location + Width" n,
    splitNode "slice_re" "Upper Bit Location + Width" n,
    port "re" "built-in/Outport" 1, port "im" "built-in/Outport" 2]
    [("c/1","slice_im/1"), ("c/1","slice_re/1"), ("slice_im/1","force_im/1"),
     ("slice_re/1","force_re/1"), ("force_re/1","re/1"), ("force_im/1","im/1")] []

def createDrawing : Drawing :=
  .system [port "bus_out" "built-in/outport" 1,
    block "concatenate" "xbsIndex_r4/Concat" [("num_inputs",number 2)],
    port "in1" "built-in/inport" 1, reinterpretNode "reinterpret1" "Unsigned" 0,
    port "in2" "built-in/inport" 2, reinterpretNode "reinterpret2" "Unsigned" 0]
    [("concatenate/1","bus_out/1"), ("in1/1","reinterpret1/1"), ("reinterpret1/1","concatenate/1"),
     ("in2/1","reinterpret2/1"), ("reinterpret2/1","concatenate/2")] []

def createNode (name : String) : Instance :=
  block name "casper_library_flow_control/bus_create" [("inputNum",number 2)]

def replicateDrawing : Drawing :=
  .system [port "in" "built-in/inport" 1, delayNode "din0_0" 1 "off", delayNode "din0_1" 1 "off",
    createNode "bussify", port "out" "built-in/outport" 1]
    [("in/1","din0_0/1"), ("in/1","din0_1/1"), ("din0_0/1","bussify/1"),
     ("din0_1/1","bussify/2"), ("bussify/1","out/1")] [("bussify",createDrawing)]

def replicateNode (name : String) : Instance :=
  block name "casper_library_bus/bus_replicate" [("replication",number 2), ("csp_latency",number 1),
    ("implementation",textValue "core"), ("misc",textValue "off")]

def expansionLane (count index : Nat) (w bp : Int) (signed : Bool) : List Instance × Nets :=
  let suffix := toString (count-index)
  let slice := "slice" ++ suffix
  let cast := "reinterpret" ++ suffix
  let output := (if index == 0 then "msb_" else if index+1 == count then "lsb_" else "") ++ "out" ++ suffix
  ([block slice "xbsIndex_r4/Slice" [("boolean_output",textValue "off"), ("nbits",number w),
      ("bit1",number (-(index : Int) * w))],
    reinterpretNode cast (if signed then "Signed  (2's comp)" else "Unsigned") bp,
    port output "built-in/outport" (index+1)],
   [("bus_in/1",slice++"/1"), (slice++"/1",cast++"/1"), (cast++"/1",output++"/1")])

def expandDrawing (count : Nat) (w bp : Int) (signed : Bool) : Drawing :=
  let lanes := (List.range count).map fun i => expansionLane count i w bp signed
  .system (port "bus_in" "built-in/inport" 1 :: lanes.flatMap Prod.fst) (lanes.flatMap Prod.snd) []

def expandNode (name : String) (w : Int) (signed selector : Bool) : Instance :=
  let count := if signed then 4 else 2
  let vector := fun (x : Int) => if selector then number x else vectorValue (List.replicate count x)
  block name "casper_library_flow_control/bus_expand"
    [("mode",textValue (if signed || selector then "divisions of equal size" else "divisions of arbitrary size")),
     ("outputNum",number count), ("outputWidth",vector w), ("outputBinaryPt",vector (if signed then w-1 else 0)),
     ("outputArithmeticType",vector (if signed then 1 else 0)),
     ("show_format",textValue (if signed then "off" else "on")), ("outputToWorkspace",textValue "off"),
     ("variablePrefix",textValue (if signed then "out" else "")), ("outputToModelAsWell",textValue "on")]

def muxDrawing (n : Int) (u : Nat) : Drawing :=
  let mux := fun name => block name "xbsIndex_r4/Mux" [("inputs",number 2), ("latency",number u)]
  .system [port "sel" "built-in/inport" 1, port "d0" "built-in/inport" 2, port "d1" "built-in/inport" 3,
    expandNode "sel_expand" 1 false true, expandNode "expand0" n false false, expandNode "expand1" n false false,
    mux "mux0", mux "mux1", createNode "d_bussify", port "out" "built-in/outport" 1]
    [("sel/1","sel_expand/1"), ("d0/1","expand0/1"), ("d1/1","expand1/1"),
     ("sel_expand/1","mux0/1"), ("expand0/1","mux0/2"), ("expand1/1","mux0/3"),
     ("sel_expand/2","mux1/1"), ("expand0/2","mux1/2"), ("expand1/2","mux1/3"),
     ("mux0/1","d_bussify/1"), ("mux1/1","d_bussify/2"), ("d_bussify/1","out/1")]
    [("sel_expand",expandDrawing 2 1 0 false), ("expand0",expandDrawing 2 n 0 false),
     ("expand1",expandDrawing 2 n 0 false), ("d_bussify",createDrawing)]

def multiplierNode (e : Effective) : Instance :=
  let p := e.parameters
  block "cmult" "casper_library_multipliers/cmult"
    [("n_bits_a",number p.nBits), ("bin_pt_a",number (p.nBits-1)),
     ("n_bits_b",number p.rotationBits), ("bin_pt_b",number (p.rotationBits-1)),
     ("n_bits_ab",number p.nBits), ("bin_pt_ab",number (p.nBits-1)),
     ("quantization",textValue (roundingLabel p.quantization)), ("floating_point",number 0),
     ("float_type",number 1), ("exp_width",number 8), ("frac_width",number 24),
     ("overflow",textValue "Saturate"), ("in_latency",number 1), ("mult_latency",number p.multLatency),
     ("add_latency",number e.timing.addLatency), ("conv_latency",number p.convLatency),
     ("conjugated",textValue "off"), ("pipeline_cmult_en",number 0), ("pipeline_latency",number 0),
     ("multiplier_implementation",textValue "behavioral HDL"), ("async",textValue "off"),
     ("pipelined_enable",textValue "off")]

def productNode (name : String) (latency : Int) : Instance :=
  block name "xbsIndex_r4/Mult" [("use_behavioral_HDL",textValue "on"), ("use_embedded",textValue "off"),
    ("en",textValue "off"), ("latency",number latency), ("precision",textValue "Full")]

def sumNode (name mode : String) (latency : Int) : Instance :=
  block name "xbsIndex_r4/AddSub" [("en",textValue "off"), ("use_behavioral_HDL",textValue "on"),
    ("pipelined",textValue "on"), ("latency",number latency), ("use_rpm",textValue "on"),
    ("precision",textValue "Full"), ("mode",textValue mode)]

def convertNode (name : String) (p : Parameters) : Instance :=
  block name "xbsIndex_r4/Convert" [("en",textValue "off"), ("n_bits",number p.nBits),
    ("bin_pt",number (p.nBits-1)), ("quantization",textValue (roundingLabel p.quantization)),
    ("overflow",textValue "Saturate"), ("pipeline",textValue "on"), ("latency",number p.convLatency)]

def multiplierDrawing (e : Effective) : Drawing :=
  let p := e.parameters
  .system [port "a" "built-in/Inport" 1, port "b" "built-in/Inport" 2,
    replicateNode "a_replicate", replicateNode "b_replicate",
    expandNode "a_expand" p.nBits true false, expandNode "b_expand" p.rotationBits true false,
    productNode "rere" p.multLatency, productNode "imim" p.multLatency,
    productNode "imre" p.multLatency, productNode "reim" p.multLatency,
    sumNode "addsub_re" "Subtraction" e.timing.addLatency, sumNode "addsub_im" "Addition" e.timing.addLatency,
    convertNode "convert_re" p, convertNode "convert_im" p,
    block "ri_to_c" "casper_library_misc/ri_to_c" [("LinkStatus",textValue "inactive")],
    port "ab" "built-in/Outport" 1]
    [("a/1","a_replicate/1"), ("b/1","b_replicate/1"), ("a_replicate/1","a_expand/1"),
     ("b_replicate/1","b_expand/1"), ("a_expand/1","rere/1"), ("b_expand/1","rere/2"),
     ("a_expand/2","imim/1"), ("b_expand/2","imim/2"), ("a_expand/4","imre/1"), ("b_expand/3","imre/2"),
     ("a_expand/3","reim/1"), ("b_expand/4","reim/2"), ("rere/1","addsub_re/1"), ("imim/1","addsub_re/2"),
     ("imre/1","addsub_im/1"), ("reim/1","addsub_im/2"), ("addsub_re/1","convert_re/1"),
     ("addsub_im/1","convert_im/1"), ("convert_re/1","ri_to_c/1"), ("convert_im/1","ri_to_c/2"),
     ("ri_to_c/1","ab/1")]
    [("a_replicate",replicateDrawing), ("b_replicate",replicateDrawing),
     ("a_expand",expandDrawing 4 p.nBits (p.nBits-1) true),
     ("b_expand",expandDrawing 4 p.rotationBits (p.rotationBits-1) true), ("ri_to_c",riDrawing)]

def romNode (name : String) (e : Effective) (width : Int) (words : Nat → Int) : Instance :=
  ⟨⟨name,"xbsIndex_r4/ROM"⟩,
   [("depth",number ((2 : Int) ^ (e.refBits + e.timing.wclBits))), ("latency",number e.parameters.bramLatency),
    ("arith_type",textValue "Unsigned"), ("n_bits",number width), ("bin_pt",number 0),
    ("optimize",textValue "Speed"), ("distributed_mem",textValue (memoryLabel e.parameters.memory))], some words⟩

def romNodes (e : Effective) (samples : Nat → Sample) : List Instance :=
  let width := 2 * e.parameters.nBits
  let words := referenceWord e samples
  if width ≤ 53 then [romNode "reference_values" e width words] else
    [romNode "reference_values_low" e 32 (fun a => words a % 4294967296),
     romNode "reference_values_high" e (width-32) (fun a => words a / 4294967296),
     block "reference_values" "xbsIndex_r4/Concat" [("num_inputs",number 2)]]

def rotationNode (name func : String) (e : Effective) : Instance :=
  let p := e.parameters
  let expr := func ++ "(" ++ toString (2 ^ e.timing.wclBits) ++ "*(pi*(2/(2^" ++
    toString (p.phaseStepBits-p.phaseStepsBits) ++ "))/2^" ++ toString p.phaseStepsBits ++ "))"
  block name "xbsIndex_r4/Constant" [("const",textValue expr), ("n_bits",number p.rotationBits),
    ("bin_pt",number (p.rotationBits-1)), ("explicit_period",textValue "on"), ("period",number 1)]

def generatedNodes (e : Effective) (samples : Nat → Sample) : List Instance :=
  let p := e.parameters
  let k := e.timing.wclBits
  let middle := p.phaseStepsBits - (k + e.refBits : Nat)
  let d := (e.timing.wcl : Int)
  [port "sync" "built-in/Inport" 1, port "en" "built-in/Inport" 2, port "misci" "built-in/Inport" 3,
   block "count" "xbsIndex_r4/Counter" [("n_bits",number p.phaseStepsBits), ("rst",textValue "on"),
     ("en",textValue "on"), ("use_behavioral_HDL",textValue "on"), ("implementation",textValue "Fabric")],
   block "choice" "xbsIndex_r4/Slice" [("nbits",number middle), ("mode",textValue "Upper Bit Location + Width"),
     ("bit1",number (-(e.refBits : Int)))],
   block "segment" "xbsIndex_r4/Slice" [("mode",textValue "Upper Bit Location + Width"), ("nbits",number e.refBits)],
   block "offset" "xbsIndex_r4/Slice" [("nbits",number k), ("mode",textValue "Lower Bit Location + Width"),
     ("bit0",number 0)],
   block "concat" "xbsIndex_r4/Concat" [("num_inputs",number 2)],
   delayNode "dconcat" (addressDelay e) "on",
   block "constant" "xbsIndex_r4/Constant" [("const",number 0), ("arith_type",textValue "Unsigned"),
     ("n_bits",number middle), ("bin_pt",number 0), ("explicit_period",textValue "on")],
   block "select" "xbsIndex_r4/Relational" [("mode",textValue "a!=b"), ("latency",number 1)],
   delayNode "dselect" (selectionDelay e) "on", replicateNode "sel_replicate"] ++ romNodes e samples ++
  [delayNode "doffset0" 1 "on", delayNode "doffset1" d "on",
   ⟨⟨"working_values","xbsIndex_r4/Dual Port RAM"⟩, [("depth",number ((2 : Int)^k)),
     ("distributed_mem",textValue "Distributed memory"), ("latency",number e.timing.workingLatency)],some (fun _ => 0)⟩,
   block "arnold" "built-in/Terminator" [], rotationNode "rotation_real" "cos" e, rotationNode "rotation_imag" "-sin" e,
   block "ri_to_c" "casper_library_misc/ri_to_c" [], multiplierNode e,
   block "outmux" "casper_library_bus/bus_mux" [("n_inputs",number 2), ("n_bits",vectorValue [p.nBits,p.nBits]),
     ("cmplx",textValue "off"), ("misc",textValue "off"), ("mux_latency",number e.timing.muxLatency)],
   delayNode "dcoeffs" 1 "on", block "c_to_ri" "casper_library_misc/c_to_ri"
     [("n_bits",number p.nBits), ("bin_pt",number (p.nBits-1))],
   port "cos" "built-in/Outport" 2, port "-sin" "built-in/Outport" 3, delayNode "den0" d "on",
   delayNode "den1" (d+1) "on", port "dvalid" "built-in/Outport" 4, delayNode "dsync" (d+1) "on",
   port "sync_out" "built-in/Outport" 1, delayNode "dmisc" (d+1) "on", port "misco" "built-in/Outport" 5]

def generatedWires (e : Effective) : Nets :=
  if 2 * e.parameters.nBits ≤ 53 then sourceEdges else
    sourceEdges.take 12 ++ [("dconcat/1","reference_values_low/1"), ("dconcat/1","reference_values_high/1"),
      ("reference_values_high/1","reference_values/1"), ("reference_values_low/1","reference_values/2")] ++
    sourceEdges.drop 13

def generatedChildren (e : Effective) : List (String × Drawing) :=
  [("sel_replicate",replicateDrawing), ("ri_to_c",riDrawing), ("cmult",multiplierDrawing e),
   ("outmux",muxDrawing e.parameters.nBits e.timing.muxLatency), ("c_to_ri",crDrawing e.parameters.nBits)]

def generatedDrawing (e : Effective) (samples : Nat → Sample) : Drawing :=
  .system (generatedNodes e samples) (generatedWires e) (generatedChildren e)

def familyDrawing (p : Parameters) (samples : Nat → Sample) : Option Drawing :=
  match resolveConfig p with
  | .ready e => some (generatedDrawing e samples)
  | .empty => some (.system [] [] [])
  | _ => none

def contents : Drawing → List Instance × Nets × List (String × Drawing)
  | .system ns ws cs => (ns,ws,cs)

abbrev Row := List String × List Instance × Nets

def inventory (path : List String) : Drawing → List Row
  | .system ns ws cs => (path,ns,ws) :: (cs.attach.map (fun child =>
      inventory (path ++ [child.val.1]) child.val.2)).flatten
termination_by d => sizeOf d
decreasing_by
  have h := List.sizeOf_lt_of_mem child.property
  cases child with
  | mk x _ => cases x; simp_all; omega

theorem inventory_unfold (path : List String) (ns : List Instance) (ws : Nets) (cs : List (String × Drawing)) :
    inventory path (.system ns ws cs) = (path,ns,ws) :: (cs.map (fun child =>
      inventory (path ++ [child.1]) child.2)).flatten := by
  rw [inventory]
  apply congrArg (List.cons (path,ns,ws))
  symm
  rw [← List.attach_map_val]

def generatorFor : String → Option Generator
  | "casper_library_flow_control/bus_create" => some .create
  | "casper_library_flow_control/bus_expand" => some .expand
  | "casper_library_bus/bus_mux" => some .mux
  | "casper_library_bus/bus_replicate" => some .replicate
  | "casper_library_multipliers/cmult" => some .cmult
  | _ => none

structure Site where
  saved : Saved
  edits : Reevaluate
  library : Bool

structure Visit where
  path : List String
  decision : Decision
  onSuccess : Saved
  onFailure : Saved

def visitChild (hash : HashCell) (site : Site) (path : List String) (g : Generator) (args : Arguments) : Visit :=
  let decision := childDecision g args site.edits hash site.saved
  let success := if decision == .rebuild then saveState hash site.library (stateArgs (generatorDefaults g) args)
    else site.saved
  let failure := if decision == .rebuild && g == .cmult then { site.saved with state := none } else site.saved
  ⟨path, decision, success, failure⟩

def planVisits (hash : HashCell) (sites : List String → Site) (ancestors : List String) :
    Drawing → List Visit
  | .system ns _ cs => (cs.attach.map fun child =>
      let path := ancestors ++ [child.val.1]
      match ns.find? (fun node => node.desc.name == child.val.1) with
      | none => []
      | some node =>
        match generatorFor node.desc.blockType with
        | none => []
        | some g =>
          let v := visitChild hash (sites path) path g node.params
          v :: if v.decision == .rebuild then planVisits hash sites path child.val.2 else []).flatten
termination_by d => sizeOf d
decreasing_by
  have h := List.sizeOf_lt_of_mem child.property
  cases child with
  | mk x _ => cases x; simp_all; omega

theorem planVisits_unfold (hash : HashCell) (sites : List String → Site) (ancestors : List String)
    (ns : List Instance) (ws : Nets) (cs : List (String × Drawing)) :
    planVisits hash sites ancestors (.system ns ws cs) = (cs.map fun child =>
      let path := ancestors ++ [child.1]
      match ns.find? (fun node => node.desc.name == child.1) with
      | none => []
      | some node =>
        match generatorFor node.desc.blockType with
        | none => []
        | some g =>
          let v := visitChild hash (sites path) path g node.params
          v :: if v.decision == .rebuild then planVisits hash sites path child.2 else []).flatten := by
  rw [planVisits]
  symm
  rw [← List.attach_map_val]

def redraw (result : Update) (samples : Nat → Sample) (hash : HashCell)
    (sites : List String → Site) : Option Drawing × List Visit :=
  match result.action with
  | .placeholder => (some (.system [] [] []), [])
  | .draw e =>
    let drawing := generatedDrawing e samples
    (some drawing, planVisits hash sites [] drawing)
  | _ => (none, [])

theorem parent_inventory (e : Effective) (samples : Nat → Sample) :
    (generatedNodes e samples).map Instance.desc =
      (if 2 * e.parameters.nBits ≤ 53 then sourceNodes else
        sourceNodes.take 13 ++ [⟨"reference_values_low","xbsIndex_r4/ROM"⟩,
          ⟨"reference_values_high","xbsIndex_r4/ROM"⟩, ⟨"reference_values","xbsIndex_r4/Concat"⟩] ++
        sourceNodes.drop 14) ∧
    ((generatedNodes e samples).length, (generatedWires e).length) =
      (if 2 * e.parameters.nBits ≤ 53 then (34,38) else (36,41)) := by
  unfold generatedNodes romNodes generatedWires
  dsimp only
  split <;> exact ⟨rfl,rfl⟩

theorem graph_for_ready (p : Parameters) (e : Effective) (h : resolveConfig p = .ready e)
    (samples : Nat → Sample) :
    familyDrawing p samples = some (.system (generatedNodes e samples) (generatedWires e)
      (generatedChildren e)) ∧ 0 ≤ addressDelay e ∧
    (generatedNodes e samples)[8]? = some (delayNode "dconcat" (addressDelay e) "on") := by
  refine ⟨by simp [familyDrawing, h, generatedDrawing], (ready_address_delay p e h).2.2.1, ?_⟩
  rfl

end Casper.FeedbackOsc

namespace Casper.FeedbackOsc

theorem block_eq : block = (
  fun (name kind : String) (params : Arguments) =>
    ⟨⟨name,kind⟩,params,none⟩) := rfl

theorem port_eq : port = (
  fun (name kind : String) (index : Nat) =>
    block name kind [("Port",number index)]) := rfl

theorem delayNode_eq : delayNode = (
  fun (name : String) (latency : Int) (retiming : String) =>
    block name "xbsIndex_r4/Delay" [("reg_retiming",textValue retiming), ("latency",number latency)]) := rfl

theorem reinterpretNode_eq : reinterpretNode = (
  fun (name arith : String) (bp : Int) =>
    block name "xbsIndex_r4/Reinterpret" [("force_arith_type",textValue "on"), ("arith_type",textValue arith),
      ("force_bin_pt",textValue "on"), ("bin_pt",number bp)]) := rfl

theorem riDrawing_eq : riDrawing = (
  .system [port "re" "built-in/Inport" 1, port "im" "built-in/Inport" 2,
      block "concat" "xbsIndex_r4/Concat" [("num_inputs",number 2)],
      reinterpretNode "force_im" "Unsigned" 0, reinterpretNode "force_re" "Unsigned" 0,
      port "c" "built-in/Outport" 1]
      [("re/1","force_re/1"), ("im/1","force_im/1"), ("force_re/1","concat/1"),
       ("force_im/1","concat/2"), ("concat/1","c/1")] []) := rfl

theorem splitNode_eq : splitNode = (
  fun (name mode : String) (n : Int) =>
    block name "xbsIndex_r4/Slice" [("nbits",number n), ("boolean_output",textValue "off"),
      ("mode",textValue mode), ("bit1",number 0), ("base1",textValue "MSB of Input"),
      ("bit0",number 0), ("base0",textValue "LSB of Input")]) := rfl

theorem crDrawing_eq : crDrawing = (
  fun (n : Int) =>
    .system [port "c" "built-in/Inport" 1, reinterpretNode "force_im" "Signed  (2's comp)" (n-1),
      reinterpretNode "force_re" "Signed  (2's comp)" (n-1),
      splitNode "slice_im" "Lower Bit Location + Width" n,
      splitNode "slice_re" "Upper Bit Location + Width" n,
      port "re" "built-in/Outport" 1, port "im" "built-in/Outport" 2]
      [("c/1","slice_im/1"), ("c/1","slice_re/1"), ("slice_im/1","force_im/1"),
       ("slice_re/1","force_re/1"), ("force_re/1","re/1"), ("force_im/1","im/1")] []) := rfl

theorem createDrawing_eq : createDrawing = (
  .system [port "bus_out" "built-in/outport" 1,
      block "concatenate" "xbsIndex_r4/Concat" [("num_inputs",number 2)],
      port "in1" "built-in/inport" 1, reinterpretNode "reinterpret1" "Unsigned" 0,
      port "in2" "built-in/inport" 2, reinterpretNode "reinterpret2" "Unsigned" 0]
      [("concatenate/1","bus_out/1"), ("in1/1","reinterpret1/1"), ("reinterpret1/1","concatenate/1"),
       ("in2/1","reinterpret2/1"), ("reinterpret2/1","concatenate/2")] []) := rfl

theorem createNode_eq : createNode = (
  fun (name : String) =>
    block name "casper_library_flow_control/bus_create" [("inputNum",number 2)]) := rfl

theorem replicateDrawing_eq : replicateDrawing = (
  .system [port "in" "built-in/inport" 1, delayNode "din0_0" 1 "off", delayNode "din0_1" 1 "off",
      createNode "bussify", port "out" "built-in/outport" 1]
      [("in/1","din0_0/1"), ("in/1","din0_1/1"), ("din0_0/1","bussify/1"),
       ("din0_1/1","bussify/2"), ("bussify/1","out/1")] [("bussify",createDrawing)]) := rfl

theorem replicateNode_eq : replicateNode = (
  fun (name : String) =>
    block name "casper_library_bus/bus_replicate" [("replication",number 2), ("csp_latency",number 1),
      ("implementation",textValue "core"), ("misc",textValue "off")]) := rfl

theorem expansionLane_eq : expansionLane = (
  fun (count index : Nat) (w bp : Int) (signed : Bool) =>
    let suffix := toString (count-index)
    let slice := "slice" ++ suffix
    let cast := "reinterpret" ++ suffix
    let output := (if index == 0 then "msb_" else if index+1 == count then "lsb_" else "") ++ "out" ++ suffix
    ([block slice "xbsIndex_r4/Slice" [("boolean_output",textValue "off"), ("nbits",number w),
        ("bit1",number (-(index : Int) * w))],
      reinterpretNode cast (if signed then "Signed  (2's comp)" else "Unsigned") bp,
      port output "built-in/outport" (index+1)],
     [("bus_in/1",slice++"/1"), (slice++"/1",cast++"/1"), (cast++"/1",output++"/1")])) := rfl

theorem expandDrawing_eq : expandDrawing = (
  fun (count : Nat) (w bp : Int) (signed : Bool) =>
    let lanes := (List.range count).map fun i => expansionLane count i w bp signed
    .system (port "bus_in" "built-in/inport" 1 :: lanes.flatMap Prod.fst) (lanes.flatMap Prod.snd) []) := rfl

theorem expandNode_eq : expandNode = (
  fun (name : String) (w : Int) (signed selector : Bool) =>
    let count := if signed then 4 else 2
    let vector := fun (x : Int) => if selector then number x else vectorValue (List.replicate count x)
    block name "casper_library_flow_control/bus_expand"
      [("mode",textValue (if signed || selector then "divisions of equal size" else "divisions of arbitrary size")),
       ("outputNum",number count), ("outputWidth",vector w), ("outputBinaryPt",vector (if signed then w-1 else 0)),
       ("outputArithmeticType",vector (if signed then 1 else 0)),
       ("show_format",textValue (if signed then "off" else "on")), ("outputToWorkspace",textValue "off"),
       ("variablePrefix",textValue (if signed then "out" else "")), ("outputToModelAsWell",textValue "on")]) := rfl

theorem muxDrawing_eq : muxDrawing = (
  fun (n : Int) (u : Nat) =>
    let mux := fun name => block name "xbsIndex_r4/Mux" [("inputs",number 2), ("latency",number u)]
    .system [port "sel" "built-in/inport" 1, port "d0" "built-in/inport" 2, port "d1" "built-in/inport" 3,
      expandNode "sel_expand" 1 false true, expandNode "expand0" n false false, expandNode "expand1" n false false,
      mux "mux0", mux "mux1", createNode "d_bussify", port "out" "built-in/outport" 1]
      [("sel/1","sel_expand/1"), ("d0/1","expand0/1"), ("d1/1","expand1/1"),
       ("sel_expand/1","mux0/1"), ("expand0/1","mux0/2"), ("expand1/1","mux0/3"),
       ("sel_expand/2","mux1/1"), ("expand0/2","mux1/2"), ("expand1/2","mux1/3"),
       ("mux0/1","d_bussify/1"), ("mux1/1","d_bussify/2"), ("d_bussify/1","out/1")]
      [("sel_expand",expandDrawing 2 1 0 false), ("expand0",expandDrawing 2 n 0 false),
       ("expand1",expandDrawing 2 n 0 false), ("d_bussify",createDrawing)]) := rfl

theorem multiplierNode_eq : multiplierNode = (
  fun (e : Effective) =>
    let p := e.parameters
    block "cmult" "casper_library_multipliers/cmult"
      [("n_bits_a",number p.nBits), ("bin_pt_a",number (p.nBits-1)),
       ("n_bits_b",number p.rotationBits), ("bin_pt_b",number (p.rotationBits-1)),
       ("n_bits_ab",number p.nBits), ("bin_pt_ab",number (p.nBits-1)),
       ("quantization",textValue (roundingLabel p.quantization)), ("floating_point",number 0),
       ("float_type",number 1), ("exp_width",number 8), ("frac_width",number 24),
       ("overflow",textValue "Saturate"), ("in_latency",number 1), ("mult_latency",number p.multLatency),
       ("add_latency",number e.timing.addLatency), ("conv_latency",number p.convLatency),
       ("conjugated",textValue "off"), ("pipeline_cmult_en",number 0), ("pipeline_latency",number 0),
       ("multiplier_implementation",textValue "behavioral HDL"), ("async",textValue "off"),
       ("pipelined_enable",textValue "off")]) := rfl

theorem productNode_eq : productNode = (
  fun (name : String) (latency : Int) =>
    block name "xbsIndex_r4/Mult" [("use_behavioral_HDL",textValue "on"), ("use_embedded",textValue "off"),
      ("en",textValue "off"), ("latency",number latency), ("precision",textValue "Full")]) := rfl

theorem sumNode_eq : sumNode = (
  fun (name mode : String) (latency : Int) =>
    block name "xbsIndex_r4/AddSub" [("en",textValue "off"), ("use_behavioral_HDL",textValue "on"),
      ("pipelined",textValue "on"), ("latency",number latency), ("use_rpm",textValue "on"),
      ("precision",textValue "Full"), ("mode",textValue mode)]) := rfl

theorem convertNode_eq : convertNode = (
  fun (name : String) (p : Parameters) =>
    block name "xbsIndex_r4/Convert" [("en",textValue "off"), ("n_bits",number p.nBits),
      ("bin_pt",number (p.nBits-1)), ("quantization",textValue (roundingLabel p.quantization)),
      ("overflow",textValue "Saturate"), ("pipeline",textValue "on"), ("latency",number p.convLatency)]) := rfl

theorem multiplierDrawing_eq : multiplierDrawing = (
  fun (e : Effective) =>
    let p := e.parameters
    .system [port "a" "built-in/Inport" 1, port "b" "built-in/Inport" 2,
      replicateNode "a_replicate", replicateNode "b_replicate",
      expandNode "a_expand" p.nBits true false, expandNode "b_expand" p.rotationBits true false,
      productNode "rere" p.multLatency, productNode "imim" p.multLatency,
      productNode "imre" p.multLatency, productNode "reim" p.multLatency,
      sumNode "addsub_re" "Subtraction" e.timing.addLatency, sumNode "addsub_im" "Addition" e.timing.addLatency,
      convertNode "convert_re" p, convertNode "convert_im" p,
      block "ri_to_c" "casper_library_misc/ri_to_c" [("LinkStatus",textValue "inactive")],
      port "ab" "built-in/Outport" 1]
      [("a/1","a_replicate/1"), ("b/1","b_replicate/1"), ("a_replicate/1","a_expand/1"),
       ("b_replicate/1","b_expand/1"), ("a_expand/1","rere/1"), ("b_expand/1","rere/2"),
       ("a_expand/2","imim/1"), ("b_expand/2","imim/2"), ("a_expand/4","imre/1"), ("b_expand/3","imre/2"),
       ("a_expand/3","reim/1"), ("b_expand/4","reim/2"), ("rere/1","addsub_re/1"), ("imim/1","addsub_re/2"),
       ("imre/1","addsub_im/1"), ("reim/1","addsub_im/2"), ("addsub_re/1","convert_re/1"),
       ("addsub_im/1","convert_im/1"), ("convert_re/1","ri_to_c/1"), ("convert_im/1","ri_to_c/2"),
       ("ri_to_c/1","ab/1")]
      [("a_replicate",replicateDrawing), ("b_replicate",replicateDrawing),
       ("a_expand",expandDrawing 4 p.nBits (p.nBits-1) true),
       ("b_expand",expandDrawing 4 p.rotationBits (p.rotationBits-1) true), ("ri_to_c",riDrawing)]) := rfl

theorem romNode_eq : romNode = (
  fun (name : String) (e : Effective) (width : Int) (words : Nat → Int) =>
    ⟨⟨name,"xbsIndex_r4/ROM"⟩,
     [("depth",number ((2 : Int) ^ (e.refBits + e.timing.wclBits))), ("latency",number e.parameters.bramLatency),
      ("arith_type",textValue "Unsigned"), ("n_bits",number width), ("bin_pt",number 0),
      ("optimize",textValue "Speed"), ("distributed_mem",textValue (memoryLabel e.parameters.memory))], some words⟩) := rfl

theorem romNodes_eq : romNodes = (
  fun (e : Effective) (samples : Nat → Sample) =>
    let width := 2 * e.parameters.nBits
    let words := referenceWord e samples
    if width ≤ 53 then [romNode "reference_values" e width words] else
      [romNode "reference_values_low" e 32 (fun a => words a % 4294967296),
       romNode "reference_values_high" e (width-32) (fun a => words a / 4294967296),
       block "reference_values" "xbsIndex_r4/Concat" [("num_inputs",number 2)]]) := rfl

theorem rotationNode_eq : rotationNode = (
  fun (name func : String) (e : Effective) =>
    let p := e.parameters
    let expr := func ++ "(" ++ toString (2 ^ e.timing.wclBits) ++ "*(pi*(2/(2^" ++
      toString (p.phaseStepBits-p.phaseStepsBits) ++ "))/2^" ++ toString p.phaseStepsBits ++ "))"
    block name "xbsIndex_r4/Constant" [("const",textValue expr), ("n_bits",number p.rotationBits),
      ("bin_pt",number (p.rotationBits-1)), ("explicit_period",textValue "on"), ("period",number 1)]) := rfl

theorem generatedNodes_eq : generatedNodes = (
  fun (e : Effective) (samples : Nat → Sample) =>
    let p := e.parameters
    let k := e.timing.wclBits
    let middle := p.phaseStepsBits - (k + e.refBits : Nat)
    let d := (e.timing.wcl : Int)
    [port "sync" "built-in/Inport" 1, port "en" "built-in/Inport" 2, port "misci" "built-in/Inport" 3,
     block "count" "xbsIndex_r4/Counter" [("n_bits",number p.phaseStepsBits), ("rst",textValue "on"),
       ("en",textValue "on"), ("use_behavioral_HDL",textValue "on"), ("implementation",textValue "Fabric")],
     block "choice" "xbsIndex_r4/Slice" [("nbits",number middle), ("mode",textValue "Upper Bit Location + Width"),
       ("bit1",number (-(e.refBits : Int)))],
     block "segment" "xbsIndex_r4/Slice" [("mode",textValue "Upper Bit Location + Width"), ("nbits",number e.refBits)],
     block "offset" "xbsIndex_r4/Slice" [("nbits",number k), ("mode",textValue "Lower Bit Location + Width"),
       ("bit0",number 0)],
     block "concat" "xbsIndex_r4/Concat" [("num_inputs",number 2)],
     delayNode "dconcat" (addressDelay e) "on",
     block "constant" "xbsIndex_r4/Constant" [("const",number 0), ("arith_type",textValue "Unsigned"),
       ("n_bits",number middle), ("bin_pt",number 0), ("explicit_period",textValue "on")],
     block "select" "xbsIndex_r4/Relational" [("mode",textValue "a!=b"), ("latency",number 1)],
     delayNode "dselect" (selectionDelay e) "on", replicateNode "sel_replicate"] ++ romNodes e samples ++
    [delayNode "doffset0" 1 "on", delayNode "doffset1" d "on",
     ⟨⟨"working_values","xbsIndex_r4/Dual Port RAM"⟩, [("depth",number ((2 : Int)^k)),
       ("distributed_mem",textValue "Distributed memory"), ("latency",number e.timing.workingLatency)],some (fun _ => 0)⟩,
     block "arnold" "built-in/Terminator" [], rotationNode "rotation_real" "cos" e, rotationNode "rotation_imag" "-sin" e,
     block "ri_to_c" "casper_library_misc/ri_to_c" [], multiplierNode e,
     block "outmux" "casper_library_bus/bus_mux" [("n_inputs",number 2), ("n_bits",vectorValue [p.nBits,p.nBits]),
       ("cmplx",textValue "off"), ("misc",textValue "off"), ("mux_latency",number e.timing.muxLatency)],
     delayNode "dcoeffs" 1 "on", block "c_to_ri" "casper_library_misc/c_to_ri"
       [("n_bits",number p.nBits), ("bin_pt",number (p.nBits-1))],
     port "cos" "built-in/Outport" 2, port "-sin" "built-in/Outport" 3, delayNode "den0" d "on",
     delayNode "den1" (d+1) "on", port "dvalid" "built-in/Outport" 4, delayNode "dsync" (d+1) "on",
     port "sync_out" "built-in/Outport" 1, delayNode "dmisc" (d+1) "on", port "misco" "built-in/Outport" 5]) := rfl

theorem generatedWires_eq : generatedWires = (
  fun (e : Effective) =>
    if 2 * e.parameters.nBits ≤ 53 then sourceEdges else
      sourceEdges.take 12 ++ [("dconcat/1","reference_values_low/1"), ("dconcat/1","reference_values_high/1"),
        ("reference_values_high/1","reference_values/1"), ("reference_values_low/1","reference_values/2")] ++
      sourceEdges.drop 13) := rfl

theorem generatedChildren_eq : generatedChildren = (
  fun (e : Effective) =>
    [("sel_replicate",replicateDrawing), ("ri_to_c",riDrawing), ("cmult",multiplierDrawing e),
     ("outmux",muxDrawing e.parameters.nBits e.timing.muxLatency), ("c_to_ri",crDrawing e.parameters.nBits)]) := rfl

theorem generatedDrawing_eq : generatedDrawing = (
  fun (e : Effective) (samples : Nat → Sample) =>
    .system (generatedNodes e samples) (generatedWires e) (generatedChildren e)) := rfl

theorem familyDrawing_eq : familyDrawing = (
  fun (p : Parameters) (samples : Nat → Sample) =>
    match resolveConfig p with
    | .ready e => some (generatedDrawing e samples)
    | .empty => some (.system [] [] [])
    | _ => none) := rfl

theorem contents_eq : contents = (
  fun
    | .system ns ws cs => (ns,ws,cs)) := rfl

theorem generatorFor_eq : generatorFor = (
  fun
    | "casper_library_flow_control/bus_create" => some .create
    | "casper_library_flow_control/bus_expand" => some .expand
    | "casper_library_bus/bus_mux" => some .mux
    | "casper_library_bus/bus_replicate" => some .replicate
    | "casper_library_multipliers/cmult" => some .cmult
    | _ => none) := rfl

theorem visitChild_eq : visitChild = (
  fun (hash : HashCell) (site : Site) (path : List String) (g : Generator) (args : Arguments) =>
    let decision := childDecision g args site.edits hash site.saved
    let success := if decision == .rebuild then saveState hash site.library (stateArgs (generatorDefaults g) args)
      else site.saved
    let failure := if decision == .rebuild && g == .cmult then { site.saved with state := none } else site.saved
    ⟨path, decision, success, failure⟩) := rfl

theorem redraw_eq : redraw = (
  fun (result : Update) (samples : Nat → Sample) (hash : HashCell)
      (sites : List String → Site) =>
    match result.action with
    | .placeholder => (some (.system [] [] []), [])
    | .draw e =>
      let drawing := generatedDrawing e samples
      (some drawing, planVisits hash sites [] drawing)
    | _ => (none, [])) := rfl

end Casper.FeedbackOsc

namespace Casper.FeedbackOsc

/-- Read the initializer functions of the actual parallel nodes in source
order (low, high, concat). Missing initialization never supplies a value. -/
def readRomNodes (nodes : List Instance) (a : Nat) : Option Int :=
  match nodes with
  | [one] => one.initVector.map (fun f => f a)
  | [low,high,_] => do
    let lo ← low.initVector
    let hi ← high.initVector
    return hi a * 4294967296 + lo a
  | _ => none

theorem drawn_rom_exact (p : Parameters) (e : Effective) (h : resolveConfig p = .ready e)
    (samples : Nat → Sample) (a : Nat) :
    let n := p.nBits.toNat
    let nodes := romNodes e samples
    readRomNodes nodes a = some (referenceWord e samples a) ∧
    (readRomNodes nodes a).map (unpack n) = some (physicalTable e samples a) ∧
    (∀ node ∈ nodes, node.initVector.isSome = true →
      node.params.lookup "latency" = some (number p.bramLatency) ∧
      node.params.lookup "distributed_mem" = some (textValue (memoryLabel p.memory))) := by
  have he := ready_parameters_preserved p e h
  have hw := ready_positive_widths p e h
  have heq : readRomNodes (romNodes e samples) a = some (referenceWord e samples a) := by
    unfold romNodes
    dsimp only
    split
    · rfl
    · change some (referenceWord e samples a / 4294967296 * 4294967296 +
        referenceWord e samples a % 4294967296) = _
      congr 1
      omega
  refine ⟨heq, ?_, ?_⟩
  · rw [heq, (physical_table_exact p e h samples a).1]
    simp only [referenceWord, he, Option.map_some]
    exact congrArg some (doubles2unsigned_contract p.nBits.toNat (by omega) (by omega) _).2.2.2.2.2
  · intro node hn hi
    unfold romNodes at hn
    dsimp only at hn
    split at hn
    · simp only [List.mem_singleton] at hn
      subst node
      rw [← he]
      exact ⟨rfl,rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl
      · rw [← he]; exact ⟨rfl,rfl⟩
      · rw [← he]; exact ⟨rfl,rfl⟩
      · contradiction

theorem rejected_bram_no_drawing (p : Parameters) (hn : 0 < p.nBits) (hw : p.nBits ≤ 32)
    (hr : p.rotationBits ≠ 0) (t : TimingChoice) (ht : finalSchedule p = some t)
    (hb : (t.wcl : Int) - t.muxLatency < p.bramLatency) (samples : Nat → Sample) :
    familyDrawing p samples = none ∧ resolveConfig p = .sourceError .invalidBramLatency := by
  have h := (bram_rejection_iff p hn hw hr t ht).2 hb
  exact ⟨by simp [familyDrawing,h],h⟩

end Casper.FeedbackOsc
