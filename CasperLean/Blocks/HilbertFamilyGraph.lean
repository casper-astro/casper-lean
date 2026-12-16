import CasperLean.Blocks.HilbertFamilyRun

/-! Executable interpretation of the source-named Hilbert component drawing.

The interpreter below reads the actual incoming edges of `wires c`; it does not
substitute the public output formula or assume a child refinement. Missing
nodes, missing input wires and unsupported producer ports produce `none`.
Regroup/expand/join nodes operate on typed component buses, not physical BitVec
packing. Source checker evidence binds these represented node kinds and child
parameters to the pinned initializer. Vendor bit encoding remains external.
-/
namespace Casper.Blocks.HilbertFamily.Graph

structure Drawing where
  vertices : List String
  edges : List (String × String)
  deriving DecidableEq, Repr

def drawing (c : Config) : Drawing := ⟨nodes c, wires c⟩

/-- Search the actual edge list by destination port, in drawing order. -/
def incoming : List (String × String) → String → Option String
  | [], _ => none
  | (source, target) :: rest, destination =>
      if target = destination then some source else incoming rest destination

inductive Opcode where
  | add | sub
  deriving DecidableEq, Repr

structure ArithmeticParameters where
  opcode : Opcode
  lanes : Nat
  mode : Mode
  inputWidth : Nat
  outputWidth : Nat
  binaryPoint : Int
  latency : Nat
  complex : Bool
  misc : Bool
  asynchronous : Bool
  inputPipeline : Bool
  inputPipelineLatency : Nat
  deriving DecidableEq, Repr

/-- Component arithmetic interface (fixed AddSub or floating subsystem). -/
def arithmeticParameters (c : Config) (op : Opcode) : ArithmeticParameters :=
  ⟨op, c.lanes, c.mode,
   if c.mode = .fixed then c.width else c.expWidth + c.precision,
   if c.mode = .fixed then c.width + 1 else c.expWidth + c.precision,
   if c.mode = .fixed then c.binaryPoint else 0,
   c.addLatency, false, false, false, false, 0⟩

structure ConversionParameters where
  lanes : Nat
  inputWidth : Nat
  inputBinaryPoint : Int
  outputWidth : Nat
  outputBinaryPoint : Int
  latency : Nat
  nearestEven : Bool
  wrapOverflow : Bool
  overflowPort : Bool
  deriving DecidableEq, Repr

def conversionParameters (c : Config) : ConversionParameters :=
  ⟨4*c.lanes, c.width+1, c.binaryPoint+1, c.width, c.binaryPoint,
   c.convLatency, true, false, false⟩

/-- The opmode comes from the primitive descriptor, not from payload values. -/
def arithmeticPort (source : String) : Option (String × Opcode) :=
  if source = "add_even_real/1" then some ("add_even_real", .add)
  else if source = "sub_odd_imag/1" then some ("sub_odd_imag", .sub)
  else if source = "sub_even_imag/1" then some ("sub_even_imag", .sub)
  else if source = "add_odd_real/1" then some ("add_odd_real", .add)
  else if source = "fp_add_even_real/1" then some ("fp_add_even_real", .add)
  else if source = "fp_sub_odd_imag/1" then some ("fp_sub_odd_imag", .sub)
  else if source = "fp_sub_even_imag/1" then some ("fp_sub_even_imag", .sub)
  else if source = "fp_add_odd_real/1" then some ("fp_add_odd_real", .add)
  else none

/-- The final Boolean selects the real or imaginary output of a bus expander. -/
def componentPort (source : String) : Option (String × Bool) :=
  if source = "bus_expand_a/1" then some ("bus_expand_a", false)
  else if source = "bus_expand_a/2" then some ("bus_expand_a", true)
  else if source = "bus_expand_b/1" then some ("bus_expand_b", false)
  else if source = "bus_expand_b/2" then some ("bus_expand_b", true)
  else none

def inputBus (g : Drawing) (x : Frame α n) (source : String) :
    Option (Fin n → Complex α) :=
  if source = "a/1" then if "a" ∈ g.vertices then some x.a else none
  else if source = "b/1" then if "b" ∈ g.vertices then some x.b else none
  else none

def mungeAt (g : Drawing) (x : Frame α n) (name : String) : Option (SplitBus α n) :=
  if name ∈ g.vertices then do
    let source ← incoming g.edges (name ++ "/1")
    let bus ← inputBus g x source
    pure (regroup bus)
  else none

def inputMunge (g : Drawing) (x : Frame α n) (source : String) : Option (SplitBus α n) :=
  if source = "munge_a/1" then mungeAt g x "munge_a"
  else if source = "munge_b/1" then mungeAt g x "munge_b"
  else none

def expandAt (g : Drawing) (x : Frame α n) (name : String) : Option (SplitBus α n) :=
  if name ∈ g.vertices then do
    let source ← incoming g.edges (name ++ "/1")
    inputMunge g x source
  else none

def component (g : Drawing) (x : Frame α n) (source : String) : Option (Fin n → α) := do
  let (name, imag) ← componentPort source
  let bus ← expandAt g x name
  pure (if imag then bus.imag else bus.real)

def arithmeticBus (g : Drawing) (operate : Opcode → α → α → α)
    (x : Frame α n) (source : String) : Option (Fin n → α) := do
  let (name, opcode) ← arithmeticPort source
  if name ∈ g.vertices then do
    let lhsSource ← incoming g.edges (name ++ "/1")
    let rhsSource ← incoming g.edges (name ++ "/2")
    let lhs ← component g x lhsSource
    let rhs ← component g x rhsSource
    pure (fun i => operate opcode (lhs i) (rhs i))
  else none

def concatSlot (g : Drawing) (operate : Opcode → α → α → α)
    (x : Frame α n) (destination : String) : Option (Fin n → α) :=
  if "Concat" ∈ g.vertices then do
    let source ← incoming g.edges destination
    arithmeticBus g operate x source
  else none

def concatBuses (g : Drawing) (operate : Opcode → α → α → α)
    (x : Frame α n) : Option (Slots α n) := do
  let first ← concatSlot g operate x "Concat/1"
  let second ← concatSlot g operate x "Concat/2"
  let third ← concatSlot g operate x "Concat/3"
  let fourth ← concatSlot g operate x "Concat/4"
  pure ⟨first, second, third, fourth⟩

def fixedPrimitive (h : Int) : Opcode → Int → Int → Int
  | .add, a, b => wrap (2*h) (a+b)
  | .sub, a, b => wrap (2*h) (a-b)

def floatingPrimitive (format : Float.Format) : Opcode → Float.Value → Float.Value → Float.Value
  | .add, a, b => Float.add format a b
  | .sub, a, b => Float.sub format a b

/-- Traverse all three fixed-mode post-arithmetic edges before converting.
The Scale(-1) changes the binary point; conversion's integer operation is
the separately proved nearest-even halving followed by signed saturation. -/
def fixedExpanded (c : Config) (g : Drawing) (x : Frame Int c.lanes) :
    Option (Slots Int c.lanes) :=
  if "bus_expand" ∈ g.vertices ∧ "bus_convert" ∈ g.vertices ∧ "bus_scale" ∈ g.vertices then do
    let intoExpand ← incoming g.edges "bus_expand/1"
    let intoConvert ← incoming g.edges "bus_convert/1"
    let intoScale ← incoming g.edges "bus_scale/1"
    if intoExpand = "bus_convert/1" ∧ intoConvert = "bus_scale/1" ∧ intoScale = "Concat/1" then do
      let buses ← concatBuses g (fixedPrimitive (halfRange (c.width-1))) x
      pure (mapSlots (convertFixed (halfRange (c.width-1))) buses)
    else none
  else none

/-- The actual floating drawing directly connects Concat to bus_expand. -/
def floatingExpanded (c : Config) (g : Drawing) (x : Frame Float.Value c.lanes) :
    Option (Slots Float.Value c.lanes) :=
  if "bus_expand" ∈ g.vertices then do
    let source ← incoming g.edges "bus_expand/1"
    if source = "Concat/1" then concatBuses g (floatingPrimitive (floatFormat c)) x
    else none
  else none

def expansionPort (buses : Slots α n) (source : String) : Option (Fin n → α) :=
  if source = "bus_expand/1" then some buses.evenReal
  else if source = "bus_expand/2" then some buses.oddImag
  else if source = "bus_expand/3" then some buses.evenImag
  else if source = "bus_expand/4" then some buses.oddReal
  else none

def expansionIndex (source : String) : Option Nat :=
  if source = "bus_expand/1" then some 0
  else if source = "bus_expand/2" then some 1
  else if source = "bus_expand/3" then some 2
  else if source = "bus_expand/4" then some 3
  else none

def wiredOutputPermutation (g : Drawing) : Option (List Nat) := do
  let er ← incoming g.edges "ri_to_c/1" >>= expansionIndex
  let ei ← incoming g.edges "ri_to_c/2" >>= expansionIndex
  let oddr ← incoming g.edges "ri_to_c1/1" >>= expansionIndex
  let oddi ← incoming g.edges "ri_to_c1/2" >>= expansionIndex
  pure [er, ei, oddr, oddi]

def joinAt (g : Drawing) (buses : Slots α n) (name : String) :
    Option (Fin n → Complex α) :=
  if name ∈ g.vertices then do
    let realSource ← incoming g.edges (name ++ "/1")
    let imagSource ← incoming g.edges (name ++ "/2")
    let realBus ← expansionPort buses realSource
    let imagBus ← expansionPort buses imagSource
    pure (fun i => ⟨realBus i, imagBus i⟩)
  else none

def complexJoin (g : Drawing) (buses : Slots α n) (source : String) :
    Option (Fin n → Complex α) :=
  if source = "ri_to_c/1" then joinAt g buses "ri_to_c"
  else if source = "ri_to_c1/1" then joinAt g buses "ri_to_c1"
  else none

def outputMungeAt (g : Drawing) (buses : Slots α n) (name : String) :
    Option (Fin n → Complex α) :=
  if name ∈ g.vertices then do
    let source ← incoming g.edges (name ++ "/1")
    complexJoin g buses source
  else none

def outputMunge (g : Drawing) (buses : Slots α n) (source : String) :
    Option (Fin n → Complex α) :=
  if source = "munge_even/1" then outputMungeAt g buses "munge_even"
  else if source = "munge_odd/1" then outputMungeAt g buses "munge_odd"
  else none

def publicOutput (g : Drawing) (buses : Slots α n) (name : String) :
    Option (Fin n → Complex α) :=
  if name ∈ g.vertices then do
    let source ← incoming g.edges (name ++ "/1")
    outputMunge g buses source
  else none

def outputs (g : Drawing) (buses : Slots α n) : Option (Outputs α n) := do
  let even ← publicOutput g buses "even"
  let odd ← publicOutput g buses "odd"
  pure ⟨even, odd⟩

def executeFixedDrawing (c : Config) (g : Drawing) (x : Frame Int c.lanes) :
    Option (Outputs Int c.lanes) := do
  let buses ← fixedExpanded c g x
  outputs g buses

def executeFloatDrawing (c : Config) (g : Drawing) (x : Frame Float.Value c.lanes) :
    Option (Outputs Float.Value c.lanes) := do
  let buses ← floatingExpanded c g x
  outputs g buses

def executeFixedGraph (c : Config) (x : Frame Int c.lanes) : Option (Outputs Int c.lanes) :=
  executeFixedDrawing c (drawing c) x

def executeFloatGraph (c : Config) (x : Frame Float.Value c.lanes) :
    Option (Outputs Float.Value c.lanes) := executeFloatDrawing c (drawing c) x

theorem child_parameters_fixed (c : Config) (op : Opcode) (hm : c.mode = .fixed) :
    arithmeticParameters c op =
      ⟨op, c.lanes, .fixed, c.width, c.width+1, c.binaryPoint,
       c.addLatency, false, false, false, false, 0⟩ ∧
    conversionParameters c =
      ⟨4*c.lanes, c.width+1, c.binaryPoint+1, c.width, c.binaryPoint,
       c.convLatency, true, false, false⟩ := by
  simp [arithmeticParameters, conversionParameters, hm]

theorem child_parameters_float (c : Config) (op : Opcode) (hm : c.mode ≠ .fixed) :
    arithmeticParameters c op =
      ⟨op, c.lanes, c.mode, c.expWidth+c.precision, c.expWidth+c.precision, 0,
       c.addLatency, false, false, false, false, 0⟩ := by
  simp [arithmeticParameters, hm]

theorem arithmetic_nodes_present (c : Config) (hn : c.lanes ≠ 0) :
    (arithmeticName c "add_even_real") ∈ (drawing c).vertices ∧
    (arithmeticName c "sub_odd_imag") ∈ (drawing c).vertices ∧
    (arithmeticName c "sub_even_imag") ∈ (drawing c).vertices ∧
    (arithmeticName c "add_odd_real") ∈ (drawing c).vertices := by
  simp [drawing, nodes, commonNodes, hn]

theorem subtraction_input_ports (c : Config) (hn : c.lanes ≠ 0) :
    incoming (drawing c).edges (arithmeticName c "sub_odd_imag/1") = some "bus_expand_b/1" ∧
    incoming (drawing c).edges (arithmeticName c "sub_odd_imag/2") = some "bus_expand_a/1" ∧
    incoming (drawing c).edges (arithmeticName c "sub_even_imag/1") = some "bus_expand_a/2" ∧
    incoming (drawing c).edges (arithmeticName c "sub_even_imag/2") = some "bus_expand_b/2" := by
  by_cases h : c.mode = .fixed <;> simp [drawing, wires, commonWires, arithmeticName, h, incoming, hn]

theorem source_output_permutation (c : Config) (hn : c.lanes ≠ 0) :
    wiredOutputPermutation (drawing c) = some outputPermutation := by
  by_cases h : c.mode = .fixed <;>
    simp [arithmeticName, h, wiredOutputPermutation, drawing, wires, commonWires, incoming,
    expansionIndex, outputPermutation, hn]

theorem concat_fixed_bridge (c : Config) (hn : c.lanes ≠ 0)
    (x : Frame Int c.lanes) :
    concatBuses (drawing c) (fixedPrimitive (halfRange (c.width-1))) x =
      some (arithmetic (halfRange (c.width-1)) x) := by
  by_cases h : c.mode = .fixed <;>
    simp [arithmeticName, h, concatBuses, concatSlot, arithmeticBus, arithmeticPort, component,
    componentPort, expandAt, inputMunge, mungeAt, inputBus, drawing, nodes,
    commonNodes, wires, commonWires, incoming, fixedPrimitive, arithmetic, regroup, hn]

theorem concat_float_bridge (c : Config) (hn : c.lanes ≠ 0)
    (x : Frame Float.Value c.lanes) :
    concatBuses (drawing c) (floatingPrimitive (floatFormat c)) x =
      some (floatArithmetic (floatFormat c) x) := by
  by_cases h : c.mode = .fixed <;>
    simp [arithmeticName, h, concatBuses, concatSlot, arithmeticBus, arithmeticPort, component,
    componentPort, expandAt, inputMunge, mungeAt, inputBus, drawing, nodes,
    commonNodes, wires, commonWires, incoming, floatingPrimitive, floatArithmetic, regroup, hn]

theorem outputs_bridge (c : Config) (hn : c.lanes ≠ 0) (buses : Slots α c.lanes) :
    outputs (drawing c) buses = some (reassemble buses) := by
  by_cases h : c.mode = .fixed <;>
    simp [arithmeticName, h, outputs, publicOutput, outputMunge, outputMungeAt, complexJoin, joinAt,
    expansionPort, drawing, nodes, commonNodes, wires, commonWires, incoming,
    reassemble, hn]
  all_goals exact ⟨rfl, rfl⟩

theorem fixed_expanded_bridge (c : Config) (hn : c.lanes ≠ 0) (hm : c.mode = .fixed)
    (x : Frame Int c.lanes) :
    fixedExpanded c (drawing c) x =
      some (mapSlots (convertFixed (halfRange (c.width-1))) (arithmetic (halfRange (c.width-1)) x)) := by
  have hv : "bus_expand" ∈ (drawing c).vertices ∧
      "bus_convert" ∈ (drawing c).vertices ∧ "bus_scale" ∈ (drawing c).vertices := by
    simp [drawing, nodes, commonNodes, hn, hm]
  have he : incoming (drawing c).edges "bus_expand/1" = some "bus_convert/1" := by
    simp [drawing, wires, commonWires, arithmeticName, incoming, hn, hm]
  have hc : incoming (drawing c).edges "bus_convert/1" = some "bus_scale/1" := by
    simp [drawing, wires, commonWires, arithmeticName, incoming, hn, hm]
  have hs : incoming (drawing c).edges "bus_scale/1" = some "Concat/1" := by
    simp [drawing, wires, commonWires, arithmeticName, incoming, hn, hm]
  simp [fixedExpanded, hv, he, hc, hs, concat_fixed_bridge c hn x]

theorem float_expanded_bridge (c : Config) (hn : c.lanes ≠ 0) (hm : c.mode ≠ .fixed)
    (x : Frame Float.Value c.lanes) :
    floatingExpanded c (drawing c) x = some (floatArithmetic (floatFormat c) x) := by
  have hv : "bus_expand" ∈ (drawing c).vertices := by
    simp [drawing, nodes, commonNodes, hn]
  have he : incoming (drawing c).edges "bus_expand/1" = some "Concat/1" := by
    simp [drawing, wires, commonWires, arithmeticName, incoming, hn, hm]
  simp [floatingExpanded, hv, he, concat_float_bridge c hn x]

/-- The actual generated fixed graph is interpreted from its incoming wires.
No frame-legality or implementation/specification equality premise is needed
for this structural composition bridge. Numerical legality enters below. -/
theorem fixed_graph_bridge (c : Config) (hn : c.lanes ≠ 0) (hm : c.mode = .fixed)
    (x : Frame Int c.lanes) :
    executeFixedGraph c x = some (executeFixed (halfRange (c.width-1)) x) := by
  unfold executeFixedGraph executeFixedDrawing
  rw [fixed_expanded_bridge c hn hm x]
  simpa [executeFixed] using outputs_bridge c hn
    (mapSlots (convertFixed (halfRange (c.width-1))) (arithmetic (halfRange (c.width-1)) x))

theorem float_graph_bridge (c : Config) (hn : c.lanes ≠ 0) (hm : c.mode ≠ .fixed)
    (x : Frame Float.Value c.lanes) :
    executeFloatGraph c x = some (executeFloat (floatFormat c) x) := by
  unfold executeFloatGraph executeFloatDrawing
  rw [float_expanded_bridge c hn hm x]
  simpa [executeFloat] using outputs_bridge c hn (floatArithmetic (floatFormat c) x)

theorem fixed_graph_contract (c : Config) (hn : c.lanes ≠ 0) (hm : c.mode = .fixed)
    (x : Frame Int c.lanes) (hx : FrameLegal (halfRange (c.width-1)) x) :
    executeFixedGraph c x = some (fixedFormula (halfRange (c.width-1)) x) ∧
    FixedContract (halfRange (c.width-1)) x (executeFixed (halfRange (c.width-1)) x) := by
  constructor
  · rw [fixed_graph_bridge c hn hm x, fixed_sample_contract _ x hx]
  · exact fixed_numerical_contract _ (halfRange_positive _) x hx

theorem float_graph_contract (c : Config) (hn : c.lanes ≠ 0) (hm : c.mode ≠ .fixed)
    (x : Frame Float.Value c.lanes) :
    ∃ y, executeFloatGraph c x = some y ∧ FloatingContract (floatFormat c) x y := by
  exact ⟨executeFloat (floatFormat c) x, float_graph_bridge c hn hm x,
    float_sample_contract _ _⟩

theorem missing_input_rejected (g : Drawing) (x : Frame α n) (name : String)
    (h : incoming g.edges (name ++ "/1") = none) : mungeAt g x name = none := by
  by_cases hm : name ∈ g.vertices <;> simp [mungeAt, hm, h]

theorem unsupported_producer_rejected (g : Drawing) (x : Frame α n) :
    component g x "not_a_producer/1" = none := by
  simp [component, componentPort]

theorem empty_graph_rejected (c : Config) (hn : c.lanes = 0)
    (x : Frame Int c.lanes) (y : Frame Float.Value c.lanes) :
    executeFixedGraph c x = none ∧ executeFloatGraph c y = none := by
  simp [executeFixedGraph, executeFixedDrawing, executeFloatGraph, executeFloatDrawing,
    fixedExpanded, floatingExpanded, drawing, nodes, hn]

def fixedHistory (c : Config) (x : History (Frame Int c.lanes)) (t : Nat) :
    Option (Outputs Int c.lanes) :=
  pipeline (c.addLatency+c.convLatency) (fun s => (x s).bind (executeFixedGraph c)) t

def floatHistory (c : Config) (x : History (Frame Float.Value c.lanes)) (t : Nat) :
    Option (Outputs Float.Value c.lanes) :=
  pipeline c.addLatency (fun s => (x s).bind (executeFloatGraph c)) t

theorem fixed_history_bridge (c : Config) (hn : c.lanes ≠ 0) (hm : c.mode = .fixed)
    (x : History (Frame Int c.lanes)) (t : Nat) :
    fixedHistory c x t = evalFixed c x t := by
  have hx : (fun s => (x s).bind (executeFixedGraph c)) =
      (fun s => (x s).map (executeFixed (halfRange (c.width-1)))) := by
    funext s
    cases hs : x s with
    | none => rfl
    | some v => simpa using fixed_graph_bridge c hn hm v
  rw [fixedHistory, hx, pipeline_map]
  simp only [evalFixed, ite_eq_right hn, staged_contract]
  rfl

theorem float_history_bridge (c : Config) (hn : c.lanes ≠ 0) (hm : c.mode ≠ .fixed)
    (x : History (Frame Float.Value c.lanes)) (t : Nat) :
    floatHistory c x t = evalFloat c x t := by
  have hx : (fun s => (x s).bind (executeFloatGraph c)) =
      (fun s => (x s).map (executeFloat (floatFormat c))) := by
    funext s
    cases hs : x s with
    | none => rfl
    | some v => simpa using float_graph_bridge c hn hm v
  rw [floatHistory, hx, pipeline_map]
  simp only [evalFloat, ite_eq_right hn, staged_contract, Nat.add_zero]
  rfl

/-- Interpret the optional misc path only when all three source-named nodes
and both of their actual incoming connections are present. The generic delay
has the initializer's full data-path latency. It preserves payloads verbatim. -/
def miscDrawingHistory (c : Config) (g : Drawing) (x : History α) (t : Nat) : Option α :=
  if "misci" ∈ g.vertices ∧ "dmisc" ∈ g.vertices ∧ "misco" ∈ g.vertices then do
    let intoDelay ← incoming g.edges "dmisc/1"
    let intoOutput ← incoming g.edges "misco/1"
    if intoDelay = "misci/1" ∧ intoOutput = "dmisc/1" then
      pipeline (latency c) x t
    else none
  else none

def miscHistory (c : Config) (x : History α) (t : Nat) : Option α :=
  miscDrawingHistory c (drawing c) x t

theorem misc_connections (c : Config) (hn : c.lanes ≠ 0) (hm : c.misc = true) :
    "misci" ∈ (drawing c).vertices ∧ "dmisc" ∈ (drawing c).vertices ∧
    "misco" ∈ (drawing c).vertices ∧
    incoming (drawing c).edges "dmisc/1" = some "misci/1" ∧
    incoming (drawing c).edges "misco/1" = some "dmisc/1" := by
  cases hmode : c.mode <;>
    simp [drawing, nodes, commonNodes, wires, commonWires, arithmeticName, incoming, hn, hm, hmode]

theorem misc_history_bridge (c : Config) (x : History α) (t : Nat) :
    miscHistory c x t = sideband c x t := by
  by_cases hn : c.lanes = 0
  · simp [miscHistory, miscDrawingHistory, drawing, nodes, sideband, hn]
  · cases hm : c.misc <;> cases hmode : c.mode <;>
      simp [miscHistory, miscDrawingHistory, drawing, nodes, commonNodes, wires,
        commonWires, arithmeticName, incoming, sideband, hn, hm, hmode]

theorem missing_sideband_wire_rejected (c : Config) (g : Drawing)
    (x : History α) (t : Nat) (h : incoming g.edges "dmisc/1" = none) :
    miscDrawingHistory c g x t = none := by
  by_cases hv : "misci" ∈ g.vertices ∧ "dmisc" ∈ g.vertices ∧ "misco" ∈ g.vertices <;>
    simp [miscDrawingHistory, hv, h]

end Casper.Blocks.HilbertFamily.Graph

/-! Fresh mask instantiations and their recursively generated contents.
Settings use evaluated lane vectors. Coordinates and autorouting are omitted. -/
namespace Casper.Blocks.HilbertFamily.Drawing

abbrev Settings := List (String × String)
abbrev Edge := String × String

inductive Block where
  | make (name source : String) (settings : Settings) (children : List Block) (edges : List Edge)

structure Net where
  parts : List Block
  edges : List Edge

def nameOf : Block → String
  | .make name _ _ _ _ => name

def leaf (name source : String) (ps : Settings) : Block := .make name source ps [] []

def inside (name source : String) (ps : Settings) (g : Net) : Block :=
  .make name source ps g.parts g.edges

def port (input : Bool) (name : String) (p : Nat) : Block :=
  leaf name (if input then "built-in/Inport" else "built-in/Outport") [("Port",toString p)]

def reinterpret (name : String) (signed : Bool) (bp : Int) : Block :=
  leaf name "xbsIndex_r4/Reinterpret" [("force_arith_type","on"),
    ("arith_type",if signed then "Signed  (2's comp)" else "Unsigned"),
    ("force_bin_pt","on"),("bin_pt",toString bp)]

def pin (name : String) (p : Nat) : String := name ++ "/" ++ toString p

def createLane (n i : Nat) : Net :=
  let p := i+1
  let src := "in" ++ toString p
  let dst := "reinterpret" ++ toString p
  ⟨[port true src p, reinterpret dst false 0],
   [(pin src 1, pin dst 1), (pin dst 1, if n > 1 then pin "concatenate" p else "bus_out/1")]⟩

def combine (base : Net) (lanes : List Net) : Net :=
  ⟨base.parts ++ lanes.flatMap Net.parts, base.edges ++ lanes.flatMap Net.edges⟩

def createBus (name : String) (n : Nat) : Block :=
  let concat := leaf "concatenate" "xbsIndex_r4/Concat" [("num_inputs",toString n)]
  let base := Net.mk ([port false "bus_out" 1] ++ if n > 1 then [concat] else [])
    (if n > 1 then [("concatenate/1","bus_out/1")] else [])
  inside name "casper_library_flow_control/bus_create" [("inputNum",toString n)]
    (combine base ((List.range n).map (createLane n)))

def expandLane (n w : Nat) (bp : Int) (signed : Bool) (i : Nat) : Net :=
  let k := n-i
  let s := "slice" ++ toString k
  let r := "reinterpret" ++ toString k
  let dst := (if k = n then "msb_" else "") ++ (if k = 1 then "lsb_" else "") ++ "out" ++ toString k
  ⟨[leaf s "xbsIndex_r4/Slice" [("boolean_output","off"),("nbits",toString w),
      ("bit1",toString (-(i*w : Nat) : Int))], reinterpret r signed bp, port false dst (i+1)],
    [("bus_in/1",pin s 1),(pin s 1,pin r 1),(pin r 1,pin dst 1)]⟩

def expandBus (name : String) (n w : Nat) (bp : Int) (signed arbitrary : Bool) : Block :=
  let count := if arbitrary then n else 1
  inside name "casper_library_flow_control/bus_expand"
    [("mode",if arbitrary then "divisions of arbitrary size" else "divisions of equal size"),
     ("outputNum",toString n), ("outputWidth",toString (List.replicate count w)),
     ("outputBinaryPt",toString (List.replicate count bp)),
     ("outputArithmeticType",toString (List.replicate count (if signed then 1 else 0))),
     ("show_format",if signed then "on" else "off"), ("outputToWorkspace","off"),
     ("variablePrefix",if signed then "" else "out"), ("outputToModelAsWell","on")]
    (combine ⟨[port true "bus_in" 1],[]⟩ ((List.range n).map (expandLane n w bp signed)))

def permutation (n : Nat) (group : Bool) : List Nat :=
  if group then (List.range n).map (fun i => 2*i) ++ (List.range n).map (fun i => 2*i+1)
  else (List.range n).flatMap fun i => [i,n+i]

def munge (name : String) (n w : Nat) (group : Bool) : Block :=
  let order := permutation n group
  inside name "casper_library_flow_control/munge"
    [("divisions",toString (2*n)),("div_size",toString (List.replicate (2*n) w)),
     ("order",toString order),("arith_type_out","Unsigned"),("bin_pt_out","0")]
    ⟨[port true "din" 1, reinterpret "reinterpret_out" false 0, port false "dout" 1,
      reinterpret "reinterpret" false 0, expandBus "split" (2*n) w 0 false true,
      createBus "join" (2*n)],
     [("reinterpret_out/1","dout/1"),("din/1","reinterpret/1"),("reinterpret/1","split/1"),
      ("join/1","reinterpret_out/1")] ++
      order.zipIdx.map (fun v => (pin "split" (v.1+1), pin "join" (v.2+1)))⟩

def ri (name : String) : Block :=
  inside name "casper_library_misc/ri_to_c" []
    ⟨[port true "re" 1,port true "im" 2,leaf "concat" "xbsIndex_r4/Concat" [("num_inputs","2")],
      reinterpret "force_im" false 0,reinterpret "force_re" false 0,port false "c" 1],
     [("re/1","force_re/1"),("im/1","force_im/1"),("force_re/1","concat/1"),
      ("force_im/1","concat/2"),("concat/1","c/1")]⟩

def addLane (c : Config) (sub : Bool) (i : Nat) : Net :=
  let name := "addsub" ++ toString (i+1)
  ⟨[leaf name "xbsIndex_r4/AddSub"
      [("mode",if sub then "Subtraction" else "Addition"),("latency",toString c.addLatency),
       ("en","off"),("precision","User defined"),("n_bits",toString (c.width+1)),
       ("bin_pt",toString c.binaryPoint),("arith_type","Signed"),("quantization","Truncate"),
       ("overflow","Wrap"),("pipelined","on"),("use_behavioral_HDL","off"),("hw_selection","Fabric")]],
   [(pin "a_debus" (i+1),pin name 1),(pin "b_debus" (i+1),pin name 2),
    (pin name 1,pin "op_bussify" (i+1))]⟩

def fixedAdd (c : Config) (custom : Bool) (name : String) (sub : Bool) : Block :=
  let w := toString (List.replicate c.lanes c.width)
  let b := toString c.binaryPoint
  inside name "casper_library_bus/bus_addsub"
    [("opmode",if sub then "1" else "0"),("n_bits_a",w),("bin_pt_a",b),("type_a","1"),
     ("n_bits_b",w),("bin_pt_b",b),("type_b","1"),("floating_point","off"),
     ("float_type",if custom then "custom" else "single"),("exp_width",toString c.expWidth),
     ("frac_width",toString c.precision),("n_bits_out",toString (List.replicate c.lanes (c.width+1))),
     ("bin_pt_out",b),("type_out","1"),("cmplx","off"),("misc","off"),
     ("csp_latency",toString c.addLatency),("quantization","0"),("overflow","0"),
     ("async","off"),("pipeline_en","off"),("pipeline_latency","0"),("add_implementation","fabric core")]
    (combine ⟨[port true "a" 1,port true "b" 2,
       expandBus "a_debus" c.lanes c.width c.binaryPoint true true,
       expandBus "b_debus" c.lanes c.width c.binaryPoint true true,
       createBus "op_bussify" c.lanes,port false "dout" 1],
      [("a/1","a_debus/1"),("b/1","b_debus/1"),("op_bussify/1","dout/1")]⟩
      ((List.range c.lanes).map (addLane c sub)))

def postLane (c : Config) (convert : Bool) (i : Nat) : Net :=
  let name := (if convert then "conv_xbs" else "scale") ++ toString (i+1)
  let op := if convert then leaf name "xbsIndex_r4/Convert"
     [("arith_type","Signed  (2's comp)"),("n_bits",toString c.width),
      ("bin_pt",toString c.binaryPoint),("latency",toString c.convLatency),
      ("overflow","Saturate"),("quantization","Round  (unbiased: Even Values)"),("pipeline","on")]
    else leaf name "xbsIndex_r4/Scale" [("scale_factor","-1")]
  ⟨[op],[(pin "debus" (i+1),pin name 1),(pin name 1,pin "bussify" (i+1))]⟩

def post (c : Config) (convert : Bool) : Block :=
  let n := 4*c.lanes
  let name := if convert then "bus_convert" else "bus_scale"
  let b := if convert then c.binaryPoint+1 else c.binaryPoint
  let ps := [("n_bits_in",toString (List.replicate n (c.width+1))),("bin_pt_in",toString b),
    ("type_in","1"),("cmplx","off"),("misc","off")]
  inside name ("casper_library_bus/" ++ name)
    (ps ++ if convert then [("n_bits_out",toString c.width),("bin_pt_out",toString c.binaryPoint),
      ("type_out","1"),("quantization","2"),("overflow","1"),("of","off"),
      ("csp_latency",toString c.convLatency)] else [("scale_factor","-1")])
    (combine ⟨[port true "din" 1,expandBus "debus" n (c.width+1) b true true,
      createBus "bussify" n,port false "dout" 1],[("din/1","debus/1"),("bussify/1","dout/1")]⟩
      ((List.range n).map (postLane c convert)))

/- Exact source equations for the represented operations and all ordered parameters. -/
theorem leaf_equation (name source : String) (ps : Settings) :
    leaf name source ps = (.make name source ps [] []) := rfl

theorem inside_equation (name source : String) (ps : Settings) (g : Net) :
    inside name source ps g = (.make name source ps g.parts g.edges) := rfl

theorem port_equation (input : Bool) (name : String) (p : Nat) :
    port input name p = (leaf name (if input then "built-in/Inport" else "built-in/Outport") [("Port",toString p)]) := rfl

theorem reinterpret_equation (name : String) (signed : Bool) (bp : Int) :
    reinterpret name signed bp = (
      leaf name "xbsIndex_r4/Reinterpret" [("force_arith_type","on"),
        ("arith_type",if signed then "Signed  (2's comp)" else "Unsigned"),
        ("force_bin_pt","on"),("bin_pt",toString bp)]) := rfl

theorem pin_equation (name : String) (p : Nat) :
    pin name p = (name ++ "/" ++ toString p) := rfl

theorem createLane_equation (n i : Nat) :
    createLane n i = (
      let p := i+1
      let src := "in" ++ toString p
      let dst := "reinterpret" ++ toString p
      ⟨[port true src p, reinterpret dst false 0],
       [(pin src 1, pin dst 1), (pin dst 1, if n > 1 then pin "concatenate" p else "bus_out/1")]⟩) := rfl

theorem combine_equation (base : Net) (lanes : List Net) :
    combine base lanes = (⟨base.parts ++ lanes.flatMap Net.parts, base.edges ++ lanes.flatMap Net.edges⟩) := rfl

theorem createBus_equation (name : String) (n : Nat) :
    createBus name n = (
      let concat := leaf "concatenate" "xbsIndex_r4/Concat" [("num_inputs",toString n)]
      let base := Net.mk ([port false "bus_out" 1] ++ if n > 1 then [concat] else [])
        (if n > 1 then [("concatenate/1","bus_out/1")] else [])
      inside name "casper_library_flow_control/bus_create" [("inputNum",toString n)]
        (combine base ((List.range n).map (createLane n)))) := rfl

theorem expandLane_equation (n w : Nat) (bp : Int) (signed : Bool) (i : Nat) :
    expandLane n w bp signed i = (
      let k := n-i
      let s := "slice" ++ toString k
      let r := "reinterpret" ++ toString k
      let dst := (if k = n then "msb_" else "") ++ (if k = 1 then "lsb_" else "") ++ "out" ++ toString k
      ⟨[leaf s "xbsIndex_r4/Slice" [("boolean_output","off"),("nbits",toString w),
          ("bit1",toString (-(i*w : Nat) : Int))], reinterpret r signed bp, port false dst (i+1)],
        [("bus_in/1",pin s 1),(pin s 1,pin r 1),(pin r 1,pin dst 1)]⟩) := rfl

theorem expandBus_equation (name : String) (n w : Nat) (bp : Int) (signed arbitrary : Bool) :
    expandBus name n w bp signed arbitrary = (
      let count := if arbitrary then n else 1
      inside name "casper_library_flow_control/bus_expand"
        [("mode",if arbitrary then "divisions of arbitrary size" else "divisions of equal size"),
         ("outputNum",toString n), ("outputWidth",toString (List.replicate count w)),
         ("outputBinaryPt",toString (List.replicate count bp)),
         ("outputArithmeticType",toString (List.replicate count (if signed then 1 else 0))),
         ("show_format",if signed then "on" else "off"), ("outputToWorkspace","off"),
         ("variablePrefix",if signed then "" else "out"), ("outputToModelAsWell","on")]
        (combine ⟨[port true "bus_in" 1],[]⟩ ((List.range n).map (expandLane n w bp signed)))) := rfl

theorem permutation_equation (n : Nat) (group : Bool) :
    permutation n group = (
      if group then (List.range n).map (fun i => 2*i) ++ (List.range n).map (fun i => 2*i+1)
      else (List.range n).flatMap fun i => [i,n+i]) := rfl

theorem munge_equation (name : String) (n w : Nat) (group : Bool) :
    munge name n w group = (
      let order := permutation n group
      inside name "casper_library_flow_control/munge"
        [("divisions",toString (2*n)),("div_size",toString (List.replicate (2*n) w)),
         ("order",toString order),("arith_type_out","Unsigned"),("bin_pt_out","0")]
        ⟨[port true "din" 1, reinterpret "reinterpret_out" false 0, port false "dout" 1,
          reinterpret "reinterpret" false 0, expandBus "split" (2*n) w 0 false true,
          createBus "join" (2*n)],
         [("reinterpret_out/1","dout/1"),("din/1","reinterpret/1"),("reinterpret/1","split/1"),
          ("join/1","reinterpret_out/1")] ++
          order.zipIdx.map (fun v => (pin "split" (v.1+1), pin "join" (v.2+1)))⟩) := rfl

theorem ri_equation (name : String) :
    ri name = (
      inside name "casper_library_misc/ri_to_c" []
        ⟨[port true "re" 1,port true "im" 2,leaf "concat" "xbsIndex_r4/Concat" [("num_inputs","2")],
          reinterpret "force_im" false 0,reinterpret "force_re" false 0,port false "c" 1],
         [("re/1","force_re/1"),("im/1","force_im/1"),("force_re/1","concat/1"),
          ("force_im/1","concat/2"),("concat/1","c/1")]⟩) := rfl

theorem addLane_equation (c : Config) (sub : Bool) (i : Nat) :
    addLane c sub i = (
      let name := "addsub" ++ toString (i+1)
      ⟨[leaf name "xbsIndex_r4/AddSub"
          [("mode",if sub then "Subtraction" else "Addition"),("latency",toString c.addLatency),
           ("en","off"),("precision","User defined"),("n_bits",toString (c.width+1)),
           ("bin_pt",toString c.binaryPoint),("arith_type","Signed"),("quantization","Truncate"),
           ("overflow","Wrap"),("pipelined","on"),("use_behavioral_HDL","off"),("hw_selection","Fabric")]],
       [(pin "a_debus" (i+1),pin name 1),(pin "b_debus" (i+1),pin name 2),
        (pin name 1,pin "op_bussify" (i+1))]⟩) := rfl

theorem fixedAdd_equation (c : Config) (custom : Bool) (name : String) (sub : Bool) :
    fixedAdd c custom name sub = (
      let w := toString (List.replicate c.lanes c.width)
      let b := toString c.binaryPoint
      inside name "casper_library_bus/bus_addsub"
        [("opmode",if sub then "1" else "0"),("n_bits_a",w),("bin_pt_a",b),("type_a","1"),
         ("n_bits_b",w),("bin_pt_b",b),("type_b","1"),("floating_point","off"),
         ("float_type",if custom then "custom" else "single"),("exp_width",toString c.expWidth),
         ("frac_width",toString c.precision),("n_bits_out",toString (List.replicate c.lanes (c.width+1))),
         ("bin_pt_out",b),("type_out","1"),("cmplx","off"),("misc","off"),
         ("csp_latency",toString c.addLatency),("quantization","0"),("overflow","0"),
         ("async","off"),("pipeline_en","off"),("pipeline_latency","0"),("add_implementation","fabric core")]
        (combine ⟨[port true "a" 1,port true "b" 2,
           expandBus "a_debus" c.lanes c.width c.binaryPoint true true,
           expandBus "b_debus" c.lanes c.width c.binaryPoint true true,
           createBus "op_bussify" c.lanes,port false "dout" 1],
          [("a/1","a_debus/1"),("b/1","b_debus/1"),("op_bussify/1","dout/1")]⟩
          ((List.range c.lanes).map (addLane c sub)))) := rfl

theorem postLane_equation (c : Config) (convert : Bool) (i : Nat) :
    postLane c convert i = (
      let name := (if convert then "conv_xbs" else "scale") ++ toString (i+1)
      let op := if convert then leaf name "xbsIndex_r4/Convert"
         [("arith_type","Signed  (2's comp)"),("n_bits",toString c.width),
          ("bin_pt",toString c.binaryPoint),("latency",toString c.convLatency),
          ("overflow","Saturate"),("quantization","Round  (unbiased: Even Values)"),("pipeline","on")]
        else leaf name "xbsIndex_r4/Scale" [("scale_factor","-1")]
      ⟨[op],[(pin "debus" (i+1),pin name 1),(pin name 1,pin "bussify" (i+1))]⟩) := rfl

theorem post_equation (c : Config) (convert : Bool) :
    post c convert = (
      let n := 4*c.lanes
      let name := if convert then "bus_convert" else "bus_scale"
      let b := if convert then c.binaryPoint+1 else c.binaryPoint
      let ps := [("n_bits_in",toString (List.replicate n (c.width+1))),("bin_pt_in",toString b),
        ("type_in","1"),("cmplx","off"),("misc","off")]
      inside name ("casper_library_bus/" ++ name)
        (ps ++ if convert then [("n_bits_out",toString c.width),("bin_pt_out",toString c.binaryPoint),
          ("type_out","1"),("quantization","2"),("overflow","1"),("of","off"),
          ("csp_latency",toString c.convLatency)] else [("scale_factor","-1")])
        (combine ⟨[port true "din" 1,expandBus "debus" n (c.width+1) b true true,
          createBus "bussify" n,port false "dout" 1],[("din/1","debus/1"),("bussify/1","dout/1")]⟩
          ((List.range n).map (postLane c convert)))) := rfl

end Casper.Blocks.HilbertFamily.Drawing
