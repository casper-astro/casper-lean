import CasperLean.Blocks.SnapAdcConfig

/-!
# SNAP ADC represented simulation graph

The initial API models the direct gateway component. The fixed API below
models both source branches, including every repaired twelve-bit node. Its
recursive interpreter follows the two source wires. Interpreter fuel counts
graph nodes, not clock cycles. Gateways carry input-event identities through
the conversion so lane or clock mistakes cannot be hidden by equal values.
-/

namespace Casper.Blocks.SnapAdc

abbrev Lane := Fin 12
abbrev InputFrame := Lane → Option Sample
abbrev InputHistory := Nat → InputFrame

structure ResolvedGateway where
  quantization : QuantMode
  overflow : OverflowMode
  deriving DecidableEq

abbrev GatewayModes := Lane → ResolvedGateway

def savedGatewayModes : GatewayModes := fun _ => ⟨.roundInf, .saturate⟩

def setting (p : Parameters) (m : GatewayModes) (l : Lane) : GatewaySetting :=
  ⟨selectedWidth p.resolution, (m l).quantization, (m l).overflow⟩

def chipIndex (l : Lane) : Nat := l.val / 4
def channelIndex (l : Lane) : Nat := l.val % 4 + 1
def portNumber (l : Lane) : Nat := l.val + 1

def chipName (l : Lane) : String :=
  if l.val < 4 then "a" else if l.val < 8 then "b" else "c"

def outputName (l : Lane) : String := chipName l ++ toString (channelIndex l)
def inputName (l : Lane) : String := outputName l ++ "_sim"
def gatewayName (resolvedPrefix : String) (l : Lane) : String :=
  resolvedPrefix ++ "_" ++ outputName l

inductive Node where
  | input (lane : Lane)
  | gateway (lane : Lane)
  | output (lane : Lane)
  deriving DecidableEq

def nodeName (resolvedPrefix : String) : Node → String
  | .input l => inputName l
  | .gateway l => gatewayName resolvedPrefix l
  | .output l => outputName l

def sourceDriver : Node → Option Node
  | .input _ => none
  | .gateway l => some (.input l)
  | .output l => some (.gateway l)

def nodeRank : Node → Nat
  | .input _ => 0
  | .gateway _ => 1
  | .output _ => 2

def inputPorts : List (String × Nat) :=
  (List.finRange 12).map (fun l => (inputName l, portNumber l))

def outputPorts : List (String × Nat) :=
  (List.finRange 12).map (fun l => (outputName l, portNumber l))

def nodes : List Node :=
  (List.finRange 12).flatMap (fun l => [.input l, .gateway l, .output l])

def wires : List (Node × Node) :=
  (List.finRange 12).flatMap (fun l =>
    [(.input l, .gateway l), (.gateway l, .output l)])

structure Word where
  signedCode : Int
  rawBits : Nat
  nBits : Nat
  binPt : Nat
  deriving DecidableEq

structure Tagged (α : Type) where
  clock : Nat
  lane : Lane
  value : α
  deriving DecidableEq

def gatewayWord (g : GatewaySetting) (s : Sample) : Word :=
  ⟨convertCode g s, convertBits g s, g.width.bits, g.width.binPt⟩

def gatewayTransfer (g : GatewaySetting) (s : Tagged Sample) : Tagged Word :=
  ⟨s.clock, s.lane, gatewayWord g s.value⟩

inductive Cell where
  | analog (sample : Tagged Sample)
  | digital (word : Tagged Word)
  deriving DecidableEq

def applyGateway (g : GatewaySetting) : Option Cell → Option Cell
  | some (.analog s) => some (.digital (gatewayTransfer g s))
  | _ => none

/-- Recursive evaluation of the represented source graph. `fuel` is only an
evaluation bound; the physical modeled path is combinational. -/
def evalNode (p : Parameters) (m : GatewayModes) (i : InputHistory) (t : Nat) :
    Nat → Node → Option Cell
  | 0, _ => none
  | _ + 1, .input l => (i t l).map (fun s => .analog ⟨t, l, s⟩)
  | n + 1, .gateway l =>
      (sourceDriver (.gateway l)).bind (fun d =>
        applyGateway (setting p m l) (evalNode p m i t n d))
  | n + 1, .output l =>
      (sourceDriver (.output l)).bind (fun d => evalNode p m i t n d)

def asDigital : Option Cell → Option (Tagged Word)
  | some (.digital w) => some w
  | _ => none

def outputAt (p : Parameters) (m : GatewayModes) (i : InputHistory)
    (t : Nat) (l : Lane) : Option (Tagged Word) :=
  asDigital (evalNode p m i t 3 (.output l))

def run (p : Parameters) (m : GatewayModes) (i : InputHistory)
    (horizon : Nat) : List (Lane → Option (Tagged Word)) :=
  (List.range horizon).map (fun t => outputAt p m i t)

/-- There are no registers, reset, enable, or backpressure nodes in this graph. -/
abbrev CircuitState := Unit
def initialState : CircuitState := ()
def stateStep (_ : CircuitState) (_ : InputFrame) : CircuitState := ()
def stateAt (i : InputHistory) : Nat → CircuitState
  | 0 => initialState
  | t + 1 => stateStep (stateAt i t) (i t)

theorem source_wires (l : Lane) :
    sourceDriver (.gateway l) = some (.input l) ∧
    sourceDriver (.output l) = some (.gateway l) ∧
    sourceDriver (.input l) = none := ⟨rfl, rfl, rfl⟩

theorem source_acyclic (n d : Node) (h : sourceDriver n = some d) :
    nodeRank d < nodeRank n := by
  cases n with
  | input l => simp [sourceDriver] at h
  | gateway l => cases h; simp [nodeRank]
  | output l => cases h; simp [nodeRank]

theorem port_number_injective (a b : Lane) (h : portNumber a = portNumber b) :
    a = b := by
  apply Fin.ext
  simp [portNumber] at h
  exact h

theorem chip_channel_bijection (l : Lane) :
    chipIndex l < 3 ∧ 1 ≤ channelIndex l ∧ channelIndex l ≤ 4 ∧
    4 * chipIndex l + (channelIndex l - 1) = l.val := by
  have hl := l.isLt
  have he := Nat.mod_add_div l.val 4
  simp only [chipIndex, channelIndex]
  omega

theorem structural_counts :
    inputPorts.length = 12 ∧ outputPorts.length = 12 ∧
    nodes.length = 36 ∧ wires.length = 24 := by decide

theorem source_port_inventory :
    inputPorts = [("a1_sim",1),("a2_sim",2),("a3_sim",3),("a4_sim",4),
      ("b1_sim",5),("b2_sim",6),("b3_sim",7),("b4_sim",8),
      ("c1_sim",9),("c2_sim",10),("c3_sim",11),("c4_sim",12)] ∧
    outputPorts = [("a1",1),("a2",2),("a3",3),("a4",4),
      ("b1",5),("b2",6),("b3",7),("b4",8),
      ("c1",9),("c2",10),("c3",11),("c4",12)] := by decide

theorem outputAt_direct (p : Parameters) (m : GatewayModes) (i : InputHistory)
    (t : Nat) (l : Lane) :
    outputAt p m i t l =
      (i t l).map (fun s => ⟨t, l, gatewayWord (setting p m l) s⟩) := by
  cases h : i t l <;>
    simp [outputAt, evalNode, sourceDriver, applyGateway, asDigital,
      gatewayTransfer, h]

theorem sufficient_fuel (p : Parameters) (m : GatewayModes) (i : InputHistory)
    (t k : Nat) (l : Lane) :
    asDigital (evalNode p m i t (k + 3) (.output l)) = outputAt p m i t l := by
  cases h : i t l <;>
    simp [outputAt, evalNode, sourceDriver, applyGateway, asDigital, h]

theorem no_circuit_state (i : InputHistory) (t : Nat) : stateAt i t = () := by
  cases t <;> rfl

/-! ## Fixed initializer graph

The preceding three-node API is an arithmetic component used by the non-twelve
branch. The source-facing API below follows every node of the repaired graph.
The resolved double input boundary supplies an exact finite dyadic Sample;
no claim about a host floating-point parser is made by that boundary.
-/

def isTwelveResolution (p : Parameters) : Bool := decide (p.resolution = .finite 12)

inductive FixedNode where
  | input (lane : Lane)
  | simDouble (lane : Lane)
  | clip (lane : Lane)
  | gateway (lane : Lane)
  | convert (lane : Lane)
  | output (lane : Lane)
  deriving DecidableEq

def fixedLaneNodes (twelve : Bool) (l : Lane) : List FixedNode :=
  if twelve then [.input l, .simDouble l, .clip l, .gateway l, .convert l, .output l]
  else [.input l, .gateway l, .output l]

def fixedLaneWires (twelve : Bool) (l : Lane) : List (FixedNode × FixedNode) :=
  if twelve then [(.input l, .simDouble l), (.simDouble l, .clip l),
    (.clip l, .gateway l), (.gateway l, .convert l), (.convert l, .output l)]
  else [(.input l, .gateway l), (.gateway l, .output l)]

def fixedNodes (p : Parameters) : List FixedNode :=
  (List.finRange 12).flatMap (fun l => fixedLaneNodes (isTwelveResolution p) l)

def fixedWires (p : Parameters) : List (FixedNode × FixedNode) :=
  (List.finRange 12).flatMap (fun l => fixedLaneWires (isTwelveResolution p) l)

/-- Independent source obligation: every declared processing and public node. -/
def fixedNodesSpec (p : Parameters) : List FixedNode :=
  if p.resolution = .finite 12 then
    (List.finRange 12).flatMap fun l =>
      [.input l, .simDouble l, .clip l, .gateway l, .convert l, .output l]
  else (List.finRange 12).flatMap fun l => [.input l, .gateway l, .output l]

/-- Independent source obligation: every internal and public lane connection. -/
def fixedWiresSpec (p : Parameters) : List (FixedNode × FixedNode) :=
  if p.resolution = .finite 12 then
    (List.finRange 12).flatMap fun l =>
      [(.input l, .simDouble l), (.simDouble l, .clip l), (.clip l, .gateway l),
       (.gateway l, .convert l), (.convert l, .output l)]
  else (List.finRange 12).flatMap fun l =>
    [(.input l, .gateway l), (.gateway l, .output l)]

def fixedDriver (p : Parameters) : FixedNode → Option FixedNode
  | .input _ => none
  | .simDouble l => if isTwelveResolution p then some (.input l) else none
  | .clip l => if isTwelveResolution p then some (.simDouble l) else none
  | .gateway l => if isTwelveResolution p then some (.clip l) else some (.input l)
  | .convert l => if isTwelveResolution p then some (.gateway l) else none
  | .output l => if isTwelveResolution p then some (.convert l) else some (.gateway l)

def fixedRank : FixedNode → Nat
  | .input _ => 0
  | .simDouble _ => 1
  | .clip _ => 2
  | .gateway _ => 3
  | .convert _ => 4
  | .output _ => 5

/-- Complete graph identity, rather than an implication guarded by membership. -/
theorem fixed_graph_contract (p : Parameters) :
    fixedNodes p = fixedNodesSpec p ∧ fixedWires p = fixedWiresSpec p := by
  by_cases h : p.resolution = .finite 12 <;>
    simp [fixedNodes, fixedWires, fixedNodesSpec, fixedWiresSpec,
      fixedLaneNodes, fixedLaneWires, isTwelveResolution, h]

theorem fixed_structural_counts (p : Parameters) :
    (fixedNodes p).length = (if isTwelveResolution p then 72 else 36) ∧
    (fixedWires p).length = (if isTwelveResolution p then 60 else 24) := by
  cases h : isTwelveResolution p <;>
    simp only [fixedNodes, fixedWires, fixedLaneNodes, fixedLaneWires, h, ↓reduceIte] <;>
    decide

theorem fixed_driver_wire_equivalence (p : Parameters) (n d : FixedNode) :
    fixedDriver p n = some d ↔ (d, n) ∈ fixedWires p := by
  cases h : isTwelveResolution p <;> cases n <;> cases d <;>
    simp [fixedDriver, fixedWires, fixedLaneWires, h, List.mem_flatMap, eq_comm]

theorem fixed_graph_unique (p : Parameters) :
    (fixedNodes p).Nodup ∧ (fixedWires p).Nodup := by
  cases h : isTwelveResolution p <;>
    simp only [fixedNodes, fixedWires, fixedLaneNodes, fixedLaneWires, h, ↓reduceIte] <;>
    decide

theorem fixed_wire_endpoints (p : Parameters) (d n : FixedNode)
    (h : (d, n) ∈ fixedWires p) : d ∈ fixedNodes p ∧ n ∈ fixedNodes p := by
  cases hb : isTwelveResolution p <;> cases d <;> cases n <;>
    simp [fixedNodes, fixedWires, fixedLaneNodes, fixedLaneWires, hb, List.mem_flatMap] at *

theorem fixed_source_acyclic (p : Parameters) (n d : FixedNode)
    (h : fixedDriver p n = some d) : fixedRank d < fixedRank n := by
  cases hb : isTwelveResolution p <;>
    cases n <;> simp [fixedDriver, hb] at h <;> cases h <;> simp [fixedRank]

/-- Raw Q1.11 conversion before the signed storage fit. -/
def rawTwelveCode (q : QuantMode) (s : Sample) : Int :=
  quantizeDiv q (s.mantissa * 2048) (sampleDenominator s)

def rawTwelveWord (g : GatewaySetting) (s : Sample) : Word :=
  let z := fitCode .w16 g.overflow (rawTwelveCode g.quantization s)
  ⟨z, encodeBits .w16 z, 16, 11⟩

def convertTwelveWord (w : Word) : Word :=
  ⟨16 * w.signedCode, encodeBits .w16 (16 * w.signedCode), 16, 15⟩

def fixedGatewayWord (p : Parameters) (g : GatewaySetting) (s : Sample) : Word :=
  if isTwelveResolution p then rawTwelveWord g s else gatewayWord g s

def fixedWord (p : Parameters) (g : GatewaySetting) (s : Sample) : Word :=
  if isTwelveResolution p then
    ⟨twelveOutputCode g.quantization s, encodeBits .w16 (twelveOutputCode g.quantization s), 16, 15⟩
  else gatewayWord g s

theorem clipped_gateway_in_storage_range (q : QuantMode) (s : Sample) :
    Width.w16.lower ≤ rawTwelveCode q (clipTwelve s) ∧
    rawTwelveCode q (clipTwelve s) ≤ Width.w16.upper := by
  have h := twelve_gateway_bounds q s
  change -32768 ≤ twelveGatewayCode q s ∧ twelveGatewayCode q s ≤ 32767
  omega

theorem clipped_gateway_fit_identity (q : QuantMode) (o : OverflowMode) (s : Sample) :
    fitCode .w16 o (rawTwelveCode q (clipTwelve s)) = twelveGatewayCode q s := by
  exact fitCode_identity .w16 o _ (clipped_gateway_in_storage_range q s).1
    (clipped_gateway_in_storage_range q s).2

theorem twelve_pipeline_word (g : GatewaySetting) (s : Sample) :
    convertTwelveWord (rawTwelveWord g (clipTwelve s)) =
      ⟨twelveOutputCode g.quantization s, encodeBits .w16 (twelveOutputCode g.quantization s), 16, 15⟩ := by
  simp [convertTwelveWord, rawTwelveWord, clipped_gateway_fit_identity, twelveOutputCode]

def applyClip : Option Cell → Option Cell
  | some (.analog s) => some (.analog ⟨s.clock, s.lane, clipTwelve s.value⟩)
  | _ => none

def applyFixedGateway (p : Parameters) (g : GatewaySetting) : Option Cell → Option Cell
  | some (.analog s) => some (.digital ⟨s.clock, s.lane, fixedGatewayWord p g s.value⟩)
  | _ => none

def applyTwelveConvert : Option Cell → Option Cell
  | some (.digital w) => some (.digital ⟨w.clock, w.lane, convertTwelveWord w.value⟩)
  | _ => none

/-- Source-shaped evaluation, including explicit double, clip and Convert nodes.
The double node is identity on resolved finite dyadic inputs. -/
def evalFixedNode (p : Parameters) (m : GatewayModes) (i : InputHistory) (t : Nat) :
    Nat → FixedNode → Option Cell
  | 0, _ => none
  | _ + 1, .input l => (i t l).map (fun s => .analog ⟨t, l, s⟩)
  | n + 1, .simDouble l =>
      (fixedDriver p (.simDouble l)).bind (fun d => evalFixedNode p m i t n d)
  | n + 1, .clip l =>
      (fixedDriver p (.clip l)).bind (fun d => applyClip (evalFixedNode p m i t n d))
  | n + 1, .gateway l =>
      (fixedDriver p (.gateway l)).bind (fun d =>
        applyFixedGateway p (setting p m l) (evalFixedNode p m i t n d))
  | n + 1, .convert l =>
      (fixedDriver p (.convert l)).bind (fun d => applyTwelveConvert (evalFixedNode p m i t n d))
  | n + 1, .output l =>
      (fixedDriver p (.output l)).bind (fun d => evalFixedNode p m i t n d)

def fixedOutputAt (p : Parameters) (m : GatewayModes) (i : InputHistory)
    (t : Nat) (l : Lane) : Option (Tagged Word) :=
  asDigital (evalFixedNode p m i t 6 (.output l))

def fixedRun (p : Parameters) (m : GatewayModes) (i : InputHistory)
    (horizon : Nat) : List (Lane → Option (Tagged Word)) :=
  (List.range horizon).map (fun t => fixedOutputAt p m i t)

theorem fixed_output_direct (p : Parameters) (m : GatewayModes) (i : InputHistory)
    (t : Nat) (l : Lane) :
    fixedOutputAt p m i t l = (i t l).map (fun s => ⟨t, l, fixedWord p (setting p m l) s⟩) := by
  cases hb : isTwelveResolution p <;> cases hi : i t l <;>
    simp [fixedOutputAt, evalFixedNode, fixedDriver, hb, hi, asDigital, applyClip,
      applyFixedGateway, applyTwelveConvert, fixedGatewayWord, fixedWord, twelve_pipeline_word]

theorem fixed_sufficient_fuel (p : Parameters) (m : GatewayModes) (i : InputHistory)
    (t k : Nat) (l : Lane) :
    asDigital (evalFixedNode p m i t (k + 6) (.output l)) = fixedOutputAt p m i t l := by
  cases hb : isTwelveResolution p <;> cases hi : i t l <;>
    simp [fixedOutputAt, evalFixedNode, fixedDriver, hb, hi, asDigital, applyClip,
      applyFixedGateway, applyTwelveConvert, fixedGatewayWord]

end Casper.Blocks.SnapAdc
