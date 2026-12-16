import CasperLean.Blocks.BusConvertConfiguration
import CasperLean.Blocks.ComplexConvertContract

/-!
# Source-shaped execution interpreter and netlist graph for `bus_convert` (`6989d899`)

Every converter lane executes `laneConversion` honoring live `type_out` (`true` = signed,
`false` = unsigned). The overflow flag pipeline models the exact register placement of both
`6989d899` detectors:
* `convert_of` rounding branch (`type_out = 1`, `shift < 0`, `q ≠ Truncate`, `wb_lost > 0`):
  `c.latency` registers reside on the `rounded` Convert block before combinational
  `high_bits → signed_high → too_high/too_low → overflow (latency = 0)`.
* `convert_of` non-rounding / `shift ≥ bit_width_o` branch and `unsigned_overflow` (`type_out = 0`):
  `c.latency` registers reside on the final `overflow` OR / `nonzero` Relational block.
* `convert_of` with `wb_lost ≤ 0` or `of = false`: constant `false` (`never`), zero registers.
-/

namespace Casper.BusConvertFamily

abbrev RegisterBank (α : Type) (latency : Nat) := Fin latency → α
abbrev registerInitial := @Casper.ComplexConvert.laneInitial
abbrev registerNext := @Casper.ComplexConvert.laneNext
abbrev registerRead := @Casper.ComplexConvert.laneRead
abbrev registerStateAt := @Casper.ComplexConvert.laneStateAt
abbrev registerOutput := @Casper.ComplexConvert.laneOutput

structure BusType where
  width : Nat
  miscWidth : Nat
  /-- The miscellaneous Delay preserves this tag without reinterpretation. -/
  miscArithmetic : InputArithmetic := .unsigned
  miscBinaryPoint : Int := 0
  deriving DecidableEq, Repr

abbrev BusWord (width : Nat) := Fin (2 ^ width)

def zeroBusWord (width : Nat) : BusWord width := ⟨0, Nat.two_pow_pos _⟩

structure Input (ty : BusType) where
  data : BusWord ty.width
  misc : BusWord ty.miscWidth
  deriving DecidableEq, Repr

abbrev LaneIndex (c : Configuration) := Fin c.lanes.length

def laneAt (c : Configuration) (i : LaneIndex c) : LaneConfig := c.lanes.get i

def inputWidth (c : Configuration) : Nat := (c.lanes.map (·.nIn)).sum

def outputWidth (c : Configuration) : Nat := (c.lanes.map (·.nOut)).sum

def inputOffset (c : Configuration) (i : LaneIndex c) : Nat :=
  ((c.lanes.take i.val).map (·.nIn)).sum

/-- The child slices are anchored at the actual incoming MSB. Wider buses
have an ignored low tail; a too-narrow interface is rejected by `generate`. -/
def sliceLane (c : Configuration) (ty : BusType) (i : LaneIndex c)
    (input : BusWord ty.width) : Nat :=
  (input.val / 2 ^ (ty.width - inputOffset c i - (laneAt c i).nIn)) %
    2 ^ (laneAt c i).nIn

structure Routing (c : Configuration) where
  converterInput : LaneIndex c → LaneIndex c
  dataJoinInput : LaneIndex c → LaneIndex c
  flagJoinInput : LaneIndex c → LaneIndex c

def sourceRouting (c : Configuration) : Routing c := ⟨id, id, id⟩

structure Circuit where
  configuration : Configuration
  inputType : BusType
  routing : Routing configuration

abbrev sourceCircuit (c : Configuration) (ty : BusType) : Circuit :=
  ⟨c, ty, sourceRouting c⟩

def generate (c : Configuration) (ty : BusType) : Option Circuit :=
  if Valid c ∧ inputWidth c ≤ ty.width then some (sourceCircuit c ty) else none

structure DataToken where
  value : Option Nat
  origin : Option Nat
  deriving DecidableEq, Repr

def initialData : DataToken := ⟨some 0, none⟩

structure MiscToken where
  value : Nat
  origin : Option Nat
  deriving DecidableEq, Repr

def initialMisc : MiscToken := ⟨0, none⟩

/-- Live per-lane conversion honoring `requestedTypeOut` (`CASPER-083` fix). -/
def convertedLane (g : Circuit) (i : LaneIndex g.configuration)
    (event : Nat) (input : Input g.inputType) : DataToken :=
  let lane := laneAt g.configuration i
  let bits := sliceLane g.configuration g.inputType (g.routing.converterInput i) input.data
  ⟨laneConversion lane.requestedTypeOut lane.quantization lane.overflow lane.nOut
      lane.bpIn lane.bpOut (inputInteger lane.inputArithmetic lane.nIn bits), some event⟩

/-- True when `convert_of_init.m` places `c.latency` registers on the `rounded` Convert block. -/
def flagUsesFirstStage (c : Configuration) (i : LaneIndex c) : Bool :=
  let l := laneAt c i
  c.of && l.requestedTypeOut && signedUsesRounding l.quantization l.nIn l.nOut l.bpIn l.bpOut

/-- True when the overflow flag path is live (not constant `never` / disabled). -/
def flagActive (c : Configuration) (i : LaneIndex c) : Bool :=
  let l := laneAt c i
  c.of && (if l.requestedTypeOut then
    decide (0 < signedWbLost l.quantization l.nIn l.nOut l.bpIn l.bpOut)
  else true)

def flagFirstLatency (c : Configuration) (i : LaneIndex c) : Nat :=
  if flagUsesFirstStage c i then c.latency else 0

def flagLastLatency (c : Configuration) (i : LaneIndex c) : Nat :=
  if flagActive c i && !flagUsesFirstStage c i then c.latency else 0

def miscLatency (c : Configuration) : Nat := if c.misc then c.latency else 0

/-- Pre-register stage word for the overflow detector:
for the `convert_of` rounding branch, the `rounded` Convert output word;
otherwise, the combinational flag encoded as `0`/`1`. -/
def flagInputWord (g : Circuit) (i : LaneIndex g.configuration)
    (input : Input g.inputType) : Nat :=
  let l := laneAt g.configuration i
  let bits := sliceLane g.configuration g.inputType (g.routing.converterInput i) input.data
  if flagUsesFirstStage g.configuration i then
    signedRoundedWord l.quantization l.nIn l.bpIn l.bpOut bits
  else if laneOverflowFlag l.requestedTypeOut l.inputArithmetic l.quantization
      l.nIn l.nOut l.bpIn l.bpOut bits then 1 else 0

/-- Combinational stage between `first` and `last` flag register banks:
for the `convert_of` rounding branch, `high_bits → signed_high → too_high/too_low → OR`;
otherwise, identity decode of the combinational flag bit. -/
def flagCombinationalEval (c : Configuration) (i : LaneIndex c) (stageWord : Nat) : Bool :=
  let l := laneAt c i
  if flagUsesFirstStage c i then
    let rw := signedRoundedWidth l.nIn l.bpIn l.bpOut
    let wbLost := signedWbLost l.quantization l.nIn l.nOut l.bpIn l.bpOut
    signedHighOverflow rw (wbLost.toNat + 1) stageWord
  else decide (stageWord ≠ 0)

structure FlagState (c : Configuration) (i : LaneIndex c) where
  first : RegisterBank Nat (flagFirstLatency c i)
  last : RegisterBank Bool (flagLastLatency c i)

def flagInitial (c : Configuration) (i : LaneIndex c) : FlagState c i :=
  ⟨registerInitial _ 0, registerInitial _ false⟩

def flagTransition (c : Configuration) (i : LaneIndex c) (state : FlagState c i)
    (inputWord : Nat) : FlagState c i × Bool :=
  let firstOut := registerRead (flagFirstLatency c i) state.first inputWord
  let gate := flagCombinationalEval c i firstOut
  let output := registerRead (flagLastLatency c i) state.last gate
  (⟨registerNext (flagFirstLatency c i) state.first inputWord,
     registerNext (flagLastLatency c i) state.last gate⟩,
   if flagActive c i then output else false)

structure State (c : Configuration) where
  data : LaneIndex c → RegisterBank DataToken c.latency
  flags : (i : LaneIndex c) → FlagState c i
  misc : RegisterBank MiscToken (miscLatency c)

def initialState (c : Configuration) : State c :=
  ⟨fun _ => registerInitial c.latency initialData,
   flagInitial c, registerInitial (miscLatency c) initialMisc⟩

structure Output (c : Configuration) where
  data : LaneIndex c → DataToken
  flags : LaneIndex c → Bool
  misc : Option MiscToken

def transition (g : Circuit) (state : State g.configuration) (time : Nat)
    (input : Input g.inputType) : State g.configuration × Output g.configuration :=
  let c := g.configuration
  let dataIn := fun i => convertedLane g i time input
  let dataOut := fun i => registerRead c.latency (state.data i) (dataIn i)
  let flagStep := fun i => flagTransition c i (state.flags i) (flagInputWord g i input)
  let miscIn : MiscToken := ⟨input.misc.val, some time⟩
  let miscOut := registerRead (miscLatency c) state.misc miscIn
  (⟨fun i => registerNext c.latency (state.data i) (dataIn i),
    fun i => (flagStep i).1,
    registerNext (miscLatency c) state.misc miscIn⟩,
   ⟨fun i => dataOut (g.routing.dataJoinInput i),
    fun i => (flagStep (g.routing.flagJoinInput i)).2,
    if c.misc then some miscOut else none⟩)

def stateAt (g : Circuit) (input : Nat → Input g.inputType) : Nat → State g.configuration
  | 0 => initialState g.configuration
  | t + 1 => (transition g (stateAt g input t) t (input t)).1

def outputAt (g : Circuit) (input : Nat → Input g.inputType) (t : Nat) : Output g.configuration :=
  (transition g (stateAt g input t) t (input t)).2

def gatherData (c : Configuration) (out : Output c) : Option (List (Nat × Nat)) :=
  gatherFields (List.ofFn (fun i : LaneIndex c =>
    ((laneAt c i).nOut, (out.data i).value)))

structure PublicOutput where
  dataWidth : Nat
  dataSigned : Bool
  dataBinaryPoint : Int
  data : Option Nat
  overflowWidth : Option Nat
  overflow : Option Nat
  miscWidth : Option Nat
  misc : Option Nat
  miscArithmetic : Option InputArithmetic
  miscBinaryPoint : Option Int
  overflowSigned : Option Bool
  overflowBinaryPoint : Option Int
  deriving DecidableEq, Repr

def publicOutput (c : Configuration) (ty : BusType) (out : Output c) : PublicOutput :=
  ⟨outputWidth c, false, 0, (gatherData c out).map packWords,
   if c.of then some c.lanes.length else none,
   if c.of then some (packWords (List.ofFn (fun i : LaneIndex c =>
      (1, if out.flags i then 1 else 0)))) else none,
   if c.misc then some ty.miscWidth else none,
   out.misc.map (·.value),
   if c.misc then some ty.miscArithmetic else none,
   if c.misc then some ty.miscBinaryPoint else none,
   if c.of then some false else none,
   if c.of then some 0 else none⟩

theorem public_misc_metadata (c : Configuration) (ty : BusType) (out : Output c) :
    (publicOutput c ty out).miscArithmetic =
      (if c.misc then some ty.miscArithmetic else none) ∧
    (publicOutput c ty out).miscBinaryPoint =
      (if c.misc then some ty.miscBinaryPoint else none) := ⟨rfl, rfl⟩

theorem public_overflow_metadata (c : Configuration) (ty : BusType) (out : Output c) :
    (publicOutput c ty out).overflowSigned = (if c.of then some false else none) ∧
    (publicOutput c ty out).overflowBinaryPoint = (if c.of then some 0 else none) :=
  ⟨rfl, rfl⟩

def runPrefix (g : Circuit) (input : Nat → Input g.inputType) (horizon : Nat) : List PublicOutput :=
  List.ofFn (fun i : Fin horizon => publicOutput g.configuration g.inputType (outputAt g input i.val))

/-! ### Complete `6989d899` block & wire netlist graph (§9.2) -/

/-- Exact child block nodes generated by `bus_convert_init.m` at `6989d899`,
distinguishing `conv_of<k>` (`of=on ∧ type_out=1`), `conv_xbs<k>` (`of=off ∨ type_out=0`),
and the `unsigned_overflow` subgraph (`_rounded`, `_high`, `_zero`, `_nonzero`). -/
inductive Node where
  | din | debus
  | convOf (lane : Nat)
  | convXbs (lane : Nat)
  | unsignedRounded (lane : Nat)
  | unsignedHigh (lane : Nat)
  | unsignedZero (lane : Nat)
  | unsignedNonzero (lane : Nat)
  | bussify | dout
  | overflowJoin | overflowOut
  | miscIn | miscDelay | miscOut
  deriving DecidableEq, Repr

structure Port where
  node : Node
  number : Nat
  deriving DecidableEq, Repr

def laneConverterNode (c : Configuration) (i : Nat) : Node :=
  match c.lanes[i]? with
  | some l => if c.of && l.requestedTypeOut then .convOf i else .convXbs i
  | none => .convXbs i

def laneUnsignedNeedsRound (l : LaneConfig) : Bool :=
  unsignedUsesRounding l.quantization l.bpIn l.bpOut

def laneUnsignedNeedsSlice (l : LaneConfig) : Bool :=
  decide (unsignedFirstHigh l.inputArithmetic l.quantization l.nIn l.nOut l.bpIn l.bpOut <
    (unsignedStageWidth l.quantization l.nIn l.bpIn l.bpOut : Int))

def sourceNodes (c : Configuration) : List Node :=
  [.din] ++
  (if c.misc then [.miscIn] else []) ++
  [.debus] ++
  (List.range c.lanes.length).flatMap (fun i =>
    match c.lanes[i]? with
    | some l =>
      if c.of && l.requestedTypeOut then [.convOf i]
      else if c.of && !l.requestedTypeOut then
        [.convXbs i] ++
        (if laneUnsignedNeedsRound l then [.unsignedRounded i] else []) ++
        (if laneUnsignedNeedsSlice l then [.unsignedHigh i, .unsignedZero i] else []) ++
        [.unsignedNonzero i]
      else [.convXbs i]
    | none => []) ++
  (if c.misc then [.miscDelay] else []) ++
  [.bussify] ++
  (if c.of then [.overflowJoin] else []) ++
  [.dout] ++
  (if c.of then [.overflowOut] else []) ++
  (if c.misc then [.miscOut] else [])

def laneUnsignedOverflowEdges (i : Nat) (l : LaneConfig) : List (Port × Port) :=
  let roundEdges :=
    if laneUnsignedNeedsRound l then [(⟨.debus, i + 1⟩, ⟨.unsignedRounded i, 1⟩)] else []
  let wordPort : Port :=
    if laneUnsignedNeedsRound l then ⟨.unsignedRounded i, 1⟩ else ⟨.debus, i + 1⟩
  let cmpEdges :=
    if laneUnsignedNeedsSlice l then
      [(wordPort, ⟨.unsignedHigh i, 1⟩),
       (⟨.unsignedHigh i, 1⟩, ⟨.unsignedNonzero i, 1⟩),
       (⟨.unsignedZero i, 1⟩, ⟨.unsignedNonzero i, 2⟩)]
    else
      [(wordPort, ⟨.unsignedNonzero i, 1⟩),
       (wordPort, ⟨.unsignedNonzero i, 2⟩)]
  roundEdges ++ cmpEdges ++ [(⟨.unsignedNonzero i, 1⟩, ⟨.overflowJoin, i + 1⟩)]

def sourceEdges (c : Configuration) : List (Port × Port) :=
  [(⟨.din, 1⟩, ⟨.debus, 1⟩), (⟨.bussify, 1⟩, ⟨.dout, 1⟩)] ++
  (List.range c.lanes.length).flatMap (fun i =>
    let conv := laneConverterNode c i
    [(⟨.debus, i + 1⟩, ⟨conv, 1⟩), (⟨conv, 1⟩, ⟨.bussify, i + 1⟩)] ++
    match c.lanes[i]? with
    | some l =>
      if c.of && l.requestedTypeOut then [(⟨.convOf i, 2⟩, ⟨.overflowJoin, i + 1⟩)]
      else if c.of && !l.requestedTypeOut then laneUnsignedOverflowEdges i l
      else []
    | none => []) ++
  (if c.of then [(⟨.overflowJoin, 1⟩, ⟨.overflowOut, 1⟩)] else []) ++
  (if c.misc then [(⟨.miscIn, 1⟩, ⟨.miscDelay, 1⟩),
                   (⟨.miscDelay, 1⟩, ⟨.miscOut, 1⟩)] else [])

def publicInputs (c : Configuration) : List (String × Nat) :=
  [("din", 1)] ++ if c.misc then [("misci", 2)] else []

def publicOutputs (c : Configuration) : List (String × Nat) :=
  [("dout", 1)] ++ (if c.of then [("overflow", 2)] else []) ++
    if c.misc then [("misco", if c.of then 3 else 2)] else []

end Casper.BusConvertFamily
