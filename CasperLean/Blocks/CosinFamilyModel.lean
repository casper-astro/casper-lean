import CasperLean.Blocks.CosinFamilyAddress
import CasperLean.Blocks.CosinFamilyNumerics
import CasperLean.Blocks.CosinFamilySourcePlan

/-!
Source-derived staged interpreter for the resolved `cosin` drawing. The memory
image is explicit finite input data at the MATLAB/vendor image boundary. Fixed
packing, address logic, conversion and inversion are computed internally.
This is a family-local represented-circuit interpreter, not `Netlist.run`.
-/

namespace Casper.Blocks.CosinFamily

def memoryWordWidth (c : Config) : Nat :=
  if c.format = .fixed then c.width else floatWordWidth (resolvedExpWidth c) (resolvedFracWidth c)

def outputWordWidth (c : Config) : Nat :=
  if c.format = .fixed then c.width else resolvedExpWidth c + resolvedFracWidth c

/-- Both packed columns, or the common RAM column. The unused column in RAM
mode carries no semantic obligation. No image-correctness proposition is assumed. -/
abbrev Images (c : Config) := Bool → Fin (lookupDepth c) → Fin (2 ^ memoryWordWidth c)

def thetaPort (c : Config) (lane : Bool) : Nat :=
  if lane && c.indepTheta then 2 else 1

def miscInputPort (c : Config) : Nat := if c.indepTheta then 3 else 2

def inputPorts (c : Config) : List Nat :=
  if c.tableBits = 0 then [] else
    [1] ++ (if c.indepTheta then [2] else []) ++
      (if c.misc then [miscInputPort c] else [])

def outputPorts (c : Config) : List Nat :=
  if c.tableBits = 0 then [] else
    [1] ++ (if c.hasSecond then [2] else []) ++ (if c.misc then [if c.hasSecond then 3 else 2] else [])

inductive InputValue (α : Type u) where
  | address (bits : Nat)
  | misc (value : α)

abbrev Inputs (α : Type u) := Nat → Nat → Option (InputValue α)

structure Tagged (β : Type u) where
  value : β
  origin : Option Nat
  deriving DecidableEq, Repr

structure DataOutput where
  bits : Nat
  width : Nat
  binaryPoint : Int
  format : Format
  dataPort : Nat
  signPort : Option Nat
  dataOrigin : Option Nat
  signOrigin : Option Nat
  deriving DecidableEq, Repr

inductive Output (α : Type u) where
  | data (word : DataOutput)
  | misc (sample : Tagged α)

def initialWord : Option (Tagged Nat) := some ⟨0, none⟩
def initialSign : Option (Tagged Bool) := some ⟨false, none⟩

/-- A bank of initialized registers, defined by its clock transition. A missing
sample propagates; it is not a stall or a current-input gate. -/
def pipeline (initial : β) (input : Nat → β) : Nat → Nat → β
  | 0, t => input t
  | _ + 1, 0 => initial
  | d + 1, t + 1 => pipeline initial input d t

/-- Values of every represented register at the observation clock. -/
def registers (initial : β) (input : Nat → β) (depth time : Nat) : List β :=
  (List.range depth).map (fun k => pipeline initial input (k + 1) time)

/-- Independent random-access input-history specification. -/
def history (initial : β) (input : Nat → β) (latency time : Nat) : β :=
  if time < latency then initial else input (time - latency)

def addressAt (c : Config) (ins : Inputs α) (lane : Bool) (t : Nat) : Option Nat :=
  match ins (thetaPort c lane) t with
  | some (.address a) => if a < 2 ^ c.tableBits then some a else none
  | _ => none

def rawAddress (c : Config) (ins : Inputs α) (lane : Bool) (t : Nat) :
    Option (Tagged Nat) :=
  (addressAt c ins lane t).map (fun a => ⟨taggedAddress c lane a, some t⟩)

def rawSign (c : Config) (ins : Inputs α) (lane : Bool) (t : Nat) :
    Option (Tagged Bool) :=
  if difference c = 0 then initialSign else
    (addressAt c ins lane t).map (fun a => ⟨negateFlag c lane a, some t⟩)

def rawMisc (c : Config) (ins : Inputs α) (t : Nat) : Option (Tagged α) :=
  match ins (miscInputPort c) t with
  | some (.misc v) => some ⟨v, some t⟩
  | _ => none

def dataLane (c : Config) (lane : Bool) : Bool := if paired c then false else lane

def convertValue (c : Config) (bits : Nat) : Nat :=
  if c.format = .fixed then bits
  else convertFloat (resolvedExpWidth c) (resolvedFracWidth c)
    (resolvedExpWidth c) (resolvedFracWidth c) bits

def invertValue (c : Config) (negative : Bool) (bits : Nat) : Nat :=
  if negative then
    if c.format = .fixed then saturatingNegate c.width bits
    else floatNegate (resolvedExpWidth c) (resolvedFracWidth c) bits
  else bits

def makeOutput (c : Config) (lane : Bool) (bits : Nat)
    (dataOrigin signOrigin : Option Nat) : DataOutput :=
  { bits := bits, width := outputWordWidth c,
    binaryPoint := if c.format = .fixed then c.binaryPoint else 0,
    format := c.format, dataPort := thetaPort c (dataLane c lane),
    signPort := if difference c = 0 then none else some (thetaPort c lane),
    dataOrigin := dataOrigin, signOrigin := signOrigin }

def initialOutput (c : Config) (lane : Bool) : Option DataOutput :=
  some (makeOutput c lane 0 none none)

def combine (c : Config) (lane : Bool) (data : Option (Tagged Nat))
    (sign : Option (Tagged Bool)) : Option DataOutput := do
  let d ← data
  let s ← sign
  return makeOutput c lane (invertValue c s.value d.value) d.origin s.origin

/-- Split at bit 32 before serialization when an exact double is insufficient. -/
def storedWord (size word : Nat) : Nat :=
  if size ≤ 53 then word else packWords 32 (unpackHigh 32 word) (unpackLow 32 word)

theorem storedWord_exact (size word : Nat) : storedWord size word = word := by
  simp [storedWord, packWords_roundtrip]

def endpointWord (c : Config) (lane : Bool) : Nat :=
  let v := endpointValue (laneLookup c lane)
  if c.format = .fixed then quantizeFixed c.width c.binaryPoint ⟨v,1,by decide⟩
  else encodeDyadic (resolvedExpWidth c) (resolvedFracWidth c) (decide (v < 0)) v.natAbs 0

structure Drawing where
  config : Config
  plan : CircuitPlan
  nodes : List Node
  wires : List Wire
  inputPorts : List Nat
  outputPorts : List Nat
  rom : List Nat
  ram : List Nat
  second : List Nat
  deriving Repr

def generate (c : Config) (images : Images c) : Drawing :=
  if c.tableBits = 0 then ⟨c, sourcePlan c, [], [], [], [], [], [], []⟩ else
  { config := c, plan := sourcePlan c,
    nodes := (sourceGraph c).nodes, wires := (sourceGraph c).wires,
    inputPorts := (sourcePlan c).inputs, outputPorts := (sourcePlan c).outputs,
    rom := if paired c then List.ofFn (fun k : Fin (lookupDepth c) =>
      storedWord (2*c.width) (packWords c.width (images false k).val (images true k).val)) else [],
    ram := if paired c then [] else List.ofFn (fun k : Fin (lookupDepth c) =>
      storedWord (if c.format = .fixed then c.width else 0) (images false k).val),
    second := if !paired c && (derive c).packed && c.hasSecond then
      List.ofFn (fun k : Fin (lookupDepth c) =>
        storedWord (if c.format = .fixed then c.width else 0) (images true k).val) else [] }

/-- Per-lane tables and the physical high/low decoder. A dormant second lane
in a single-output configuration denotes a copy of lane zero internally. -/
def memoryRead (d : Drawing) (lane : Bool) (a : Tagged Nat) : Option (Tagged Nat) :=
  if a.value = lookupDepth d.config ∧ needsEndpoint d.config then
    some ⟨endpointWord d.config lane, a.origin⟩
  else if paired d.config then
    d.rom[a.value]?.map (fun bits =>
      ⟨if lane then unpackLow d.config.width bits else unpackHigh d.config.width bits, a.origin⟩)
  else
    (if d.plan.packed && d.config.hasSecond && lane then d.second else d.ram)[a.value]?.map
      (fun bits => ⟨bits,a.origin⟩)

def imageLane (c : Config) (lane : Bool) : Bool := (derive c).packed && c.hasSecond && lane

def imageRead (c : Config) (images : Images c) (lane : Bool)
    (a : Tagged Nat) : Option (Tagged Nat) :=
  if a.value = lookupDepth c ∧ needsEndpoint c then some ⟨endpointWord c lane,a.origin⟩
  else if h : a.value < lookupDepth c then
    some ⟨(images (imageLane c lane) ⟨a.value, h⟩).val, a.origin⟩
  else none

def addressSignal (c : Config) (ins : Inputs α) (lane : Bool) : Nat → Option (Tagged Nat) :=
  pipeline initialWord (rawAddress c ins lane) (addressLatency c)

def planDataLane (d : Drawing) (lane : Bool) : Bool :=
  if lane then d.plan.dataLane1 else d.plan.dataLane0

def planSignLane (d : Drawing) (lane : Bool) : Bool :=
  if lane then d.plan.signLane1 else d.plan.signLane0

def memorySignal (d : Drawing) (ins : Inputs α) (lane : Bool) : Nat → Option (Tagged Nat) :=
  pipeline initialWord
    (fun t => (pipeline initialWord (rawAddress d.config ins (planDataLane d lane))
      d.plan.addressDelay t).bind (memoryRead d lane)) d.plan.memoryDelay

def convertedSignal (d : Drawing) (ins : Inputs α) (lane : Bool) : Nat → Option (Tagged Nat) :=
  pipeline initialWord
    (fun t => (memorySignal d ins lane t).map
      (fun x => ⟨convertValue d.config x.value, x.origin⟩)) d.plan.conversionDelay

def signSignal (d : Drawing) (ins : Inputs α) (lane : Bool) : Nat → Option (Tagged Bool) :=
  pipeline initialSign
    (pipeline initialSign
      (pipeline initialSign (rawSign d.config ins (planSignLane d lane)) d.plan.addressDelay)
      d.plan.memoryDelay) d.plan.conversionDelay

def dataOutput (d : Drawing) (ins : Inputs α) (lane : Bool) (t : Nat) : Option DataOutput :=
  pipeline (initialOutput d.config lane)
    (fun s => combine d.config lane (convertedSignal d ins lane s)
      (signSignal d ins lane s)) d.plan.inversionDelay t

def miscOutput (d : Drawing) (ins : Inputs α) (initial : α) (t : Nat) : Option (Tagged α) :=
  pipeline (some ⟨initial, none⟩)
    (pipeline (some ⟨initial, none⟩)
      (pipeline (some ⟨initial, none⟩)
        (pipeline (some ⟨initial, none⟩) (rawMisc d.config ins) d.plan.addressDelay)
        d.plan.memoryDelay) d.plan.conversionDelay) d.plan.inversionDelay t

def outputAt (d : Drawing) (ins : Inputs α) (initial : α) (port t : Nat) : Option (Output α) :=
  if port ∈ d.outputPorts then
    if port = 1 then (dataOutput d ins false t).map Output.data
    else if port = 2 ∧ d.config.hasSecond then (dataOutput d ins true t).map Output.data
    else (miscOutput d ins initial t).map Output.misc
  else none

def run (d : Drawing) (ins : Inputs α) (initial : α) (horizon : Nat) :
    List (Nat × List (Option (Output α))) :=
  d.outputPorts.map (fun port =>
    (port, (List.range (horizon + 1)).map (fun t => outputAt d ins initial port t)))

def addressReference (c : Config) (ins : Inputs α) (lane : Bool) (t : Nat) : Option (Tagged Nat) :=
  (addressAt c ins lane t).map (fun a => ⟨taggedFormula c lane a, some t⟩)

def signReference (c : Config) (ins : Inputs α) (lane : Bool) (t : Nat) : Option (Tagged Bool) :=
  if difference c = 0 then initialSign else
    (addressAt c ins lane t).map (fun a => ⟨negateFormula c lane a, some t⟩)

/-- Direct coefficient/history specification. It reads the finite image function
and independently specified address/sign arithmetic; it never calls `generate`,
`memoryRead`, `pipeline`, `dataOutput`, or `run`. The separate stage boundaries
retain the ROM-of-zero-address startup rather than replacing it by one delay. -/
def dataSpec (c : Config) (images : Images c) (ins : Inputs α) (lane : Bool) (t : Nat) :
    Option DataOutput :=
  if t < finalLatency c then initialOutput c lane else
  let t1 := t - finalLatency c
  let data := if t1 < outputConvertLatency c then initialWord else
    let t2 := t1 - outputConvertLatency c
    let m := if t2 < c.bramLatency then initialWord else
      let t3 := t2 - c.bramLatency
      let a := if t3 < addressLatency c then initialWord else
        addressReference c ins (dataLane c lane) (t3 - addressLatency c)
      a.bind (imageRead c images lane)
    m.map (fun x => ⟨convertValue c x.value, x.origin⟩)
  let sign := if t1 < outputConvertLatency c then initialSign else
    let t2 := t1 - outputConvertLatency c
    if t2 < c.bramLatency then initialSign else
    let t3 := t2 - c.bramLatency
    if t3 < addressLatency c then initialSign else
      signReference c ins lane (t3 - addressLatency c)
  combine c lane data sign

def miscSpec (c : Config) (ins : Inputs α) (initial : α) (t : Nat) : Option (Tagged α) :=
  if t < totalLatency c then some ⟨initial, none⟩ else rawMisc c ins (t - totalLatency c)

def publicSpec (c : Config) (images : Images c) (ins : Inputs α) (initial : α)
    (port t : Nat) : Option (Output α) :=
  if c.tableBits = 0 then none else
  if port = 1 then (dataSpec c images ins false t).map Output.data
  else if port = 2 ∧ c.hasSecond then (dataSpec c images ins true t).map Output.data
  else if port = (if c.hasSecond then 3 else 2) ∧ c.misc then (miscSpec c ins initial t).map Output.misc
  else none

def specRun (c : Config) (images : Images c) (ins : Inputs α) (initial : α) (horizon : Nat) :
    List (Nat × List (Option (Output α))) :=
  (outputPorts c).map (fun port =>
    (port, (List.range (horizon + 1)).map (fun t => publicSpec c images ins initial port t)))

/-- Symbolic coefficient request: exact function, phase, grid and operation-order
boundary are retained independently of any MATLAB/vendor numerical evaluator. -/
structure CoefficientRequest where
  wave : Wave
  phaseNumerator : Int
  phaseDenominator : Nat
  fullBits : Nat
  index : Nat
  packedEvaluationOrder : Bool
  /-- Both gen_vals and lookup_expression evaluate wavepi at twice this turn. -/
  halfTurnsNumerator : Int
  halfTurnsDenominator : Nat
  deriving DecidableEq, Repr

def coefficientRequest (c : Config) (lane : Bool) (index : Nat) : CoefficientRequest :=
  { wave := if lane then (derive c).lookup1 else (derive c).lookup0,
    phaseNumerator := c.phaseNumerator, phaseDenominator := c.phaseDenominator,
    fullBits := (derive c).fullBits, index := index,
    packedEvaluationOrder := (derive c).packed,
    halfTurnsNumerator := 2 * (c.phaseNumerator * (2 ^ (derive c).fullBits : Int) +
      (index : Int) * c.phaseDenominator),
    halfTurnsDenominator := c.phaseDenominator * 2 ^ (derive c).fullBits }

/- Exact source equations for local constructors and their compositions. -/

theorem memoryWordWidth_equation (c : Config) :
    memoryWordWidth c = (show Nat from
      if c.format = .fixed then c.width else floatWordWidth (resolvedExpWidth c) (resolvedFracWidth c)) := rfl

theorem outputWordWidth_equation (c : Config) :
    outputWordWidth c = (show Nat from
      if c.format = .fixed then c.width else resolvedExpWidth c + resolvedFracWidth c) := rfl

theorem thetaPort_equation (c : Config) (lane : Bool) :
    thetaPort c lane = (show Nat from
      if lane && c.indepTheta then 2 else 1) := rfl

theorem miscInputPort_equation (c : Config) :
    miscInputPort c = (show Nat from
      if c.indepTheta then 3 else 2) := rfl

theorem inputPorts_equation (c : Config) :
    inputPorts c = (show List Nat from
      if c.tableBits = 0 then [] else
        [1] ++ (if c.indepTheta then [2] else []) ++
          (if c.misc then [miscInputPort c] else [])) := rfl

theorem outputPorts_equation (c : Config) :
    outputPorts c = (show List Nat from
      if c.tableBits = 0 then [] else
        [1] ++ (if c.hasSecond then [2] else []) ++ (if c.misc then [if c.hasSecond then 3 else 2] else [])) := rfl

theorem rawAddress_equation (c : Config) (ins : Inputs α) (lane : Bool) (t : Nat) :
    rawAddress c ins lane t = (show Option (Tagged Nat) from
      (addressAt c ins lane t).map (fun a => ⟨taggedAddress c lane a, some t⟩)) := rfl

theorem rawSign_equation (c : Config) (ins : Inputs α) (lane : Bool) (t : Nat) :
    rawSign c ins lane t = (show Option (Tagged Bool) from
      if difference c = 0 then initialSign else
        (addressAt c ins lane t).map (fun a => ⟨negateFlag c lane a, some t⟩)) := rfl

theorem dataLane_equation (c : Config) (lane : Bool) :
    dataLane c lane = (show Bool from
      if paired c then false else lane) := rfl

theorem convertValue_equation (c : Config) (bits : Nat) :
    convertValue c bits = (show Nat from
      if c.format = .fixed then bits
      else convertFloat (resolvedExpWidth c) (resolvedFracWidth c)
        (resolvedExpWidth c) (resolvedFracWidth c) bits) := rfl

theorem invertValue_equation (c : Config) (negative : Bool) (bits : Nat) :
    invertValue c negative bits = (show Nat from
      if negative then
        if c.format = .fixed then saturatingNegate c.width bits
        else floatNegate (resolvedExpWidth c) (resolvedFracWidth c) bits
      else bits) := rfl

theorem makeOutput_equation (c : Config) (lane : Bool) (bits : Nat)
    (dataOrigin signOrigin : Option Nat) :
    makeOutput c lane bits dataOrigin signOrigin = (show DataOutput from
      { bits := bits, width := outputWordWidth c,
        binaryPoint := if c.format = .fixed then c.binaryPoint else 0,
        format := c.format, dataPort := thetaPort c (dataLane c lane),
        signPort := if difference c = 0 then none else some (thetaPort c lane),
        dataOrigin := dataOrigin, signOrigin := signOrigin }) := rfl

theorem storedWord_equation (size word : Nat) :
    storedWord size word = (show Nat from
      if size ≤ 53 then word else packWords 32 (unpackHigh 32 word) (unpackLow 32 word)) := rfl

theorem endpointWord_equation (c : Config) (lane : Bool) :
    endpointWord c lane = (show Nat from
      let v := endpointValue (laneLookup c lane)
      if c.format = .fixed then quantizeFixed c.width c.binaryPoint ⟨v,1,by decide⟩
      else encodeDyadic (resolvedExpWidth c) (resolvedFracWidth c) (decide (v < 0)) v.natAbs 0) := rfl

theorem generate_equation (c : Config) (images : Images c) :
    generate c images = (show Drawing from
      if c.tableBits = 0 then ⟨c, sourcePlan c, [], [], [], [], [], [], []⟩ else
      { config := c, plan := sourcePlan c,
        nodes := (sourceGraph c).nodes, wires := (sourceGraph c).wires,
        inputPorts := (sourcePlan c).inputs, outputPorts := (sourcePlan c).outputs,
        rom := if paired c then List.ofFn (fun k : Fin (lookupDepth c) =>
          storedWord (2*c.width) (packWords c.width (images false k).val (images true k).val)) else [],
        ram := if paired c then [] else List.ofFn (fun k : Fin (lookupDepth c) =>
          storedWord (if c.format = .fixed then c.width else 0) (images false k).val),
        second := if !paired c && (derive c).packed && c.hasSecond then
          List.ofFn (fun k : Fin (lookupDepth c) =>
            storedWord (if c.format = .fixed then c.width else 0) (images true k).val) else [] }) := rfl

theorem memoryRead_equation (d : Drawing) (lane : Bool) (a : Tagged Nat) :
    memoryRead d lane a = (show Option (Tagged Nat) from
      if a.value = lookupDepth d.config ∧ needsEndpoint d.config then
        some ⟨endpointWord d.config lane, a.origin⟩
      else if paired d.config then
        d.rom[a.value]?.map (fun bits =>
          ⟨if lane then unpackLow d.config.width bits else unpackHigh d.config.width bits, a.origin⟩)
      else
        (if d.plan.packed && d.config.hasSecond && lane then d.second else d.ram)[a.value]?.map
          (fun bits => ⟨bits,a.origin⟩)) := rfl

theorem imageLane_equation (c : Config) (lane : Bool) :
    imageLane c lane = (show Bool from
      (derive c).packed && c.hasSecond && lane) := rfl

theorem imageRead_equation (c : Config) (images : Images c) (lane : Bool)
    (a : Tagged Nat) :
    imageRead c images lane a = (show Option (Tagged Nat) from
      if a.value = lookupDepth c ∧ needsEndpoint c then some ⟨endpointWord c lane,a.origin⟩
      else if h : a.value < lookupDepth c then
        some ⟨(images (imageLane c lane) ⟨a.value, h⟩).val, a.origin⟩
      else none) := rfl

theorem memorySignal_equation (d : Drawing) (ins : Inputs α) (lane : Bool) :
    memorySignal d ins lane = (show Nat → Option (Tagged Nat) from
      pipeline initialWord
        (fun t => (pipeline initialWord (rawAddress d.config ins (planDataLane d lane))
          d.plan.addressDelay t).bind (memoryRead d lane)) d.plan.memoryDelay) := rfl

theorem convertedSignal_equation (d : Drawing) (ins : Inputs α) (lane : Bool) :
    convertedSignal d ins lane = (show Nat → Option (Tagged Nat) from
      pipeline initialWord
        (fun t => (memorySignal d ins lane t).map
          (fun x => ⟨convertValue d.config x.value, x.origin⟩)) d.plan.conversionDelay) := rfl

theorem signSignal_equation (d : Drawing) (ins : Inputs α) (lane : Bool) :
    signSignal d ins lane = (show Nat → Option (Tagged Bool) from
      pipeline initialSign
        (pipeline initialSign
          (pipeline initialSign (rawSign d.config ins (planSignLane d lane)) d.plan.addressDelay)
          d.plan.memoryDelay) d.plan.conversionDelay) := rfl

theorem miscOutput_equation (d : Drawing) (ins : Inputs α) (initial : α) (t : Nat) :
    miscOutput d ins initial t = (show Option (Tagged α) from
      pipeline (some ⟨initial, none⟩)
        (pipeline (some ⟨initial, none⟩)
          (pipeline (some ⟨initial, none⟩)
            (pipeline (some ⟨initial, none⟩) (rawMisc d.config ins) d.plan.addressDelay)
            d.plan.memoryDelay) d.plan.conversionDelay) d.plan.inversionDelay t) := rfl

theorem outputAt_equation (d : Drawing) (ins : Inputs α) (initial : α) (port t : Nat) :
    outputAt d ins initial port t = (show Option (Output α) from
      if port ∈ d.outputPorts then
        if port = 1 then (dataOutput d ins false t).map Output.data
        else if port = 2 ∧ d.config.hasSecond then (dataOutput d ins true t).map Output.data
        else (miscOutput d ins initial t).map Output.misc
      else none) := rfl

theorem coefficientRequest_equation (c : Config) (lane : Bool) (index : Nat) :
    coefficientRequest c lane index = (show CoefficientRequest from
      { wave := if lane then (derive c).lookup1 else (derive c).lookup0,
        phaseNumerator := c.phaseNumerator, phaseDenominator := c.phaseDenominator,
        fullBits := (derive c).fullBits, index := index,
        packedEvaluationOrder := (derive c).packed,
        halfTurnsNumerator := 2 * (c.phaseNumerator * (2 ^ (derive c).fullBits : Int) +
          (index : Int) * c.phaseDenominator),
        halfTurnsDenominator := c.phaseDenominator * 2 ^ (derive c).fullBits }) := rfl

end Casper.Blocks.CosinFamily
