import CasperLean.Blocks.TwiddleGeneralFamilyConfig
import CasperLean.Blocks.CoeffGenFamilyContract
import CasperLean.Blocks.BusMultFamilyProperties

/-!
Source-shaped typed execution of the parent drawing. Coefficient generation is
the accepted concrete counter/ROM/oscillator interpreter. Multiplication is the
accepted generated lane/register interpreter. The final fixed-point converter
is a lane bank of the accepted exact integer quantizer followed by free-running
registers. This is a represented-circuit interpreter, not historical Netlist.run.

All public input words are present at every physical clock. Unrestricted enable
and sync histories reach the actual coefficient scheduler; they never stall the
multiplier/converter register banks. Option on an observed signal marks missing
startup provenance, not an invented valid/ready port. Arithmetic failures are
explicit model observations and do not assert physical error wires.
-/
namespace Casper.TwiddleGeneralFamily

structure Input where
  ai : Nat := 0
  bi : Nat := 0
  sync : Bool := false
  enable : Bool := true
  deriving DecidableEq, Repr, Inhabited

def bit (b : Bool) : Nat := if b then 1 else 0

def Input.words (p : Parameters) (u : Input) : List BusMultFamily.Word :=
  [⟨p.dataWidth, u.bi⟩, ⟨1, bit u.sync⟩, ⟨p.dataWidth, u.ai⟩] ++
    (if p.async then [⟨1, bit u.enable⟩] else [])

def packedInput (p : Parameters) (u : Input) : BusMultFamily.Word :=
  BusMultFamily.packWords (u.words p)

def coefficientInput (p : Parameters) (input : Nat → Input) : Nat → CoeffGenFamily.Input :=
  fun t => ⟨(input t).sync, (input t).enable, (packedInput p (input t)).bits⟩

/-- Parameters on the oscillator's generated StepPeriod counter (coeff_gen_init.m
530–538). A zero period connects enable directly instead of drawing a counter. -/
def oscillatorPeriodCounter (c : CoeffGenFamily.OscConfig) : Option CoeffGenFamily.BlockRecord :=
  if c.stepPeriod = 0 then none else
    some {
      name := "counter", source := "xbsIndex_r4/Counter",
      params := [("cnt_type", "Free Running"), ("start_count", "0"), ("cnt_by_val", "1"),
        ("arith_type", "Unsigned"), ("n_bits", toString c.stepPeriod),
        (CoeffGenFamily.periodCounterImplementationProperty, "Fabric"),
        ("use_behavioral_HDL", "on"), ("bin_pt", "0"), ("rst", "on"),
        ("en", if c.source.async then "on" else "off")] }

def coefficientTrace (c : Config) (data : CoeffGenFamily.ResolvedData)
    (input : Nat → Input) : Nat → CoeffGenFamily.Output :=
  CoeffGenFamily.execute c.coefficient data c.source.miscWidth (coefficientInput c.source input)

def coefficientLatency (c : Config) (data : CoeffGenFamily.ResolvedData) : Nat :=
  match c.coefficient with
  | .constant _ => 0
  | .lookup q => CoeffGenFamily.lookupLatency q
  | .oscillator q => CoeffGenFamily.oscillatorTotalLatency q data

def sideWidth (p : Parameters) : Nat := p.dataWidth + 1 + if p.async then 1 else 0

/-- The first pre-multiplier field is bi; the low field is sync,ai[,en]. -/
def routedInputs (p : Parameters) (coefficients : Nat → CoeffGenFamily.Output) :
    BusMultFamily.Inputs :=
  { a := fun t => (coefficients t).coefficient.map fun w =>
      ⟨CoeffGenFamily.packedWidth w, w.packed⟩
    b := fun t => (coefficients t).misc.map fun bits =>
      ⟨p.dataWidth, (bits / 2 ^ sideWidth p) % 2 ^ p.dataWidth⟩
    misc := fun t => (coefficients t).misc.map (· % 2 ^ sideWidth p) }

def multiplierInputs (c : Config) (data : CoeffGenFamily.ResolvedData)
    (input : Nat → Input) : BusMultFamily.Inputs :=
  routedInputs c.source (coefficientTrace c data input)

/-- MSB-anchored source bus_expand slice, including wider-input low-tail
discarding. The source-selected component width is used for both data and sidebands. -/
def converterSlice (w : BusMultFamily.Word) (offset : Nat)
    (lane : BusConvertFamily.LaneConfig) : Nat :=
  (w.bits / 2 ^ (w.width - offset - lane.nIn)) % 2 ^ lane.nIn

def convertComponents (w : BusMultFamily.Word) : Nat →
    List BusConvertFamily.LaneConfig → List (Nat × Option Nat)
  | _, [] => []
  | offset, lane :: rest =>
      (lane.nOut, BusConvertFamily.conversion lane.quantization lane.overflow
        lane.nOut lane.bpIn lane.bpOut
        (BusConvertFamily.inputInteger lane.inputArithmetic lane.nIn
          (converterSlice w offset lane))) ::
      convertComponents w (offset + lane.nIn) rest

def convertedBus (c : BusConvertFamily.Configuration) (w : BusMultFamily.Word) :
    Option BusMultFamily.Word :=
  (BusConvertFamily.gatherFields (convertComponents w 0 c.lanes)).map fun xs =>
    BusMultFamily.packWords (xs.map fun x => ⟨x.1, x.2⟩)

/-- Independent component contract uses the accepted exact scaling/tie/range
relation, never the executable converter or quantizer being verified. -/
inductive ComponentsSpecification (w : BusMultFamily.Word) : Nat →
    List BusConvertFamily.LaneConfig → List (Nat × Option Nat) → Prop
  | nil (offset) : ComponentsSpecification w offset [] []
  | cons (offset : Nat) (lane : BusConvertFamily.LaneConfig)
      (rest : List BusConvertFamily.LaneConfig) (value : Option Nat)
      (values : List (Nat × Option Nat))
      (numeric : BusConvertFamily.ConversionContract lane.quantization lane.overflow
        lane.nOut lane.bpIn lane.bpOut
        (BusConvertFamily.inputInteger lane.inputArithmetic lane.nIn
          ((w.bits / 2 ^ (w.width - offset - lane.nIn)) % 2 ^ lane.nIn)) value)
      (remaining : ComponentsSpecification w (offset + lane.nIn) rest values) :
      ComponentsSpecification w offset (lane :: rest) ((lane.nOut, value) :: values)

def ConversionSpecification (c : BusConvertFamily.Configuration)
    (input : BusMultFamily.Word) (output : Option BusMultFamily.Word) : Prop :=
  ∃ fields, ComponentsSpecification input 0 c.lanes fields ∧
    output = (BusConvertFamily.gatherFields fields).map (fun xs =>
      BusMultFamily.packWordsSpec (xs.map fun x => ⟨x.1, x.2⟩))

inductive DataResult where
  | multiplierError (reason : BusMultFamily.EvalError)
  | conversionError
  | word (value : BusMultFamily.Word)
  deriving DecidableEq, Repr

def packageConverted : Option BusMultFamily.Word → DataResult
  | none => .conversionError
  | some w => .word w

def finishValue (c : Config) : Except BusMultFamily.EvalError BusMultFamily.Word → DataResult
  | .error e => .multiplierError e
  | .ok w => match c.converter with
      | none => .word w
      | some conversion => packageConverted (convertedBus conversion w)

def ValueSpecification (c : Config)
    (input : Except BusMultFamily.EvalError BusMultFamily.Word) (output : DataResult) : Prop :=
  match input, c.converter with
  | .error e, _ => output = .multiplierError e
  | .ok w, none => output = .word w
  | .ok w, some conversion => ∃ converted,
      ConversionSpecification conversion w converted ∧ output = packageConverted converted

def conversionLatency (c : Config) : Nat :=
  match c.converter with | none => 0 | some cv => cv.latency

/- The paired free-running post-multiply registers commute with component conversion.
The combined delay retains both stages; no enable gate is inserted. -/
def postMultiplierLatency (c : Config) : Nat :=
  postPipelineLatency c.source + conversionLatency c

def executeData (c : Config) (data : CoeffGenFamily.ResolvedData)
    (input : Nat → Input) : BusMultFamily.Stream (BusMultFamily.Packet DataResult) :=
  BusMultFamily.registers
    (BusMultFamily.mapStream (BusMultFamily.Packet.map (finishValue c))
      (BusMultFamily.executeData c.multiplier (multiplierInputs c data input)))
    (postMultiplierLatency c)

def executeSide (c : Config) (data : CoeffGenFamily.ResolvedData)
    (input : Nat → Input) : BusMultFamily.Stream Nat :=
  let source := (multiplierInputs c data input).misc
  let multiplied := match c.multiplier.miscDelay with
    | none => fun _ => none
    | some d => BusMultFamily.registers source d
  BusMultFamily.registers multiplied (postMultiplierLatency c)

structure Output where
  bwo : Option (BusMultFamily.Packet DataResult)
  ao : Option Nat
  sync : Option Bool
  dvalid : Option (Option Bool)
  deriving DecidableEq, Repr

def unpackAi (p : Parameters) (bits : Nat) : Nat :=
  (bits / 2 ^ (if p.async then 1 else 0)) % 2 ^ p.dataWidth

def unpackSync (p : Parameters) (bits : Nat) : Bool :=
  (bits / 2 ^ (p.dataWidth + if p.async then 1 else 0)) % 2 != 0

def unpackEnable (bits : Nat) : Bool := bits % 2 != 0

def observe (p : Parameters) (data : Option (BusMultFamily.Packet DataResult))
    (misc : Option Nat) : Output :=
  ⟨data, misc.map (unpackAi p), misc.map (unpackSync p),
    if p.async then some (misc.map unpackEnable) else none⟩

def execute (c : Config) (data : CoeffGenFamily.ResolvedData)
    (input : Nat → Input) (t : Nat) : Output :=
  observe c.source (executeData c data input t) (executeSide c data input t)

/-- Observational state of the combined post-multiplier and converter delay
bank. Conversion is commuted before these free-running registers; this is not
a claim about the internal bit values of the separate physical banks. Child
register/counter/RAM state remains the accepted child interpreter. -/
def converterState (c : Config) (data : CoeffGenFamily.ResolvedData)
    (input : Nat → Input) (t : Nat) : List (Option (BusMultFamily.Packet DataResult)) :=
  BusMultFamily.bankState
    (BusMultFamily.mapStream (BusMultFamily.Packet.map (finishValue c))
      (BusMultFamily.executeData c.multiplier (multiplierInputs c data input)))
    (postMultiplierLatency c) t

def delayedDataSpecification (c : Config) (coefficients : Nat → CoeffGenFamily.Output)
    (t : Nat) : Option (BusMultFamily.Packet (Except BusMultFamily.EvalError BusMultFamily.Word)) :=
  if postMultiplierLatency c ≤ t then
    BusMultFamily.dataSpec c.multiplier (routedInputs c.source coefficients)
      (t - postMultiplierLatency c)
  else none

def DataSpecification (c : Config) (coefficients : Nat → CoeffGenFamily.Output)
    (t : Nat) (output : Option (BusMultFamily.Packet DataResult)) : Prop :=
  match delayedDataSpecification c coefficients t with
  | none => output = none
  | some packet => ∃ result, ValueSpecification c packet.value result ∧
      output = some ⟨packet.origin, result⟩

def sideSpecification (c : Config) (coefficients : Nat → CoeffGenFamily.Output)
    (t : Nat) : Option Nat :=
  match c.multiplier.miscDelay with
  | none => none
  | some delay =>
    if delay + postMultiplierLatency c ≤ t then
      (coefficients (t - (delay + postMultiplierLatency c))).misc.map (· % 2 ^ sideWidth c.source)
    else none

/-- Relational public contract. The coefficient witness must satisfy the
independent accepted complete coefficient contract, not an assumed output law.
Data uses the independent closed multiplier spec and exact converter relation;
sidebands are indexed directly by clock subtraction. -/
def FamilyContract (c : Config) (data : CoeffGenFamily.ResolvedData)
    (input : Nat → Input) (output : Nat → Output) : Prop :=
  ∃ coefficients : Nat → CoeffGenFamily.Output,
    CoeffGenFamily.FamilyContract c.coefficient data c.source.miscWidth
      (coefficientInput c.source input) coefficients ∧
    ∀ t, DataSpecification c coefficients t (output t).bwo ∧
      (output t).ao = (sideSpecification c coefficients t).map (unpackAi c.source) ∧
      (output t).sync = (sideSpecification c coefficients t).map (unpackSync c.source) ∧
      (output t).dvalid = (if c.source.async then
        some ((sideSpecification c coefficients t).map unpackEnable) else none)

def run (c : Config) (data : CoeffGenFamily.ResolvedData)
    (input : Nat → Input) (length : Nat) : List Output :=
  (List.range length).map (execute c data input)

def totalDataLatency (c : Config) (data : CoeffGenFamily.ResolvedData) : Nat :=
  coefficientLatency c data + c.multiplier.dataDelay + postMultiplierLatency c

/-- Ghost source clock identity. It does not create an additional hardware
output. Initial oscillator contents can be present without a source event. -/
def inputOrigin (c : Config) (data : CoeffGenFamily.ResolvedData)
    (packet : BusMultFamily.Packet DataResult) : Option Nat :=
  if coefficientLatency c data ≤ packet.origin then
    some (packet.origin - coefficientLatency c data) else none

/-! ### Source-generated wrapper graph

Children are nodes with their actual numbered ports. Their accepted internal
interpreters are composed above; the wrapper records every reuse_block/add_line
branch, including terminators, paired pipelines and every quarter-turn lane.
-/

inductive Drawing where
  | general (config : Config)
  | quarterTurn (config : QuarterTurnConfig)

inductive Node where
  | ai | bi | syncIn | en | ao | bwo | syncOut | dvalid
  | busCreate | coefficient | terminator | preSplit | multiplier
  | productPipeline | miscPipeline | converter | postSplit
  | rotationSplit | rotationPack | invertSign (lane : Nat)
  | rotationAiDelay | rotationDataDelay | rotationSyncDelay | rotationValidDelay
  deriving DecidableEq, Repr

structure Endpoint where
  node : Node
  port : Nat
  deriving DecidableEq, Repr

structure Wire where
  source : Endpoint
  target : Endpoint
  deriving DecidableEq, Repr

def wire (a : Node) (ap : Nat) (b : Node) (bp : Nat) : Wire := ⟨⟨a, ap⟩, ⟨b, bp⟩⟩

def Drawing.parameters : Drawing → Parameters
  | .general c => c.source
  | .quarterTurn c => c.source

def publicInputs (d : Drawing) : List Node :=
  [.ai, .bi, .syncIn] ++ if d.parameters.async then [.en] else []

def publicOutputs (d : Drawing) : List Node :=
  [.ao, .bwo, .syncOut] ++ if d.parameters.async then [.dvalid] else []

def postProductNode (p : Parameters) : Node :=
  if 0 < postPipelineLatency p then .productPipeline else .multiplier

def postMiscNode (p : Parameters) : Node :=
  if 0 < postPipelineLatency p then .miscPipeline else .multiplier

def postMiscPort (p : Parameters) : Nat :=
  if 0 < postPipelineLatency p then 1 else 2

def finalProductNode (p : Parameters) : Node :=
  if p.floating then postProductNode p else .converter

def finalMiscNode (p : Parameters) : Node :=
  if p.floating then postMiscNode p else .converter

def finalMiscPort (p : Parameters) : Nat :=
  if p.floating then postMiscPort p else 2

/-- Exact block enumeration, independent of generatedWires. -/
def generatedNodes : Drawing → List Node
  | .general c =>
      [.syncIn, .syncOut, .ai, .ao, .bi, .bwo, .busCreate, .coefficient,
        .preSplit, .multiplier, .postSplit] ++
      (if c.source.async then [.en, .dvalid, .terminator] else []) ++
      (if 0 < postPipelineLatency c.source then [.productPipeline, .miscPipeline] else []) ++
      (if c.source.floating then [] else [.converter])
  | .quarterTurn c =>
      [.syncIn, .syncOut, .ai, .ao, .bi, .bwo, .rotationSplit, .rotationPack,
        .rotationAiDelay, .rotationDataDelay, .rotationSyncDelay] ++
      (if c.source.async then [.en, .dvalid, .rotationValidDelay] else []) ++
      (List.range c.source.nInputs.toNat).map Node.invertSign

/-- Exact wire enumeration; singleton rotation uses four wires per lane. -/
def generatedWires : Drawing → List Wire
  | .general c =>
      [wire .bi 1 .busCreate 1, wire .syncIn 1 .busCreate 2,
        wire .ai 1 .busCreate 3, wire .syncIn 1 .coefficient 1,
        wire .coefficient 1 .multiplier 1, wire .preSplit 1 .multiplier 2,
        wire .preSplit 2 .multiplier 3,
        wire .postSplit 1 .syncOut 1, wire .postSplit 2 .ao 1] ++
      (if c.source.async then
        [wire .en 1 .busCreate 4, wire .en 1 .coefficient 2,
         wire .busCreate 1 .coefficient 3, wire .coefficient 2 .terminator 1,
         wire .coefficient 3 .preSplit 1, wire .postSplit 3 .dvalid 1]
       else [wire .busCreate 1 .coefficient 2, wire .coefficient 2 .preSplit 1]) ++
      (if 0 < postPipelineLatency c.source then
        [wire .multiplier 1 .productPipeline 1, wire .multiplier 2 .miscPipeline 1]
       else []) ++
      (if c.source.floating then [] else
        [wire (postProductNode c.source) 1 .converter 1,
         wire (postMiscNode c.source) (postMiscPort c.source) .converter 2]) ++
      [wire (finalProductNode c.source) 1 .bwo 1,
       wire (finalMiscNode c.source) (finalMiscPort c.source) .postSplit 1]
  | .quarterTurn c =>
      [wire .bi 1 .rotationSplit 1,
       wire .ai 1 .rotationAiDelay 1, wire .rotationAiDelay 1 .ao 1,
       wire .rotationPack 1 .rotationDataDelay 1, wire .rotationDataDelay 1 .bwo 1,
       wire .syncIn 1 .rotationSyncDelay 1, wire .rotationSyncDelay 1 .syncOut 1] ++
      (if c.source.async then
        [wire .en 1 .rotationValidDelay 1, wire .rotationValidDelay 1 .dvalid 1]
       else []) ++
      (List.range c.source.nInputs.toNat).flatMap (fun lane =>
        [wire .rotationSplit (3 * lane + 1) (.invertSign lane) 1,
         wire .rotationSplit (3 * lane + 3) .rotationPack (3 * lane + 1),
         wire (.invertSign lane) 1 .rotationPack (3 * lane + 2),
         wire .rotationSplit (3 * lane + 2) .rotationPack (3 * lane + 3)])

/-- Every adjacent node pair must have a concrete numbered wire. -/
def DirectedPath (wires : List Wire) : List Node → Prop
  | [] => False
  | [_] => True
  | a :: b :: rest => (∃ ap bp, wire a ap b bp ∈ wires) ∧ DirectedPath wires (b :: rest)

/-- Independent route description from each input through the processing chain. -/
def outputRoute (d : Drawing) (output : Node) : List Node :=
  match d with
  | .general c =>
      let root := if output = .ao then Node.ai else if output = .bwo then .bi
        else if output = .syncOut then .syncIn else .en
      [root, .busCreate, .coefficient, .preSplit, .multiplier] ++
      (if 0 < postPipelineLatency c.source then
        [if output = .bwo then .productPipeline else .miscPipeline] else []) ++
      (if c.source.floating then [] else [.converter]) ++
      (if output = .bwo then [.bwo] else [.postSplit, output])
  | .quarterTurn _ =>
      if output = .ao then [.ai, .rotationAiDelay, .ao]
      else if output = .bwo then [.bi, .rotationSplit, .rotationPack, .rotationDataDelay, .bwo]
      else if output = .syncOut then [.syncIn, .rotationSyncDelay, .syncOut]
      else [.en, .rotationValidDelay, .dvalid]

/-- Non-vacuous output completeness requires a real input root and at least one
wire, in addition to endpoint membership. -/
def PubliclyDriven (d : Drawing) : Prop :=
  ∀ output ∈ publicOutputs d,
    ∃ root ∈ publicInputs d,
      (outputRoute d output).head? = some root ∧
      (outputRoute d output).getLast? = some output ∧
      2 ≤ (outputRoute d output).length ∧
      DirectedPath (generatedWires d) (outputRoute d output)

/-! ### Floating quarter-turn datapath

The source does not perform floating multiplication here. Each [Re, Im] pair
is rewired to [Im, -Re] by inverting just the sign bit. Payloads, including
signed zeros, infinities and NaNs, are preserved by the bit circuit.
-/

def flipSignBit (width bits : Nat) : Nat :=
  (1 - (bits / 2 ^ (width - 1)) % 2) * 2 ^ (width - 1) +
    bits % 2 ^ (width - 1)

def quarterTurnLane (width re im : Nat) : BusMultFamily.Word :=
  ⟨2 * width, (im % 2 ^ width) * 2 ^ width + flipSignBit width re⟩

def quarterTurnComponents (p : Parameters) (bits lane : Nat) : Nat × Nat :=
  let width := (componentWidth p).toNat
  let shift := 2 * width * (p.nInputs.toNat - 1 - lane)
  ((bits / 2 ^ (shift + width)) % 2 ^ width,
   (bits / 2 ^ shift) % 2 ^ width)

def quarterTurnWord (p : Parameters) (bits : Nat) : BusMultFamily.Word :=
  BusMultFamily.packWords ((List.range p.nInputs.toNat).map fun lane =>
    let parts := quarterTurnComponents p bits lane
    quarterTurnLane (componentWidth p).toNat parts.1 parts.2)

/-- Independent MSB-first arithmetic specification: for every lane, extract
Im from the low component and Re from the high component, then replace only
Re's sign. This contains neither quarterTurnLane nor quarterTurnComponents. -/
def quarterTurnWordSpec (p : Parameters) (bits : Nat) : BusMultFamily.Word :=
  let width := (componentWidth p).toNat
  BusMultFamily.packWordsSpec ((List.range p.nInputs.toNat).map fun lane =>
    let shift := 2 * width * (p.nInputs.toNat - 1 - lane)
    let re := (bits / 2 ^ (shift + width)) % 2 ^ width
    let im := (bits / 2 ^ shift) % 2 ^ width
    ⟨2 * width, im * 2 ^ width +
      (1 - (re / 2 ^ (width - 1)) % 2) * 2 ^ (width - 1) + re % 2 ^ (width - 1)⟩)

def rotationLatency (c : QuarterTurnConfig) : Nat := (quarterTurnLatency c.source).toNat

def executeQuarterTurn (c : QuarterTurnConfig) (input : Nat → Input) (t : Nat) : Output :=
  { bwo := BusMultFamily.registers (fun event =>
      some ⟨event, .word (quarterTurnWord c.source (input event).bi)⟩) (rotationLatency c) t
    ao := BusMultFamily.registers (fun event =>
      some ((input event).ai % 2 ^ c.source.dataWidth)) (rotationLatency c) t
    sync := BusMultFamily.registers (fun event => some (input event).sync) (rotationLatency c) t
    dvalid := if c.source.async then
      some (BusMultFamily.registers (fun event => some (input event).enable) (rotationLatency c) t)
      else none }

/-- Independent indexed-clock specification for the four physical delays. -/
def quarterTurnSpecification (c : QuarterTurnConfig) (input : Nat → Input) (t : Nat) : Output :=
  if t < rotationLatency c then
    ⟨none, none, none, if c.source.async then some none else none⟩
  else
    let event := t - rotationLatency c
    ⟨some ⟨event, .word (quarterTurnWordSpec c.source (input event).bi)⟩,
      some ((input event).ai % 2 ^ c.source.dataWidth), some (input event).sync,
      if c.source.async then some (some (input event).enable) else none⟩

def executeDrawing (d : Drawing) (data : CoeffGenFamily.ResolvedData)
    (input : Nat → Input) : Nat → Output :=
  match d with
  | .general c => execute c data input
  | .quarterTurn c => executeQuarterTurn c input

def DrawingContract (d : Drawing) (data : CoeffGenFamily.ResolvedData)
    (input : Nat → Input) (output : Nat → Output) : Prop :=
  match d with
  | .general c => FamilyContract c data input output
  | .quarterTurn c => ∀ t, output t = quarterTurnSpecification c input t

def resolvedDrawing (p : Parameters) : Option Drawing :=
  match resolve p with
  | .ready c => some (.general c)
  | .quarterTurn c => some (.quarterTurn c)
  | _ => none

/-- Port arities come from the actual block classes and enabled public ports,
not from the wire list. Simulink endpoint numbering is one-based. -/
def inputArity (d : Drawing) : Node → Nat
  | .ai | .bi | .syncIn | .en => 0
  | .ao | .bwo | .syncOut | .dvalid | .terminator => 1
  | .busCreate => 3 + if d.parameters.async then 1 else 0
  | .coefficient => 2 + if d.parameters.async then 1 else 0
  | .multiplier => 3
  | .converter => 2
  | .rotationPack => 3 * d.parameters.nInputs.toNat
  | _ => 1

def outputArity (d : Drawing) : Node → Nat
  | .ao | .bwo | .syncOut | .dvalid | .terminator => 0
  | .coefficient => 2 + if d.parameters.async then 1 else 0
  | .preSplit | .multiplier | .converter => 2
  | .postSplit => 2 + if d.parameters.async then 1 else 0
  | .rotationSplit => 3 * d.parameters.nInputs.toNat
  | _ => 1

def PortsValid (d : Drawing) (w : Wire) : Prop :=
  0 < w.source.port ∧ w.source.port ≤ outputArity d w.source.node ∧
  0 < w.target.port ∧ w.target.port ≤ inputArity d w.target.node

end Casper.TwiddleGeneralFamily

