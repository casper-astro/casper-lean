import CasperLean.Blocks.ButterflyDirectFamilyTwiddle
import CasperLean.Blocks.ButterflyDirectFamilyNumeric
import CasperLean.Blocks.BusAddsubFamilyTheorems

/-!
Source-ordered represented-circuit execution for butterfly_direct. The accepted
twiddle interpreter feeds two independently clocked accepted add/sub circuits.
Their concatenated buses traverse the selected source normalization/mux path,
the exact conversion primitive and its registers, and the final bus split.
Overflow has its own post-round detector and one additional relational register.
Ghost event identities do not suppress numerical startup zeros.
-/
namespace Casper.ButterflyDirectFamily

def plusCircuit (c : Config) : BusAddsubFamily.Circuit :=
  BusAddsubFamily.compileCircuit c.plus

def minusCircuit (c : Config) : BusAddsubFamily.Circuit :=
  BusAddsubFamily.compileCircuit c.minus

def adderInputs (twiddle : Nat → TwiddleOutput) : BusAddsubFamily.Inputs :=
  { a := fun t => (twiddle t).a, b := fun t => (twiddle t).b,
    misc := fun _ => none, enable := fun _ => true }

def plusTrace (c : Config) (twiddle : Nat → TwiddleOutput) :
    Nat → BusAddsubFamily.Outputs :=
  BusAddsubFamily.runCircuit (plusCircuit c) (adderInputs twiddle)

def minusTrace (c : Config) (twiddle : Nat → TwiddleOutput) :
    Nat → BusAddsubFamily.Outputs :=
  BusAddsubFamily.runCircuit (minusCircuit c) (adderInputs twiddle)

/-- Source Concat has plus at port 1 (most significant) and minus at port 2. -/
def concatenate (widthA widthB : Nat) (a b : Option Nat) : Option PackedWord := do
  let av ← a
  let bv ← b
  pure ⟨widthA + widthB,
    (av % 2 ^ widthA) * 2 ^ widthB + bv % 2 ^ widthB⟩

def concatenatedTrace (c : Config) (plus minus : Nat → BusAddsubFamily.Outputs)
    (t : Nat) : Option PackedWord :=
  concatenate (plusCircuit c).outputWidth (minusCircuit c).outputWidth
    (plus t).data (minus t).data

def normalization (converter : Option BusConvertFamily.Configuration)
    (word : Option PackedWord) : Option PackedWord :=
  match converter with
  | none => word
  | some cv => word.bind fun value => (numericConvert cv value).data

/-- The source uses an optional delay ahead of the capped fanout tree. -/
def shiftDelayCycles (c : Config) : Nat := selectLatency c - effectiveFanLatency c

def selectCycles (c : Config) : Nat := shiftDelayCycles c + effectiveFanLatency c

def shiftSelect (c : Config) (input : Nat → Input) : Nat → Bool :=
  pipeline (selectCycles c) (fun t => (input t).shift) false

def scaledTrace (c : Config) (input : Nat → Input)
    (words : Nat → Option PackedWord) (t : Nat) : Option PackedWord :=
  if shiftSelect c input t then normalization c.norm1 (words t)
  else normalization c.norm0 (words t)

def muxCycles (c : Config) : Nat :=
  if c.source.floating then 0 else (muxLatency c.source).toNat

def conversionCycles (c : Config) : Nat :=
  match c.converter with | none => 0 | some cv => cv.latency

def adderCycles (c : Config) : Nat := c.plus.latency + 2 * c.plus.pipeline

def dataTailCycles (c : Config) : Nat := adderCycles c + muxCycles c + conversionCycles c

def controlTailCycles (c : Config) : Nat := (tailControlLatency c.source).toNat

def publicBusWidth (c : Config) : Nat := (outputBusWidth c.source).toNat

def normalizationFill (c : Config) : Option PackedWord :=
  some ⟨(4 * c.source.nInputs * convertInputWidth c.source).toNat, 0⟩

def conversionFill (c : Config) : Option PackedWord :=
  some ⟨2 * publicBusWidth c, 0⟩

def selectedTrace (c : Config) (input : Nat → Input)
    (words : Nat → Option PackedWord) : Nat → Option PackedWord :=
  pipeline (muxCycles c) (scaledTrace c input words) (normalizationFill c)

structure ConvertedSample where
  data : Option PackedWord
  flags : Option (List Bool)
  deriving DecidableEq, Repr

def ConstantDetector (l : BusConvertFamily.LaneConfig) : Prop :=
  if l.requestedTypeOut then
    BusConvertFamily.signedWbLost l.quantization l.nIn l.nOut l.bpIn l.bpOut ≤ 0
  else (BusConvertFamily.unsignedStageWidth l.quantization l.nIn l.bpIn l.bpOut : Int) ≤
    BusConvertFamily.unsignedFirstHigh l.inputArithmetic l.quantization l.nIn l.nOut l.bpIn l.bpOut

instance constantDetectorDecidable (l : BusConvertFamily.LaneConfig) : Decidable (ConstantDetector l) := by
  unfold ConstantDetector
  infer_instance

/-- No-lost-bit convert_of lanes use the source constant "never". Their flags
exist even when the numerical model has no input word; they are not delayed
copies of numerical presence. The live parent converter has uniform fields. -/
def absentInputFlags (cv : BusConvertFamily.Configuration) : Option (List Bool) :=
  if cv.of then
    if cv.lanes.all (fun lane => decide (ConstantDetector lane)) then
      some (List.replicate cv.lanes.length false)
    else none
  else some []

def finalConversion (converter : Option BusConvertFamily.Configuration)
    (word : Option PackedWord) : ConvertedSample :=
  match converter with
  | none => ⟨word, none⟩
  | some cv =>
      match word with
      | none => ⟨none, absentInputFlags cv⟩
      | some value =>
          ⟨(numericConvert cv value).data, some (numericConvert cv value).flags⟩

def convertedTrace (c : Config) (selected : Nat → Option PackedWord)
    (t : Nat) : ConvertedSample := finalConversion c.converter (selected t)

def dataTrace (c : Config) (converted : Nat → ConvertedSample) : Nat → Option PackedWord :=
  pipeline (conversionCycles c) (fun t => (converted t).data) (conversionFill c)

def flagFill (c : Config) : Option (List Bool) :=
  match c.converter with | none => none | some cv => some (List.replicate cv.lanes.length false)

/-- MSB-first Boolean packing used by the source relational bus. -/
def packFlags : List Bool → Nat
  | [] => 0
  | flag :: rest => (if flag then 1 else 0) * 2 ^ rest.length + packFlags rest

def groupedOverflow (lanes : Nat) (flags : List Bool) : PackedWord :=
  ⟨lanes, packFlags (aggregateFlags lanes flags)⟩

def overflowTrace (c : Config) (converted : Nat → ConvertedSample) : Nat → Option PackedWord :=
  match c.converter with
  | none => fun _ => some ⟨c.source.nInputs.toNat, 0⟩
  | some _ => pipeline 1
      (fun t => (pipeline (conversionCycles c) (fun s => (converted s).flags)
        (flagFill c) t).map (groupedOverflow c.source.nInputs.toNat))
      (some ⟨c.source.nInputs.toNat, 0⟩)

def splitPlus (width : Nat) (word : Option PackedWord) : Option PackedWord :=
  word.map fun value => ⟨width, (value.bits / 2 ^ (value.width - width)) % 2 ^ width⟩

def splitMinus (width : Nat) (word : Option PackedWord) : Option PackedWord :=
  word.map fun value => ⟨width, (value.bits / 2 ^ (value.width - 2 * width)) % 2 ^ width⟩

structure Output where
  plus : Option PackedWord
  minus : Option PackedWord
  overflow : Option PackedWord
  sync : Option Bool
  valid : Option (Option Bool)
  deriving DecidableEq, Repr

/-- Physical interface assembly. The second Option of valid records model fill;
the first records whether the asynchronous-valid port exists. -/
def publicObservation (c : Config) (twiddle : Nat → TwiddleOutput)
    (words overflow : Nat → Option PackedWord) (t : Nat) : Output :=
  { plus := splitPlus (publicBusWidth c) (words t)
    minus := splitMinus (publicBusWidth c) (words t)
    overflow := overflow t
    sync := pipeline (controlTailCycles c) (fun s => (twiddle s).sync) (some false) t
    valid := if c.source.async then some
      (pipeline (controlTailCycles c) (fun s => (twiddle s).valid.getD none) (some false) t)
      else none }

structure Trace where
  twiddle : Nat → TwiddleOutput
  plus : Nat → BusAddsubFamily.Outputs
  minus : Nat → BusAddsubFamily.Outputs
  concatenated : Nat → Option PackedWord
  scaled : Nat → Option PackedWord
  selected : Nat → Option PackedWord
  converted : Nat → ConvertedSample
  data : Nat → Option PackedWord
  overflow : Nat → Option PackedWord

/-- Named stages avoid a long dependent let chain in generated equation lemmas. -/
def traceAfterTwiddle (c : Config) (input : Nat → Input)
    (twiddle : Nat → TwiddleOutput) : Trace :=
  let plus := plusTrace c twiddle
  let minus := minusTrace c twiddle
  let concatenated := concatenatedTrace c plus minus
  let scaled := scaledTrace c input concatenated
  let selected := selectedTrace c input concatenated
  let converted := convertedTrace c selected
  ⟨twiddle, plus, minus, concatenated, scaled, selected, converted,
    dataTrace c converted, overflowTrace c converted⟩

def trace (c : Config) (data : TwiddleEnvironment c.twiddle)
    (input : Nat → Input) : Trace :=
  traceAfterTwiddle c input (executeTwiddle c data input)

def executeAfterTwiddle (c : Config) (input : Nat → Input)
    (twiddle : Nat → TwiddleOutput) : Nat → Output :=
  let stages := traceAfterTwiddle c input twiddle
  publicObservation c twiddle stages.data stages.overflow

def execute (c : Config) (data : TwiddleEnvironment c.twiddle)
    (input : Nat → Input) : Nat → Output :=
  executeAfterTwiddle c input (executeTwiddle c data input)

/-- Ghost source contributors pass through the same number of data registers.
The twiddle's three tags preserve the real/imag identities before composition. -/
structure Contributors where
  twiddleClock : Nat
  a : Option Nat
  bReal : Option Nat
  bImag : Option Nat
  deriving DecidableEq, Repr

def contributingInput (twiddle : Nat → TwiddleOutput) (t : Nat) : Option Contributors :=
  some ⟨t, (twiddle t).aOrigin, (twiddle t).bRealOrigin, (twiddle t).bImagOrigin⟩

def contributors (c : Config) (twiddle : Nat → TwiddleOutput) : Nat → Option Contributors :=
  pipeline (conversionCycles c)
    (pipeline (muxCycles c) (pipeline (adderCycles c) (contributingInput twiddle) none) none) none

def run (c : Config) (data : TwiddleEnvironment c.twiddle)
    (input : Nat → Input) (length : Nat) : List Output :=
  finiteRun (execute c data input) length

inductive Node
  | a | b | syncIn | shift | enable | twiddle | plus | minus | concat
  | shiftDelay | shiftReplicate | normalize0 | scale | normalize1 | mux | convert | expand
  | munge | zero | relational | delaySync | delayValid
  | plusOut | minusOut | overflowOut | syncOut | validOut | terminator
  deriving DecidableEq, Repr

structure Wire where
  source : Node
  sourcePort : Nat
  destination : Node
  destinationPort : Nat
  deriving DecidableEq, Repr

/-- The five distinct parent graphs. Grow and hardcoded keep share the same wires. -/
inductive WiringPath
  | floatPass | staticKeep | staticHalf | dynamicDirect | dynamicDelayed
  deriving DecidableEq, Repr

def wiringPath (c : Config) : WiringPath :=
  match scaleMode c.source with
  | .floating => .floatPass
  | .grow | .hardcodedKeep => .staticKeep
  | .hardcodedHalf => .staticHalf
  | .dynamic => if 0 < shiftDelayCycles c then .dynamicDelayed else .dynamicDirect

/-- Explicit generation, including cells with no incoming wires. -/
def generatedNodes (path : WiringPath) (async : Bool) : List Node :=
  [.a, .b, .syncIn, .shift] ++ (if async then [.enable] else []) ++
  [.twiddle, .plus, .minus, .concat] ++
  (match path with
    | .floatPass => [.terminator]
    | .staticKeep => [.terminator, .convert]
    | .staticHalf => [.terminator, .scale, .convert]
    | .dynamicDirect => [.shiftReplicate, .normalize0, .scale, .normalize1, .mux, .convert]
    | .dynamicDelayed =>
        [.shiftDelay, .shiftReplicate, .normalize0, .scale, .normalize1, .mux, .convert]) ++
  [.expand, .plusOut, .minusOut, .zero] ++
  (if path = .floatPass then [] else [.munge, .relational]) ++
  [.overflowOut, .delaySync, .syncOut] ++
  (if async then [.delayValid, .validOut] else [])

def arithmeticWires (async : Bool) : List Wire :=
  [⟨.a, 1, .twiddle, 1⟩, ⟨.b, 1, .twiddle, 2⟩, ⟨.syncIn, 1, .twiddle, 3⟩] ++
  (if async then [⟨.enable, 1, .twiddle, 4⟩] else []) ++
  [⟨.twiddle, 1, .plus, 1⟩, ⟨.twiddle, 2, .plus, 2⟩,
   ⟨.twiddle, 1, .minus, 1⟩, ⟨.twiddle, 2, .minus, 2⟩,
   ⟨.plus, 1, .concat, 1⟩, ⟨.minus, 1, .concat, 2⟩]

def normalizationWires (path : WiringPath) : List Wire :=
  match path with
  | .floatPass => [⟨.shift, 1, .terminator, 1⟩, ⟨.concat, 1, .expand, 1⟩]
  | .staticKeep => [⟨.shift, 1, .terminator, 1⟩, ⟨.concat, 1, .convert, 1⟩,
      ⟨.convert, 1, .expand, 1⟩]
  | .staticHalf => [⟨.shift, 1, .terminator, 1⟩, ⟨.concat, 1, .scale, 1⟩,
      ⟨.scale, 1, .convert, 1⟩, ⟨.convert, 1, .expand, 1⟩]
  | .dynamicDirect | .dynamicDelayed =>
    (if path = .dynamicDelayed then
       [⟨.shift, 1, .shiftDelay, 1⟩, ⟨.shiftDelay, 1, .shiftReplicate, 1⟩]
     else [⟨.shift, 1, .shiftReplicate, 1⟩]) ++
    [⟨.concat, 1, .normalize0, 1⟩, ⟨.concat, 1, .scale, 1⟩,
     ⟨.scale, 1, .normalize1, 1⟩, ⟨.shiftReplicate, 1, .mux, 1⟩,
     ⟨.normalize0, 1, .mux, 2⟩, ⟨.normalize1, 1, .mux, 3⟩,
     ⟨.mux, 1, .convert, 1⟩, ⟨.convert, 1, .expand, 1⟩]

def overflowWires (path : WiringPath) : List Wire :=
  if path = .floatPass then [⟨.zero, 1, .overflowOut, 1⟩]
  else [⟨.convert, 2, .munge, 1⟩, ⟨.zero, 1, .relational, 1⟩,
        ⟨.munge, 1, .relational, 2⟩, ⟨.relational, 1, .overflowOut, 1⟩]

def controlWires (async : Bool) : List Wire :=
  [⟨.twiddle, 3, .delaySync, 1⟩, ⟨.delaySync, 1, .syncOut, 1⟩] ++
    if async then [⟨.twiddle, 4, .delayValid, 1⟩, ⟨.delayValid, 1, .validOut, 1⟩] else []

def generatedWires (path : WiringPath) (async : Bool) : List Wire :=
  arithmeticWires async ++ normalizationWires path ++
  [⟨.expand, 1, .plusOut, 1⟩, ⟨.expand, 2, .minusOut, 1⟩] ++
  overflowWires path ++ controlWires async

def circuitWires (c : Config) : List Wire := generatedWires (wiringPath c) c.source.async

def circuitNodes (c : Config) : List Node := generatedNodes (wiringPath c) c.source.async

/-- The renderer and execution consume this same resolved child configuration. -/
structure Circuit where
  config : Config

def compileCircuit (c : Config) : Circuit := ⟨c⟩

def Circuit.nodes (c : Circuit) : List Node := circuitNodes c.config

def Circuit.wires (c : Circuit) : List Wire := circuitWires c.config

def Circuit.execute (c : Circuit) (data : TwiddleEnvironment c.config.twiddle)
    (input : Nat → Input) : Nat → Output :=
  Casper.ButterflyDirectFamily.execute c.config data input

end Casper.ButterflyDirectFamily
