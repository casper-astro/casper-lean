import CasperLean.Blocks.CoeffGenFamilyConfig
import CasperLean.Blocks.CosinFamilyResolved
import CasperLean.Blocks.FeedbackOscFamily

/-!
Executable composition of the generated `coeff_gen` drawings at
`xzackli/mlib_devel@6989d899ee09873333fdad1b6c182869bcfa027f`:
- static singleton constants (fixed, wide split fixed > 53 bits, or floating);
- lookup tables via either the accepted `CosinFamily` interpreter or the
  explicit lookup ROM/RAM path (`vlen == 2` or wide unshared full table);
- feedback oscillators via the accepted `FeedbackOsc` interpreter, with exact
  fixed-to-floating `Convert` stages (`osc_float1`/`osc_float2`) and aligned
  `osc_misc_delay` when `floating_point` is enabled (CASPER-050).

Resolved frontend data is explicit: bounded static Constant words, finite dyadic
`cosin` coefficient evaluations, bounded explicit-table ROM/RAM words, rotation
Constant codes, and dyadic reference values. No field of `ResolvedData` asserts
an output law or a child-correctness proposition.
-/
namespace Casper.CoeffGenFamily

open Casper.Blocks

structure Input where
  reset : Bool := false
  enable : Bool := true
  misc : Nat := 0
  deriving DecidableEq, Repr, Inhabited

def modulus (bits : Nat) : Nat := 2 ^ bits

def enabled (async : Bool) (u : Input) : Bool := !async || u.enable

/-- A scalar Xilinx Counter represented by its initialized register transition. -/
def counter (bits : Nat) (async : Bool) (input : Nat → Input) : Nat → Nat
  | 0 => 0
  | t + 1 => if (input t).reset then 0 else
      if enabled async (input t) then (counter bits async input t + 1) % modulus bits
      else counter bits async input t

/-- Input-event identity since the most recent reset. Payloads play no role. -/
def events (async : Bool) (input : Nat → Input) : Nat → List Nat
  | 0 => []
  | t + 1 => if (input t).reset then [] else
      if enabled async (input t) then events async input t ++ [t]
      else events async input t

def counterSpec (bits : Nat) (async : Bool) (input : Nat → Input) (t : Nat) : Nat :=
  (events async input t).length % modulus bits

def bit (b : Bool) : Nat := if b then 1 else 0

/-- Source Concat puts enable above the inherited misc payload. -/
def sideband (p : Parameters) (miscWidth : Nat) (u : Input) : Nat :=
  if p.async then
    if p.misc then bit u.enable * modulus miscWidth + u.misc % modulus miscWidth
    else bit u.enable
  else if p.misc then u.misc % modulus miscWidth else bit u.reset

def validBit (p : Parameters) (miscWidth value : Nat) : Bool :=
  if p.misc then value / modulus miscWidth != 0 else value != 0

def miscBits (miscWidth value : Nat) : Nat := value % modulus miscWidth

structure ComplexWord where
  realBits : Nat
  imaginaryBits : Nat
  componentWidth : Nat
  binaryPoint : Int
  format : CosinFamily.Format
  realOrigin : Option Nat
  imaginaryOrigin : Option Nat
  deriving DecidableEq, Repr

/-- `ri_to_c`: real occupies the upper component, imaginary the lower. -/
def ComplexWord.packed (w : ComplexWord) : Nat :=
  w.realBits * modulus w.componentWidth + w.imaginaryBits

structure Output where
  coefficient : Option ComplexWord
  dvalid : Option Bool
  misc : Option Nat
  deriving DecidableEq, Repr

structure ResolvedData where
  staticWords : (c : StaticConfig) → Fin (modulus c.width) × Fin (modulus c.width)
  tableValues : CosinFamily.Coefficients
  explicitWords : (c : LookupConfig) → Nat → Fin (modulus c.outputWidth) × Fin (modulus c.outputWidth)
  rotation : OscConfig → FeedbackOsc.ComplexCode
  referenceValues : OscConfig → Nat → Nat × FeedbackOsc.ComplexCode

/-- Fixed singleton pre-Constant rounding request (`coeff_gen_init.m:185-186`). -/
def staticScaled (c : StaticConfig) (sample : Rat) : Rat :=
  sample * powTwo ((c.width : Int) - 1)

def staticRoundedInteger (c : StaticConfig) (sample : Rat) : Int :=
  let x := staticScaled c sample
  FeedbackOsc.nearest (decide (0 ≤ x.num)) x.num (x.den : Int)

def staticRequestedValue (c : StaticConfig) (sample : Rat) : Rat :=
  (staticRoundedInteger c sample : Rat) / powTwo ((c.width : Int) - 1)

/-- Positive signed rail `1 - 2^(1 - width)` clamped in `coeff_gen_init.m:197-198`
(CASPER-053 fix). -/
def staticPositiveRail (width : Nat) : Rat :=
  1 - powTwo (1 - (width : Int))

def staticClampedRequestedValue (c : StaticConfig) (sample : Rat) : Rat :=
  if staticPositiveRail c.width ≤ staticRequestedValue c sample then
    staticPositiveRail c.width
  else staticRequestedValue c sample

/-- Exact 32-bit split used by `draw_wide_constant` (`coeff_gen_init.m:662-663`),
`packed_rom_init_vector.m:8-9`, and `unsigned_coeff_rom.m:12-13` (CASPER-007 & CASPER-053). -/
def splitWord32 (word : Nat) : Nat × Nat :=
  (word / modulus 32, word % modulus 32)

def joinWord32 (high low : Nat) : Nat :=
  high * modulus 32 + low

def packedWidth (word : ComplexWord) : Nat := 2 * word.componentWidth
def packedBinaryPoint (_word : ComplexWord) : Int := 0
def packedSigned (_word : ComplexWord) : Bool := false

/-- Static singleton output: preserves `c.format` (`.fixed`, `.single`, or
`.custom`) and sets `binaryPoint = 0` in floating mode (CASPER-052 fix). -/
def staticOutput (c : StaticConfig) (data : ResolvedData) (miscWidth : Nat)
    (input : Nat → Input) (t : Nat) : Output :=
  let words := data.staticWords c
  { coefficient := some
      { realBits := words.1.val, imaginaryBits := words.2.val,
        componentWidth := c.width,
        binaryPoint := if c.format = .fixed then (c.width : Int) - 1 else 0,
        format := c.format, realOrigin := none, imaginaryOrigin := none }
    dvalid := if c.source.async then some (input t).enable else none
    misc := if c.source.misc then some ((input t).misc % modulus miscWidth) else none }

def lookupAddressFrom (c : LookupConfig) (count : Nat) : Nat :=
  let upper := count / modulus c.stepPeriod % modulus c.tableBits
  if c.reverseAddress then reverseBits c.tableBits upper else upper

def lookupAddress (c : LookupConfig) (input : Nat → Input) (t : Nat) : Nat :=
  lookupAddressFrom c (counter (c.tableBits + c.stepPeriod) c.source.async input t)

def lookupAddressSpec (c : LookupConfig) (input : Nat → Input) (t : Nat) : Nat :=
  lookupAddressFrom c (counterSpec (c.tableBits + c.stepPeriod) c.source.async input t)

def lookupInputsFor (child : CosinFamily.Config) (c : LookupConfig) (miscWidth : Nat)
    (input : Nat → Input) : CosinFamily.Inputs Nat := fun port t =>
  CosinFamily.constantInputs child (sideband c.source miscWidth (input t))
    (lookupAddress c input t) port t

def lookupInputsSpecFor (child : CosinFamily.Config) (c : LookupConfig) (miscWidth : Nat)
    (input : Nat → Input) : CosinFamily.Inputs Nat := fun port t =>
  CosinFamily.constantInputs child (sideband c.source miscWidth (input t))
    (lookupAddressSpec c input t) port t

def joinLookup (real imaginary : Option CosinFamily.DataOutput) : Option ComplexWord := do
  let re ← real
  let im ← imaginary
  return ⟨re.bits, im.bits, re.width, re.binaryPoint, re.format, re.dataOrigin, im.dataOrigin⟩

def explicitLookupAt (c : LookupConfig) (data : ResolvedData) (miscWidth : Nat)
    (addrFn : Nat → Nat) (input : Nat → Input) (fmt : CosinFamily.Format)
    (width latency : Nat) (t : Nat) : Output :=
  let bp : Int := if fmt = .fixed then (width : Int) - 1 else 0
  if t < latency then
    { coefficient := some
        { realBits := 0, imaginaryBits := 0, componentWidth := width,
          binaryPoint := bp, format := fmt, realOrigin := none, imaginaryOrigin := none }
      dvalid := if c.source.async then some false else none
      misc := if c.source.misc then some 0 else none }
  else
    let src := t - latency
    let words := data.explicitWords c (addrFn src)
    let sb := sideband c.source miscWidth (input src)
    { coefficient := some
        { realBits := words.1.val, imaginaryBits := words.2.val, componentWidth := width,
          binaryPoint := bp, format := fmt, realOrigin := some src, imaginaryOrigin := some src }
      dvalid := if c.source.async then some (validBit c.source miscWidth sb) else none
      misc := if c.source.misc then some (miscBits miscWidth sb) else none }

def lookupOutput (c : LookupConfig) (data : ResolvedData) (miscWidth : Nat)
    (input : Nat → Input) (t : Nat) : Output :=
  match c.mode with
  | .cosin _ _ child _ =>
      let drawing := CosinFamily.generate child (CosinFamily.constructedImages child data.tableValues)
      let childInput := lookupInputsFor child c miscWidth input
      let misc := CosinFamily.miscOutput drawing childInput 0 t
      { coefficient := joinLookup
          (CosinFamily.dataOutput drawing childInput false t)
          (CosinFamily.dataOutput drawing childInput true t)
        dvalid := if c.source.async then misc.map (fun x => validBit c.source miscWidth x.value) else none
        misc := if c.source.misc then misc.map (fun x => miscBits miscWidth x.value) else none }
  | .explicit _ _ _ _ fmt width _ _ _ _ bramL addrD =>
      explicitLookupAt c data miscWidth (lookupAddress c input) input fmt width (addrD + bramL) t

/-- Independent indexed child specifications plus independently counted input
events. Contains no generated drawing, register evaluator, or run. -/
def lookupSpecification (c : LookupConfig) (data : ResolvedData) (miscWidth : Nat)
    (input : Nat → Input) (t : Nat) : Output :=
  match c.mode with
  | .cosin _ _ child _ =>
      let images := CosinFamily.constructedImages child data.tableValues
      let childInput := lookupInputsSpecFor child c miscWidth input
      let misc := CosinFamily.miscSpec child childInput 0 t
      { coefficient := joinLookup
          (CosinFamily.dataSpec child images childInput false t)
          (CosinFamily.dataSpec child images childInput true t)
        dvalid := if c.source.async then misc.map (fun x => validBit c.source miscWidth x.value) else none
        misc := if c.source.misc then misc.map (fun x => miscBits miscWidth x.value) else none }
  | .explicit _ _ _ _ fmt width _ _ _ _ bramL addrD =>
      explicitLookupAt c data miscWidth (lookupAddressSpec c input) input fmt width (addrD + bramL) t

def oscillatorEnable (c : OscConfig) (input : Nat → Input) (t : Nat) : Bool :=
  if c.stepPeriod = 0 then enabled c.source.async (input t)
  else enabled c.source.async (input t) &&
    counter c.stepPeriod c.source.async input t == modulus c.stepPeriod - 1

def oscillatorEnableSpec (c : OscConfig) (input : Nat → Input) (t : Nat) : Bool :=
  if c.stepPeriod = 0 then enabled c.source.async (input t)
  else enabled c.source.async (input t) &&
    counterSpec c.stepPeriod c.source.async input t == modulus c.stepPeriod - 1

def oscillatorInputs (c : OscConfig) (miscWidth : Nat) (input : Nat → Input) :
    Nat → FeedbackOsc.ClockInput := fun t =>
  { sync := (input t).reset, enable := oscillatorEnable c input t,
    misc := sideband c.source miscWidth (input t) }

def oscillatorInputsSpec (c : OscConfig) (miscWidth : Nat) (input : Nat → Input) :
    Nat → FeedbackOsc.ClockInput := fun t =>
  { sync := (input t).reset, enable := oscillatorEnableSpec c input t,
    misc := sideband c.source miscWidth (input t) }

/-- `doubles2unsigned` nearest-away reference quantization and saturation. -/
def oscillatorReferences (c : OscConfig) (data : ResolvedData) (address : Nat) :
    FeedbackOsc.ComplexCode :=
  let sample := data.referenceValues c address
  FeedbackOsc.referenceCode c.child.parameters.nBits.toNat sample.1 sample.2

def oscillatorClock (c : OscConfig) (data : ResolvedData) : FeedbackOsc.ClockConfig :=
  FeedbackOsc.toClockConfig c.child (data.rotation c) (oscillatorReferences c data)

def oscillatorTotalLatency (c : OscConfig) (data : ResolvedData) : Nat :=
  (oscillatorClock c data).outputLatency + c.extraConvertLatency

def oscillatorTrace (c : OscConfig) (data : ResolvedData) (miscWidth : Nat)
    (input : Nat → Input) : Nat → FeedbackOsc.ClockFrame :=
  FeedbackOsc.clockTrace (oscillatorClock c data) (oscillatorInputs c miscWidth input)

/-- Parent terminates child valid; its own valid comes from the original enable
bit carried through child misc, including StepPeriod stalls. When `floating_point`
is enabled (CASPER-050 fix), `osc_float1`/`osc_float2` convert the signed fixed
oscillator components via `CosinFamily.fixedToFloat` with `conv_latency` delay
and `osc_misc_delay` aligns the sideband path by the same `conv_latency`. -/
def oscillatorPublic (c : OscConfig) (data : ResolvedData) (miscWidth : Nat)
    (trace : Nat → FeedbackOsc.ClockFrame) (t : Nat) : Output :=
  let fixedWidth := (oscillatorClock c data).nBits
  let baseLatency := (oscillatorClock c data).outputLatency
  let extra := c.extraConvertLatency
  let totalLat := baseLatency + extra
  if c.outputFormat = .fixed then
    let f := trace t
    { coefficient := some
        { realBits := (FeedbackOsc.unsigned fixedWidth f.coeff.re).toNat,
          imaginaryBits := (FeedbackOsc.unsigned fixedWidth f.coeff.im).toNat,
          componentWidth := fixedWidth, binaryPoint := (fixedWidth : Int) - 1,
          format := .fixed,
          realOrigin := if t < baseLatency then none else some (t - baseLatency),
          imaginaryOrigin := if t < baseLatency then none else some (t - baseLatency) }
      dvalid := if c.source.async then some (validBit c.source miscWidth f.miscOut.toNat) else none
      misc := if c.source.misc then some (miscBits miscWidth f.miscOut.toNat) else none }
  else
    let reBits :=
      if t < extra then 0
      else CosinFamily.fixedToFloat fixedWidth ((fixedWidth : Int) - 1)
        c.outputExpWidth c.outputFracWidth
        (FeedbackOsc.unsigned fixedWidth (trace (t - extra)).coeff.re).toNat
    let imBits :=
      if t < extra then 0
      else CosinFamily.fixedToFloat fixedWidth ((fixedWidth : Int) - 1)
        c.outputExpWidth c.outputFracWidth
        (FeedbackOsc.unsigned fixedWidth (trace (t - extra)).coeff.im).toNat
    let sb : Nat := if t < extra then 0 else (trace (t - extra)).miscOut.toNat
    { coefficient := some
        { realBits := reBits, imaginaryBits := imBits,
          componentWidth := c.outputWidth, binaryPoint := 0,
          format := c.outputFormat,
          realOrigin := if t < totalLat then none else some (t - totalLat),
          imaginaryOrigin := if t < totalLat then none else some (t - totalLat) }
      dvalid := if c.source.async then some (validBit c.source miscWidth sb) else none
      misc := if c.source.misc then some (miscBits miscWidth sb) else none }

def execute (c : Config) (data : ResolvedData) (miscWidth : Nat)
    (input : Nat → Input) (t : Nat) : Output :=
  match c with
  | .constant c => staticOutput c data miscWidth input t
  | .lookup c => lookupOutput c data miscWidth input t
  | .oscillator c => oscillatorPublic c data miscWidth
      (oscillatorTrace c data miscWidth input) t

def run (c : Config) (data : ResolvedData) (miscWidth : Nat)
    (input : Nat → Input) (horizon : Nat) : List Output :=
  (List.range (horizon + 1)).map (execute c data miscWidth input)

def runResolved (p : Parameters) (data : ResolvedData) (miscWidth : Nat)
    (input : Nat → Input) (horizon : Nat) : List Output :=
  match resolve p with
  | .ready c => run c data miscWidth input horizon
  | _ => []

def StaticContract (c : StaticConfig) (data : ResolvedData) (miscWidth : Nat)
    (input : Nat → Input) (output : Nat → Output) : Prop :=
  ∀ t, ∃ word, (output t).coefficient = some word ∧
    word.realBits = (data.staticWords c).1.val ∧
    word.imaginaryBits = (data.staticWords c).2.val ∧
    word.componentWidth = c.width ∧
    word.binaryPoint = (if c.format = .fixed then (c.width : Int) - 1 else 0) ∧
    word.format = c.format ∧ word.realOrigin = none ∧ word.imaginaryOrigin = none ∧
    (output t).dvalid = (if c.source.async then some (input t).enable else none) ∧
    (output t).misc = (if c.source.misc then some ((input t).misc % modulus miscWidth) else none)

/-- A relational public specification for every represented source branch. -/
def FamilyContract (c : Config) (data : ResolvedData) (miscWidth : Nat)
    (input : Nat → Input) (output : Nat → Output) : Prop :=
  match c with
  | .constant c => StaticContract c data miscWidth input output
  | .lookup c => ∀ t, output t = lookupSpecification c data miscWidth input t
  | .oscillator c => ∃ trace,
      FeedbackOsc.ClockContract (oscillatorClock c data)
        (oscillatorInputsSpec c miscWidth input) trace ∧
      FeedbackOsc.CoefficientContract (oscillatorClock c data)
        (oscillatorInputsSpec c miscWidth input) trace ∧
      ∀ t, output t = oscillatorPublic c data miscWidth trace t

end Casper.CoeffGenFamily
