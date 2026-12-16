import CasperLean.Blocks.ButterflyDirectFamilyChildren
import CasperLean.Blocks.ButterflyDirectFamilyPipeline
import CasperLean.Blocks.TwiddleGeneralFamilyContract
import CasperLean.Blocks.TwiddleStageTwoCompleteContract
import CasperLean.Blocks.BusAddsubFamilyPacking

/-!
Concrete source-selected twiddle execution. The two nonarithmetic children are
wire/register networks. Fixed singleton one swaps the complex fields and
uses signed saturating negation. Its floating counterpart takes the general
child’s bitwise sign inversion route. Both preserve packet provenance.

Packed stage-two words are decoded and encoded in source MSB-first complex-lane
order. Separate real/imaginary event tags survive the boundary. General-child
arithmetic failures remain explicit observations, not invented hardware flags.
An optional value denotes model fill; the outer optional valid signal denotes
whether the source generated an asynchronous-valid port.
-/
namespace Casper.ButterflyDirectFamily

structure Input where
  ai : Nat := 0
  bi : Nat := 0
  sync : Bool := false
  enable : Bool := true
  shift : Bool := false
  deriving DecidableEq, Repr, Inhabited

def TwiddleEnvironment : TwiddleConfig → Type
  | .general _ => Casper.CoeffGenFamily.ResolvedData
  | _ => Unit

inductive TwiddleFault where
  | multiplier (reason : Casper.BusMultFamily.EvalError)
  | conversion
  deriving DecidableEq, Repr

structure TwiddleOutput where
  a : Option Nat := none
  b : Option Nat := none
  sync : Option Bool := none
  valid : Option (Option Bool) := none
  aOrigin : Option Nat := none
  bRealOrigin : Option Nat := none
  bImagOrigin : Option Nat := none
  fault : Option TwiddleFault := none
  deriving DecidableEq, Repr, Inhabited

/-- All inherited-width wire signals and their physical source event travel
through the same free-running register bank. Enable is payload, not a stall. -/
def wireTwiddleObservation (async : Bool) (event : Option (Event Input)) : TwiddleOutput :=
  { a := event.map (fun e => e.value.ai)
    b := event.map (fun e => e.value.bi)
    sync := event.map (fun e => e.value.sync)
    valid := if async then some (event.map (fun e => e.value.enable)) else none
    aOrigin := event.map (·.origin)
    bRealOrigin := event.map (·.origin)
    bImagOrigin := event.map (·.origin) }

def executeWireTwiddle (async : Bool) (delay : Nat) (input : Nat → Input)
    (t : Nat) : TwiddleOutput :=
  wireTwiddleObservation async (pipeline delay (tag input) none t)

/-- This specification uses direct clock subtraction and no register
interpreter. No width change or arithmetic operation exists in these children. -/
def wireTwiddleSpecification (async : Bool) (delay : Nat) (input : Nat → Input)
    (t : Nat) : TwiddleOutput :=
  wireTwiddleObservation async
    (if delay ≤ t then some ⟨t - delay, input (t - delay)⟩ else none)

theorem wire_twiddle_contract (async : Bool) (delay : Nat) (input : Nat → Input)
    (t : Nat) :
    executeWireTwiddle async delay input t = wireTwiddleSpecification async delay input t := by
  simp only [executeWireTwiddle, pipeline_contract, clockSpecification,
    wireTwiddleSpecification, tag]

theorem wire_twiddle_delivery (async : Bool) (delay : Nat) (input : Nat → Input)
    (event : Nat) : executeWireTwiddle async delay input (event + delay) =
      wireTwiddleObservation async (some ⟨event, input event⟩) := by
  rw [executeWireTwiddle, event_delivery]

theorem wire_twiddle_startup (async : Bool) (delay : Nat) (input : Nat → Input)
    (t : Nat) (h : t < delay) :
    executeWireTwiddle async delay input t = wireTwiddleObservation async none := by
  rw [executeWireTwiddle, pipeline_startup delay (tag input) none t h]

/-- The even component is real and the following odd component is imaginary.
Ascending component indices occupy descending positions in the packed bus. -/
def stageFieldOfIndex (c : Casper.TwiddleStage2.Config) (index : Fin (2 * c.lanes)) :
    Fin c.lanes × Bool :=
  (⟨index.val / 2, by have hi := index.isLt; omega⟩, decide (index.val % 2 = 1))

theorem stage_field_index (c : Casper.TwiddleStage2.Config) (index : Fin (2 * c.lanes)) :
    Casper.TwiddleStage2.fieldIndex (stageFieldOfIndex c index) = index.val := by
  have hm := Nat.mod_lt index.val (show 0 < 2 by decide)
  by_cases h : index.val % 2 = 1
  · simp [stageFieldOfIndex, Casper.TwiddleStage2.fieldIndex, h]
    omega
  · simp [stageFieldOfIndex, Casper.TwiddleStage2.fieldIndex, h]
    omega

theorem stage_field_roundtrip (c : Casper.TwiddleStage2.Config)
    (field : Fin c.lanes × Bool) :
    stageFieldOfIndex c
      ⟨Casper.TwiddleStage2.fieldIndex field, Casper.TwiddleStage2.fieldIndex_bound field⟩ =
      field := by
  apply Casper.TwiddleStage2.fieldIndex_injective
  exact stage_field_index c _

def stageWidths (c : Casper.TwiddleStage2.Config) : List Nat :=
  List.replicate (2 * c.lanes) (c.widthTail + 1)

def stageWordCodes (c : Casper.TwiddleStage2.Config)
    (bus : Casper.TwiddleStage2.Bus c) : List Nat :=
  List.ofFn fun i : Fin (2 * c.lanes) =>
    Casper.TwiddleStage2.pack (bus (stageFieldOfIndex c i))

def stageWordList (c : Casper.TwiddleStage2.Config)
    (bus : Casper.TwiddleStage2.Bus c) : List Casper.BusMultFamily.Word :=
  (stageWordCodes c bus).map fun bits => ⟨c.widthTail + 1, bits⟩

def stageEncode (c : Casper.TwiddleStage2.Config)
    (bus : Casper.TwiddleStage2.Bus c) : Nat :=
  (Casper.BusMultFamily.packWords (stageWordList c bus)).bits

theorem stage_slice_bound (c : Casper.TwiddleStage2.Config) (bits : Nat)
    (field : Fin c.lanes × Bool) :
    Casper.BusAddsubFamily.Packing.slice (stageWidths c) bits
        (Casper.TwiddleStage2.fieldIndex field) < 2 * Casper.TwiddleStage2.half c.widthTail := by
  have hi : Casper.TwiddleStage2.fieldIndex field < (stageWidths c).length := by
    simpa [stageWidths] using Casper.TwiddleStage2.fieldIndex_bound field
  have h := Casper.BusAddsubFamily.Packing.slice_bound (stageWidths c) bits
    (Casper.TwiddleStage2.fieldIndex field) hi
  have hw : (stageWidths c).getD (Casper.TwiddleStage2.fieldIndex field) 0 =
      c.widthTail + 1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    simp [stageWidths]
  rw [hw, ← Casper.TwiddleStage2.word_modulus] at h
  exact h

def stageDecode (c : Casper.TwiddleStage2.Config) (bits : Nat) :
    Casper.TwiddleStage2.Bus c := fun field =>
  Casper.TwiddleStage2.unpack
    ⟨Casper.BusAddsubFamily.Packing.slice (stageWidths c) bits
      (Casper.TwiddleStage2.fieldIndex field), stage_slice_bound c bits field⟩

/-- The accepted exact MSB-first slicing primitive supplies every signed word.
Both the sign bit and the low payload are covered by the scalar round trip. -/
theorem stage_decode_field (c : Casper.TwiddleStage2.Config) (bits : Nat)
    (field : Fin c.lanes × Bool) :
    Casper.TwiddleStage2.pack (stageDecode c bits field) =
      Casper.BusAddsubFamily.Packing.slice (stageWidths c) bits
        (Casper.TwiddleStage2.fieldIndex field) := by
  exact Casper.TwiddleStage2.pack_unpack _

theorem uniform_packing_width (count width : Nat) :
    Casper.BusAddsubFamily.Packing.width (List.replicate count width) = count * width := by
  induction count with
  | zero => simp
  | succ count ih =>
      simp [List.replicate_succ, ih,
        Nat.succ_mul, Nat.add_comm]

theorem uniform_word_width (width : Nat) (words : List Nat) :
    (Casper.BusMultFamily.packWords (words.map fun bits => ⟨width, bits⟩)).width =
      words.length * width := by
  induction words with
  | nil => simp [Casper.BusMultFamily.packWords]
  | cons word words ih =>
      simp [Casper.BusMultFamily.packWords, ih, Nat.succ_mul, Nat.add_comm]

/-- The accepted multiplier and add/sub packing APIs encode the same ordered
uniform-width list; this bridge contains no arithmetic or temporal premise. -/
theorem uniform_packing_bridge (width : Nat) (words : List Nat) :
    (Casper.BusMultFamily.packWords (words.map fun bits => ⟨width, bits⟩)).bits =
      Casper.BusAddsubFamily.Packing.pack (List.replicate words.length width) words := by
  induction words with
  | nil => rfl
  | cons word words ih =>
      simp [Casper.BusMultFamily.packWords, Casper.BusAddsubFamily.Packing.pack,
        List.replicate_succ, uniform_word_width, uniform_packing_width, ih]

theorem stage_packing_bridge (c : Casper.TwiddleStage2.Config)
    (bus : Casper.TwiddleStage2.Bus c) :
    stageEncode c bus = Casper.BusAddsubFamily.Packing.pack (stageWidths c)
      (stageWordCodes c bus) := by
  simpa [stageEncode, stageWordList, stageWidths, stageWordCodes] using
    uniform_packing_bridge (c.widthTail + 1) (stageWordCodes c bus)

theorem stage_decoded_codes (c : Casper.TwiddleStage2.Config) (bits : Nat) :
    stageWordCodes c (stageDecode c bits) =
      Casper.BusAddsubFamily.Packing.unpack (stageWidths c) bits := by
  apply List.ext_getElem
  · simp [stageWordCodes, stageWidths]
  · intro i hleft hright
    simp only [stageWordCodes, List.getElem_ofFn]
    rw [stage_decode_field, stage_field_index]
    simp [Casper.BusAddsubFamily.Packing.slice, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hright]

theorem stage_encode_decode (c : Casper.TwiddleStage2.Config) (bits : Nat) :
    stageEncode c (stageDecode c bits) =
      bits % 2 ^ (2 * c.lanes * (c.widthTail + 1)) := by
  rw [stage_packing_bridge, stage_decoded_codes, Casper.BusAddsubFamily.Packing.pack_unpack]
  rw [stageWidths, uniform_packing_width]

theorem stage_packed_width (c : Casper.TwiddleStage2.Config)
    (bus : Casper.TwiddleStage2.Bus c) :
    (Casper.BusMultFamily.packWords (stageWordList c bus)).width =
      2 * c.lanes * (c.widthTail + 1) := by
  unfold stageWordList
  rw [uniform_word_width]
  simp [stageWordCodes]

theorem stage_encode_contract (c : Casper.TwiddleStage2.Config)
    (bus : Casper.TwiddleStage2.Bus c) :
    stageEncode c bus = Casper.BusMultFamily.packedBitsSpec (stageWordList c bus) := by
  simp only [stageEncode, Casper.BusMultFamily.packWords_contract,
    Casper.BusMultFamily.packWordsSpec]

theorem stage_encode_bounded (c : Casper.TwiddleStage2.Config)
    (bus : Casper.TwiddleStage2.Bus c) :
    stageEncode c bus < 2 ^ (Casper.BusMultFamily.packWords (stageWordList c bus)).width :=
  Casper.BusMultFamily.packWords_bounded _

def stageHistory (c : Casper.TwiddleStage2.Config) (input : Nat → Input) :
    Casper.TwiddleStage2.History c :=
  { ai := fun t => stageDecode c (input t).ai
    bi := fun t => stageDecode c (input t).bi
    sync := fun t => (input t).sync
    valid := fun t => (input t).enable }

def stageObservation (c : Casper.TwiddleStage2.Config)
    (output : Casper.TwiddleStage2.Cycle c) : TwiddleOutput :=
  { a := output.ao.map (fun e => stageEncode c e.payload)
    b := output.bwo.map (fun e => stageEncode c e.data)
    sync := output.syncOut.map (·.payload)
    valid := if c.raw.async then some (output.dvo.map (·.payload)) else none
    aOrigin := output.ao.map (·.event)
    bRealOrigin := output.bwo.map (·.realEvent)
    bImagOrigin := output.bwo.map (·.imagEvent) }

def generalInputs (input : Nat → Input) : Nat → Casper.TwiddleGeneralFamily.Input :=
  fun t => ⟨(input t).ai, (input t).bi, (input t).sync, (input t).enable⟩

def generalWord : Casper.TwiddleGeneralFamily.DataResult → Option Nat
  | .word w => some w.bits
  | .multiplierError _ => none
  | .conversionError => none

def generalFault : Casper.TwiddleGeneralFamily.DataResult → Option TwiddleFault
  | .word _ => none
  | .multiplierError reason => some (.multiplier reason)
  | .conversionError => some .conversion

/-- Source provenance may be absent while the accepted coefficient oscillator
already exposes an initial physical word. Such a word is not deleted here. -/
def generalObservation (c : Casper.TwiddleGeneralFamily.Config)
    (data : Casper.CoeffGenFamily.ResolvedData) (t : Nat)
    (output : Casper.TwiddleGeneralFamily.Output) : TwiddleOutput :=
  { a := output.ao
    b := output.bwo.bind (fun e => generalWord e.value)
    sync := output.sync
    valid := output.dvalid
    aOrigin := if Casper.TwiddleGeneralFamily.totalDataLatency c data ≤ t then
      output.ao.map (fun _ => t - Casper.TwiddleGeneralFamily.totalDataLatency c data)
      else none
    bRealOrigin := output.bwo.bind (Casper.TwiddleGeneralFamily.inputOrigin c data)
    bImagOrigin := output.bwo.bind (Casper.TwiddleGeneralFamily.inputOrigin c data)
    fault := output.bwo.bind (fun e => generalFault e.value) }

/-- Input munge and splitter give the even-indexed (real) fields to the
signed negate. The low component (imaginary) is delayed unchanged. -/
def fixedReal (tail bits : Nat) : TwiddleStage2.Word tail :=
  TwiddleStage2.unpack ⟨bits % (2 * TwiddleStage2.half tail),
    Nat.mod_lt _ (Nat.mul_pos (by decide) (TwiddleStage2.half_pos tail))⟩

def fixedLane (p : Parameters) (bits lane : Nat) : BusMultFamily.Word :=
  let w := p.inputBitWidth.toNat
  let shift := 2 * w * (p.nInputs.toNat - lane - 1)
  let real := fixedReal (w - 1) (bits / 2 ^ (shift + w))
  let imag := (bits / 2 ^ shift) % 2 ^ w
  ⟨2 * w, imag * 2 ^ w + TwiddleStage2.pack (TwiddleStage2.satNeg real)⟩

def fixedWord (p : Parameters) (bits : Nat) : Nat :=
  (BusMultFamily.packWords ((List.range p.nInputs.toNat).map (fixedLane p bits))).bits

/-- MSB-first output lanes, with real signed integer negation saturated
before encoding. Every lane retains its original binary point. -/
def fixedWordSpec (p : Parameters) (bits : Nat) : Nat :=
  let w := p.inputBitWidth.toNat
  (BusMultFamily.packWordsSpec ((List.range p.nInputs.toNat).map fun i =>
    let off := 2 * w * (p.nInputs.toNat - 1 - i)
    ⟨2 * w, (bits / 2 ^ off % 2 ^ w) * 2 ^ w +
      TwiddleStage2.pack (TwiddleStage2.fixedSpecWord
        (fixedReal (w - 1) (bits / 2 ^ (off + w))))⟩)).bits

theorem fixed_rotation_contract (p : Parameters) (bits : Nat) :
    fixedWord p bits = fixedWordSpec p bits := by
  unfold fixedWord fixedWordSpec
  rw [BusMultFamily.packWords_contract]
  congr 2
  apply List.map_congr_left
  intro i _
  have h : p.nInputs.toNat - i - 1 = p.nInputs.toNat - 1 - i := by omega
  simp only [fixedLane, h, TwiddleStage2.satNeg_word_contract]

def rotateFixed (p : Parameters) (w : TwiddleOutput) : TwiddleOutput :=
  { w with b := w.b.map (fixedWord p) }

def fixedCoeffOne (p : Parameters) (delay : Nat) (input : Nat → Input) (t : Nat) : TwiddleOutput :=
  rotateFixed p (executeWireTwiddle p.async delay input t)

def fixedCoeffOneSpecification (p : Parameters) (delay : Nat) (input : Nat → Input)
    (t : Nat) : TwiddleOutput :=
  let w := wireTwiddleSpecification p.async delay input t
  { w with b := w.b.map (fixedWordSpec p) }

theorem fixed_coeff_one_contract (p : Parameters) (delay : Nat) (input : Nat → Input)
    (t : Nat) :
    fixedCoeffOne p delay input t = fixedCoeffOneSpecification p delay input t := by
  unfold fixedCoeffOne rotateFixed fixedCoeffOneSpecification
  rw [wire_twiddle_contract, funext (fixed_rotation_contract p)]

/-- The source packet comes from the delayed B lane. All public ports are
clocked together, even on an event whose enable bit is low. -/
def quarterObservation (c : TwiddleGeneralFamily.QuarterTurnConfig)
    (out : TwiddleGeneralFamily.Output) : TwiddleOutput :=
  { a := out.ao, b := out.bwo.bind (fun e => generalWord e.value)
    sync := out.sync, valid := if c.source.async then out.dvalid else none
    aOrigin := out.bwo.map (·.origin)
    bRealOrigin := out.bwo.map (·.origin)
    bImagOrigin := out.bwo.map (·.origin) }

def executeTwiddleFor (p : Parameters) :
    (twiddle : TwiddleConfig) → TwiddleEnvironment twiddle →
      (Nat → Input) → Nat → TwiddleOutput
  | .passThrough, _, input, t => executeWireTwiddle p.async 0 input t
  | .coeffZero delay, _, input, t => executeWireTwiddle p.async delay input t
  | .coeffOne delay, _, input, t => fixedCoeffOne p delay input t
  | .quarterTurn c, _, input, t =>
      quarterObservation c (TwiddleGeneralFamily.executeQuarterTurn c (generalInputs input) t)
  | .stageTwo c, _, input, t =>
      stageObservation c (Casper.TwiddleStage2.execute c (stageHistory c input) t)
  | .general c, data, input, t => generalObservation c data t
      (Casper.TwiddleGeneralFamily.execute c data (generalInputs input) t)

def executeTwiddle (c : Config) (data : TwiddleEnvironment c.twiddle)
    (input : Nat → Input) : Nat → TwiddleOutput :=
  executeTwiddleFor c.source c.twiddle data input

def twiddleLatencyFor : (twiddle : TwiddleConfig) → TwiddleEnvironment twiddle → Nat
  | .passThrough, _ => 0
  | .coeffZero delay, _ => delay
  | .coeffOne delay, _ => delay
  | .quarterTurn c, _ => TwiddleGeneralFamily.rotationLatency c
  | .stageTwo c, _ => c.total
  | .general c, data => Casper.TwiddleGeneralFamily.totalDataLatency c data

def twiddleLatency (c : Config) (data : TwiddleEnvironment c.twiddle) : Nat :=
  twiddleLatencyFor c.twiddle data

def twiddleAsyncFor (p : Parameters) : TwiddleConfig → Bool
  | .passThrough => p.async
  | .coeffZero _ => p.async
  | .coeffOne _ => p.async
  | .quarterTurn c => c.source.async
  | .stageTwo c => c.raw.async
  | .general c => c.source.async

/-- Clock geometry is independent of actual coefficient values. -/
def staticCoefficientLatency : CoeffGenFamily.Config → Nat
  | .constant _ => 0
  | .lookup q => CoeffGenFamily.lookupLatency q
  | .oscillator q =>
      (FeedbackOsc.toClockConfig q.child FeedbackOsc.zeroCode
        (fun _ => FeedbackOsc.zeroCode)).outputLatency + q.extraConvertLatency

def staticTwiddleLatency : TwiddleConfig → Nat
  | .passThrough => 0
  | .coeffZero delay => delay
  | .coeffOne delay => delay
  | .quarterTurn c => TwiddleGeneralFamily.rotationLatency c
  | .stageTwo c => c.total
  | .general c => staticCoefficientLatency c.coefficient +
      c.multiplier.dataDelay + TwiddleGeneralFamily.postMultiplierLatency c

theorem static_twiddle_latency (twiddle : TwiddleConfig) (data : TwiddleEnvironment twiddle) :
    staticTwiddleLatency twiddle = twiddleLatencyFor twiddle data := by
  cases twiddle <;> rfl

def selectLatency (c : Config) : Nat :=
  staticTwiddleLatency c.twiddle +
    ((effectiveAddLatency c.source).toNat + 2 * c.source.addPipeLatency.toNat)

def effectiveFanLatency (c : Config) : Nat := min (selectLatency c) c.fanLatency

theorem select_latency_exact (c : Config) (data : TwiddleEnvironment c.twiddle) :
    selectLatency c = twiddleLatency c data +
      ((effectiveAddLatency c.source).toNat + 2 * c.source.addPipeLatency.toNat) := by
  rw [selectLatency, static_twiddle_latency _ data]
  rfl

theorem fixed_coeff_one_delivery (p : Parameters) (delay : Nat) (input : Nat → Input)
    (event : Nat) :
    executeTwiddleFor p (.coeffOne delay) () input (event + delay) =
      { a := some (input event).ai, b := some (fixedWordSpec p (input event).bi)
        sync := some (input event).sync
        valid := if p.async then some (some (input event).enable) else none
        aOrigin := some event, bRealOrigin := some event, bImagOrigin := some event } := by
  simp [executeTwiddleFor, fixedCoeffOne, rotateFixed, wire_twiddle_delivery,
    wireTwiddleObservation, fixed_rotation_contract]

theorem stage_resolve_source (p : Casper.TwiddleStage2.Raw)
    (c : Casper.TwiddleStage2.Config) (h : Casper.TwiddleStage2.resolve p = .ready c) :
    c.raw = p := by
  unfold Casper.TwiddleStage2.resolve at h
  split at h
  · cases h
  · split at h
    · cases h
      rfl
    · cases h

theorem general_resolve_source (p : Casper.TwiddleGeneralFamily.Parameters)
    (c : Casper.TwiddleGeneralFamily.Config)
    (h : Casper.TwiddleGeneralFamily.resolve p = .ready c) : c.source = p := by
  unfold TwiddleGeneralFamily.resolve TwiddleGeneralFamily.resolveQuarterTurn
    TwiddleGeneralFamily.resolveAfterCoefficient TwiddleGeneralFamily.finish at h
  repeat' first | contradiction | (cases h; rfl) | split at h

theorem quarter_resolve_source (p : TwiddleGeneralFamily.Parameters)
    (c : TwiddleGeneralFamily.QuarterTurnConfig)
    (h : TwiddleGeneralFamily.resolve p = .quarterTurn c) : c.source = p := by
  unfold TwiddleGeneralFamily.resolve TwiddleGeneralFamily.resolveQuarterTurn
    TwiddleGeneralFamily.resolveAfterCoefficient TwiddleGeneralFamily.finish at h
  repeat' first | contradiction | (cases h; rfl) | split at h

/-- A ready child carries the actual parent asynchronous-port parameter. -/
theorem twiddle_ready_async (p : Parameters) (twiddle : TwiddleConfig)
    (h : TwiddleReady p twiddle) : twiddleAsyncFor p twiddle = p.async := by
  cases twiddle with
  | passThrough => rfl
  | coeffZero delay => rfl
  | coeffOne delay => rfl
  | quarterTurn c =>
      have hs := quarter_resolve_source (generalParameters p) c h.2
      simp only [twiddleAsyncFor, hs, generalParameters]
  | stageTwo c =>
      have hs := stage_resolve_source (stageTwoParameters p) c h.2
      simp only [twiddleAsyncFor, hs, stageTwoParameters]
  | general c =>
      have hs := general_resolve_source (generalParameters p) c h.2
      simp only [twiddleAsyncFor, hs, generalParameters]

/-- Independent branch contract: direct clock formulas for wire/delay, the
accepted exact stage-two numerical/counter specification, or a child trace
satisfying the accepted general numerical/coefficient relation. Child laws are
proved by executeTwiddle_contract and are not premises of Config or this API. -/
def TwiddleContractFor (p : Parameters) :
    (twiddle : TwiddleConfig) → TwiddleEnvironment twiddle →
      (Nat → Input) → (Nat → TwiddleOutput) → Prop
  | .passThrough, _, input, output =>
      ∀ t, output t = wireTwiddleSpecification p.async 0 input t
  | .coeffZero delay, _, input, output =>
      ∀ t, output t = wireTwiddleSpecification p.async delay input t
  | .coeffOne delay, _, input, output =>
      ∀ t, output t = fixedCoeffOneSpecification p delay input t
  | .quarterTurn c, _, input, output => ∀ t, output t = quarterObservation c
      (TwiddleGeneralFamily.quarterTurnSpecification c (generalInputs input) t)
  | .stageTwo c, _, input, output => ∀ t, output t = stageObservation c
      (Casper.TwiddleStage2.publicSpecification c (stageHistory c input) t)
  | .general c, data, input, output =>
      ∃ child : Nat → Casper.TwiddleGeneralFamily.Output,
        Casper.TwiddleGeneralFamily.FamilyContract c data (generalInputs input) child ∧
        ∀ t, output t = generalObservation c data t (child t)

def TwiddleContract (c : Config) (data : TwiddleEnvironment c.twiddle)
    (input : Nat → Input) (output : Nat → TwiddleOutput) : Prop :=
  TwiddleContractFor c.source c.twiddle data input output

theorem executeTwiddleFor_contract (p : Parameters) (twiddle : TwiddleConfig)
    (data : TwiddleEnvironment twiddle) (input : Nat → Input) :
    TwiddleContractFor p twiddle data input (executeTwiddleFor p twiddle data input) := by
  cases twiddle with
  | passThrough => exact wire_twiddle_contract p.async 0 input
  | coeffZero delay => exact wire_twiddle_contract p.async delay input
  | coeffOne delay => exact fixed_coeff_one_contract p delay input
  | quarterTurn c =>
      intro t
      exact congrArg (quarterObservation c)
        (TwiddleGeneralFamily.quarter_turn_contract c (generalInputs input) t)
  | stageTwo c =>
      intro t
      exact congrArg (stageObservation c)
        (Casper.TwiddleStage2.complete_contract c (stageHistory c input) t)
  | general c =>
      exact ⟨Casper.TwiddleGeneralFamily.execute c data (generalInputs input),
        Casper.TwiddleGeneralFamily.family_contract c data (generalInputs input), fun _ => rfl⟩

theorem executeTwiddle_contract (c : Config) (data : TwiddleEnvironment c.twiddle)
    (input : Nat → Input) : TwiddleContract c data input (executeTwiddle c data input) :=
  executeTwiddleFor_contract c.source c.twiddle data input

theorem stage_twiddle_startup (c : Casper.TwiddleStage2.Config)
    (input : Nat → Input) (t : Nat) (h : t < c.total) :
    stageObservation c (Casper.TwiddleStage2.execute c (stageHistory c input) t) =
      { valid := if c.raw.async then some none else none } := by
  rw [Casper.TwiddleStage2.execute_startup c (stageHistory c input) t h]
  rfl

/-- The adapter retains both stage-two half-bus event tags at delivery. -/
theorem stage_twiddle_delivery (c : Casper.TwiddleStage2.Config)
    (input : Nat → Input) (event : Nat) :
    stageObservation c (Casper.TwiddleStage2.execute c (stageHistory c input)
      (event + c.total)) =
    { a := some ((input event).ai % 2 ^ (2 * c.lanes * (c.widthTail + 1)))
      b := some (stageEncode c (Casper.TwiddleStage2.rotateSpecification c
        (Casper.TwiddleStage2.specificationPhase c (stageHistory c input) event)
        (stageDecode c (input event).bi)))
      sync := some (input event).sync
      valid := if c.raw.async then some (some (input event).enable) else none
      aOrigin := some event
      bRealOrigin := some event
      bImagOrigin := some event } := by
  rw [Casper.TwiddleStage2.execute_delivery]
  cases h : c.raw.async <;>
    simp [stageObservation, Casper.TwiddleStage2.deliveredCycle, stageHistory,
      stage_encode_decode, h]

theorem general_twiddle_delivery (c : Casper.TwiddleGeneralFamily.Config)
    (data : Casper.CoeffGenFamily.ResolvedData) (input : Nat → Input) (event : Nat) :
    let output := generalObservation c data
      (event + Casper.TwiddleGeneralFamily.totalDataLatency c data)
      (Casper.TwiddleGeneralFamily.execute c data (generalInputs input)
        (event + Casper.TwiddleGeneralFamily.totalDataLatency c data))
    output.a = some ((input event).ai % 2 ^ c.source.dataWidth) ∧
    output.sync = some (input event).sync ∧
    output.valid = (if c.source.async then some (some (input event).enable) else none) ∧
    output.aOrigin = some event ∧ output.bRealOrigin = some event ∧
    output.bImagOrigin = some event := by
  obtain ⟨packet, hp, ho, ha, hs, hv⟩ :=
    Casper.TwiddleGeneralFamily.complete_delivery c data (generalInputs input) event
  simp [generalObservation, generalInputs, hp, ho, ha, hs, hv]

/-- A numerical child error keeps its exact reason and both source-event
identities. The model never changes it into an ordinary successful word. -/
theorem general_fault_observation (c : Casper.TwiddleGeneralFamily.Config)
    (data : Casper.CoeffGenFamily.ResolvedData) (t : Nat)
    (output : Casper.TwiddleGeneralFamily.Output)
    (packet : Casper.BusMultFamily.Packet Casper.TwiddleGeneralFamily.DataResult)
    (reason : Casper.BusMultFamily.EvalError)
    (hp : output.bwo = some packet) (hv : packet.value = .multiplierError reason) :
    (generalObservation c data t output).b = none ∧
    (generalObservation c data t output).fault = some (.multiplier reason) ∧
    (generalObservation c data t output).bRealOrigin =
      Casper.TwiddleGeneralFamily.inputOrigin c data packet ∧
    (generalObservation c data t output).bImagOrigin =
      Casper.TwiddleGeneralFamily.inputOrigin c data packet := by
  simp [generalObservation, hp, hv, generalWord, generalFault]

theorem general_conversion_fault_observation (c : Casper.TwiddleGeneralFamily.Config)
    (data : Casper.CoeffGenFamily.ResolvedData) (t : Nat)
    (output : Casper.TwiddleGeneralFamily.Output)
    (packet : Casper.BusMultFamily.Packet Casper.TwiddleGeneralFamily.DataResult)
    (hp : output.bwo = some packet) (hv : packet.value = .conversionError) :
    (generalObservation c data t output).b = none ∧
    (generalObservation c data t output).fault = some .conversion ∧
    (generalObservation c data t output).bRealOrigin =
      Casper.TwiddleGeneralFamily.inputOrigin c data packet ∧
    (generalObservation c data t output).bImagOrigin =
      Casper.TwiddleGeneralFamily.inputOrigin c data packet := by
  simp [generalObservation, hp, hv, generalWord, generalFault]

/-- Every physical input event reaches all three ghost output-event fields,
including events for which the general arithmetic child reports a fault. -/
theorem twiddleFor_delivery_origins (p : Parameters) (twiddle : TwiddleConfig)
    (data : TwiddleEnvironment twiddle) (input : Nat → Input) (event : Nat) :
    let output := executeTwiddleFor p twiddle data input
      (event + twiddleLatencyFor twiddle data)
    output.aOrigin = some event ∧ output.bRealOrigin = some event ∧
      output.bImagOrigin = some event := by
  cases twiddle with
  | passThrough =>
      simp [executeTwiddleFor, twiddleLatencyFor, executeWireTwiddle, pipeline,
        tag, wireTwiddleObservation]
  | coeffZero delay =>
      simp [executeTwiddleFor, twiddleLatencyFor, wire_twiddle_delivery, wireTwiddleObservation]
  | coeffOne delay =>
      simp [executeTwiddleFor, fixedCoeffOne, twiddleLatencyFor, rotateFixed,
        wire_twiddle_delivery, wireTwiddleObservation]
  | quarterTurn c =>
      simp [executeTwiddleFor, twiddleLatencyFor, quarterObservation,
        TwiddleGeneralFamily.quarter_turn_complete_delivery]
  | stageTwo c =>
      simp [executeTwiddleFor, twiddleLatencyFor, stage_twiddle_delivery]
  | general c =>
      exact (general_twiddle_delivery c data input event).2.2.2

theorem twiddle_delivery_origins (c : Config) (data : TwiddleEnvironment c.twiddle)
    (input : Nat → Input) (event : Nat) :
    let output := executeTwiddle c data input (event + twiddleLatency c data)
    output.aOrigin = some event ∧ output.bRealOrigin = some event ∧
      output.bImagOrigin = some event :=
  twiddleFor_delivery_origins c.source c.twiddle data input event

theorem twiddleFor_delivery_sidebands (p : Parameters) (twiddle : TwiddleConfig)
    (data : TwiddleEnvironment twiddle) (input : Nat → Input) (event : Nat) :
    let output := executeTwiddleFor p twiddle data input
      (event + twiddleLatencyFor twiddle data)
    output.sync = some (input event).sync ∧
    output.valid = (if twiddleAsyncFor p twiddle then some (some (input event).enable)
      else none) := by
  cases twiddle with
  | passThrough =>
      simp [executeTwiddleFor, twiddleLatencyFor, twiddleAsyncFor, executeWireTwiddle,
        pipeline, tag, wireTwiddleObservation] <;> rfl
  | coeffZero delay =>
      simp [executeTwiddleFor, twiddleLatencyFor, wire_twiddle_delivery, twiddleAsyncFor,
        wireTwiddleObservation] <;> rfl
  | coeffOne delay =>
      simp [executeTwiddleFor, fixedCoeffOne, twiddleLatencyFor, rotateFixed,
        wire_twiddle_delivery, twiddleAsyncFor, wireTwiddleObservation] <;> rfl
  | quarterTurn c =>
      cases ha : c.source.async <;> simp [executeTwiddleFor, twiddleLatencyFor, quarterObservation,
        TwiddleGeneralFamily.quarter_turn_complete_delivery, twiddleAsyncFor, generalInputs, ha]
  | stageTwo c =>
      simp [executeTwiddleFor, twiddleLatencyFor, stage_twiddle_delivery, twiddleAsyncFor] <;> rfl
  | general c =>
      have h := general_twiddle_delivery c data input event
      exact ⟨h.2.1, h.2.2.1⟩

theorem twiddle_delivery_sidebands (c : Config) (data : TwiddleEnvironment c.twiddle)
    (input : Nat → Input) (event : Nat) :
    let output := executeTwiddle c data input (event + twiddleLatency c data)
    output.sync = some (input event).sync ∧
    output.valid = (if c.source.async then some (some (input event).enable) else none) := by
  have h := twiddleFor_delivery_sidebands c.source c.twiddle data input event
  rw [twiddle_ready_async c.source c.twiddle c.twiddleReady] at h
  exact h

theorem wire_twiddle_origin (async : Bool) (delay : Nat) (input : Nat → Input)
    (t event : Nat)
    (h : (executeWireTwiddle async delay input t).bRealOrigin = some event) :
    event + delay = t := by
  rw [wire_twiddle_contract] at h
  unfold wireTwiddleSpecification at h
  split at h
  next hd =>
    simp only [wireTwiddleObservation, Option.map_some, Option.some.injEq] at h
    omega
  next hd => simp [wireTwiddleObservation] at h

theorem general_twiddle_origin (c : Casper.TwiddleGeneralFamily.Config)
    (data : Casper.CoeffGenFamily.ResolvedData) (input : Nat → Input) (t event : Nat)
    (h : (generalObservation c data t
      (Casper.TwiddleGeneralFamily.execute c data (generalInputs input) t)).bRealOrigin =
      some event) : event + Casper.TwiddleGeneralFamily.totalDataLatency c data = t := by
  cases hp : (Casper.TwiddleGeneralFamily.execute c data (generalInputs input) t).bwo with
  | none => simp [generalObservation, hp] at h
  | some packet =>
      have ho : Casper.TwiddleGeneralFamily.inputOrigin c data packet = some event := by
        simpa [generalObservation, hp] using h
      exact Casper.TwiddleGeneralFamily.source_clock_identity c data (generalInputs input)
        t event packet hp ho

theorem stage_twiddle_origin (c : Casper.TwiddleStage2.Config)
    (input : Nat → Input) (t event : Nat)
    (h : (stageObservation c
      (Casper.TwiddleStage2.execute c (stageHistory c input) t)).bRealOrigin = some event) :
    event + c.total = t := by
  rw [Casper.TwiddleStage2.complete_contract] at h
  unfold Casper.TwiddleStage2.publicSpecification at h
  split at h
  next hd =>
    simp only [stageObservation, Casper.TwiddleStage2.deliveredCycle,
      Option.map_some, Option.some.injEq] at h
    omega
  next hd => simp [stageObservation] at h

theorem twiddleFor_origin_clock (p : Parameters) (twiddle : TwiddleConfig)
    (data : TwiddleEnvironment twiddle)
    (input : Nat → Input) (t event : Nat)
    (h : (executeTwiddleFor p twiddle data input t).bRealOrigin = some event) :
    event + twiddleLatencyFor twiddle data = t := by
  cases twiddle with
  | passThrough =>
      exact wire_twiddle_origin p.async 0 input t event h
  | coeffZero delay =>
      exact wire_twiddle_origin p.async delay input t event h
  | coeffOne delay =>
      exact wire_twiddle_origin p.async delay input t event h
  | quarterTurn c =>
      simp only [executeTwiddleFor, quarterObservation, TwiddleGeneralFamily.quarter_turn_contract] at h
      unfold TwiddleGeneralFamily.quarterTurnSpecification at h
      split at h
      · contradiction
      · simp only [Option.map_some, Option.some.injEq] at h
        simp only [twiddleLatencyFor]
        omega
  | stageTwo child =>
      exact stage_twiddle_origin child input t event h
  | general child =>
      exact general_twiddle_origin child data input t event h

theorem twiddle_origin_clock (c : Config) (data : TwiddleEnvironment c.twiddle)
    (input : Nat → Input) (t event : Nat)
    (h : (executeTwiddle c data input t).bRealOrigin = some event) :
    event + twiddleLatency c data = t :=
  twiddleFor_origin_clock c.source c.twiddle data input t event h

theorem twiddle_no_duplicate_event (c : Config) (data : TwiddleEnvironment c.twiddle)
    (input : Nat → Input) (t u event : Nat)
    (ht : (executeTwiddle c data input t).bRealOrigin = some event)
    (hu : (executeTwiddle c data input u).bRealOrigin = some event) : t = u := by
  have h₁ := twiddle_origin_clock c data input t event ht
  have h₂ := twiddle_origin_clock c data input u event hu
  omega

theorem twiddle_event_order (c : Config) (data : TwiddleEnvironment c.twiddle)
    (input : Nat → Input) (t u first second : Nat)
    (ht : (executeTwiddle c data input t).bRealOrigin = some first)
    (hu : (executeTwiddle c data input u).bRealOrigin = some second) :
    first < second ↔ t < u := by
  have h₁ := twiddle_origin_clock c data input t first ht
  have h₂ := twiddle_origin_clock c data input u second hu
  omega

end Casper.ButterflyDirectFamily
