import CasperLean.Blocks.FeedbackOscConfig
import CasperLean.Blocks.FeedbackOscBehavior
import CasperLean.Blocks.FeedbackOscComposition
import CasperLean.Core.Ports

/-!
Family dispatch and source-parameter bridge. The ROM and Constant primitive
words are supplied after frontend coefficient resolution. They are data, not
assumptions about execution or the desired output. All represented arithmetic,
register, RAM, counter, control and sideband behavior is then executable and
proved for arbitrary histories and unbounded natural time.
-/
namespace Casper.FeedbackOsc

def toClockConfig (e : Effective) (rotation : ComplexCode)
    (references : Nat → ComplexCode) : ClockConfig :=
  { nBits := e.parameters.nBits.toNat
    rotationBits := e.parameters.rotationBits.toNat
    phaseBits := e.parameters.phaseStepsBits.toNat
    refBits := e.refBits
    addressBits := e.timing.wclBits
    bramLatency := e.parameters.bramLatency.toNat
    workingLatency := e.timing.workingLatency
    multLatency := e.parameters.multLatency.toNat
    addLatency := e.timing.addLatency.toNat
    convLatency := e.parameters.convLatency.toNat
    muxLatency := e.timing.muxLatency
    rounding := e.parameters.quantization
    rotation, references }

def familyTrace (p : Parameters) (rotation : ComplexCode)
    (references : Nat → ComplexCode) (input : Nat → ClockInput) :
    Option (Nat → ClockFrame) :=
  match resolveConfig p with
  | .ready e => some (clockTrace (toClockConfig e rotation references) input)
  | _ => none

def familyInputs (p : Parameters) : List String :=
  match resolveConfig p with
  | .ready _ => inputPorts
  | _ => []

def familyOutputs (p : Parameters) : List String :=
  match resolveConfig p with
  | .ready _ => outputPorts
  | _ => []

theorem resolved_loop_latency (p : Parameters) (e : Effective)
    (h : resolveConfig p = .ready e) (rotation : ComplexCode)
    (references : Nat → ComplexCode) :
    (toClockConfig e rotation references).loopLatency = e.timing.wcl := by
  rcases (resolved_configuration_iff p e).mp h with ⟨t, ht, hd, rfl⟩
  rcases chosen_timing_structure p t ht with rfl | rfl
  · simp only [PrimitiveDomain, fullTiming] at hd
    rcases hd with ⟨_, _, _, _, hm, ha, hc, _⟩
    simp only [toClockConfig, effective, ClockConfig.loopLatency,
      ClockConfig.multiplyLatency, fullTiming, fullLoopLatency]
    omega
  · simp only [PrimitiveDomain, shortTiming] at hd
    rcases hd with ⟨_, _, _, _, hm, _, hc, _⟩
    simp only [toClockConfig, effective, ClockConfig.loopLatency,
      ClockConfig.multiplyLatency, shortTiming, compressedLoopLatency]
    omega

theorem resolved_output_latency (p : Parameters) (e : Effective)
    (h : resolveConfig p = .ready e) (rotation : ComplexCode)
    (references : Nat → ComplexCode) :
    (toClockConfig e rotation references).outputLatency = e.timing.wcl + 1 := by
  simp only [ClockConfig.outputLatency, resolved_loop_latency p e h]

theorem resolved_memory_depth (p : Parameters) (e : Effective)
    (h : resolveConfig p = .ready e) (rotation : ComplexCode)
    (references : Nat → ComplexCode) :
    (toClockConfig e rotation references).loopLatency ≤
      (toClockConfig e rotation references).depth := by
  rw [resolved_loop_latency p e h]
  rcases (resolved_configuration_iff p e).mp h with ⟨t, ht, _, rfl⟩
  exact chosen_loop_fits_memory p t ht

theorem resolved_bram_alignment (p : Parameters) (e : Effective)
    (h : resolveConfig p = .ready e) (rotation : ComplexCode)
    (references : Nat → ComplexCode) :
    (toClockConfig e rotation references).bramLatency +
      (toClockConfig e rotation references).muxLatency ≤
      (toClockConfig e rotation references).loopLatency := by
  rw [resolved_loop_latency p e h]
  rcases (resolved_configuration_iff p e).mp h with ⟨t, _, hd, rfl⟩
  rcases hd with ⟨_, _, _, hb, _, _, _, ha, _⟩
  simp only [toClockConfig, effective]
  omega

theorem resolved_slice_widths (p : Parameters) (e : Effective)
    (h : resolveConfig p = .ready e) (rotation : ComplexCode)
    (references : Nat → ComplexCode) :
    0 < (toClockConfig e rotation references).nBits ∧
    0 < (toClockConfig e rotation references).rotationBits ∧
    0 < (toClockConfig e rotation references).refBits ∧
    (toClockConfig e rotation references).addressBits +
      (toClockConfig e rotation references).refBits <
      (toClockConfig e rotation references).phaseBits := by
  rcases (resolved_configuration_iff p e).mp h with ⟨t, ht, hd, rfl⟩
  have hf := chosen_timing_fits p t ht
  have hr := references_clamped_positive p
  rcases hd with ⟨hn, _, hrot, _⟩
  unfold fitsPeriod at hf
  simp only [toClockConfig, effective]
  omega

/-- At count 128 the upper bit advances the reference bank. The next sixteen
counts use the new bank before the middle slice selects the multiplier. -/
theorem fallback_counter_slices (rotation : ComplexCode) (references : Nat → ComplexCode) :
    let c := toClockConfig (effective fallbackParameters (fullTiming fallbackParameters))
      rotation references
    c.segment 128 = 1 ∧ c.referenceAddress 128 = 16 ∧ c.useFeedback 128 = false ∧
    c.referenceAddress 143 = 31 ∧ c.useFeedback 143 = false ∧
    c.referenceAddress 144 = 16 ∧ c.useFeedback 144 = true := by
  simp only [ClockConfig.referenceAddress, ClockConfig.offset, ClockConfig.segment,
    ClockConfig.useFeedback, ClockConfig.depth, toClockConfig, effective]
  decide +kernel

/-- Independent public coefficient relation. Its RAM dependency names the exact
last committed input write before t+1, retaining event identity through resets
and stalls instead of assuming an ideal periodic waveform. -/
def CoefficientContract (c : ClockConfig) (input : Nat → ClockInput)
    (trace : Nat → ClockFrame) : Prop :=
  ∀ t, let n := counterSpec c.phaseBits input t
    (trace (t + c.outputLatency)).coeff =
    if n / 2 ^ c.addressBits % 2 ^ (c.phaseBits - c.refBits - c.addressBits) != 0 then
      complexMultiply c.nBits c.rotationBits c.rounding
        (memorySpec trace (n % 2 ^ c.addressBits) (t + 1)) c.rotation
    else c.references ((n / 2 ^ (c.phaseBits - c.refBits) % 2 ^ c.refBits) *
      2 ^ c.addressBits + n % 2 ^ c.addressBits)

theorem resolved_coefficient_contract (p : Parameters) (e : Effective)
    (h : resolveConfig p = .ready e) (rotation : ComplexCode)
    (references : Nat → ComplexCode) (input : Nat → ClockInput) :
    CoefficientContract (toClockConfig e rotation references) input
      (clockTrace (toClockConfig e rotation references) input) := by
  intro t
  exact coefficient_event _ input (resolved_bram_alignment p e h rotation references) t

/-- The actual interpreter product node is the source child's separately
represented input/product/add/conversion pipeline, not an assumed child law. -/
theorem resolved_multiplier_composition (e : Effective) (rotation : ComplexCode)
    (references : Nat → ComplexCode) (input : Nat → ClockInput) (t : Nat) :
    let c := toClockConfig e rotation references
    (clockTrace c input t).product =
      sourceMultiplierPipeline c (fun k => (clockTrace c input k).ramOut) t := by
  have hc := clock_contract (toClockConfig e rotation references) input
  dsimp only
  rw [hc.product, source_multiplier_pipeline]
  simp only [hc.productRaw]

/-- Every ready source configuration has all five public outputs and its
independently specified complete temporal trace, at the exact source latency. -/
theorem resolved_family_complete (p : Parameters) (e : Effective)
    (h : resolveConfig p = .ready e) (rotation : ComplexCode)
    (references : Nat → ComplexCode) (input : Nat → ClockInput) :
    familyTrace p rotation references input =
      some (clockTrace (toClockConfig e rotation references) input) ∧
    ClockContract (toClockConfig e rotation references) input
      (clockTrace (toClockConfig e rotation references) input) ∧
    CoefficientContract (toClockConfig e rotation references) input
      (clockTrace (toClockConfig e rotation references) input) ∧
    (toClockConfig e rotation references).loopLatency = e.timing.wcl ∧
    (toClockConfig e rotation references).outputLatency = e.timing.wcl + 1 ∧
    familyInputs p = ["sync", "en", "misci"] ∧
    familyOutputs p = ["sync_out", "cos", "-sin", "dvalid", "misco"] ∧
    (∀ t, (clockTrace (toClockConfig e rotation references) input t).product =
      sourceMultiplierPipeline (toClockConfig e rotation references)
        (fun k => (clockTrace (toClockConfig e rotation references) input k).ramOut) t) := by
  refine ⟨?_, clock_contract _ _, resolved_coefficient_contract p e h _ _ _,
    resolved_loop_latency p e h _ _,
    resolved_output_latency p e h _ _, ?_, ?_, fun t => resolved_multiplier_composition e rotation references input t⟩
  · simp [familyTrace, h]
  · simp [familyInputs, h, inputPorts]
  · simp [familyOutputs, h, outputPorts]

/-- Bounded input ROM words are sufficient to establish every internal and
public word bound, including arbitrary-length feedback operation. -/
theorem resolved_physical_words (p : Parameters) (e : Effective)
    (h : resolveConfig p = .ready e) (rotation : ComplexCode)
    (references : Nat → ComplexCode) (input : Nat → ClockInput)
    (referenceWords : ∀ a, CodeFits p.nBits.toNat (references a)) (t : Nat) :
    let c := toClockConfig e rotation references
    FrameFits c.nBits (clockTrace c input t) ∧
    unpack c.nBits (pack c.nBits (clockTrace c input t).coeff) =
      (clockTrace c input t).coeff := by
  have he := ready_parameters_preserved p e h
  have hr : ∀ a, CodeFits (toClockConfig e rotation references).nBits
      ((toClockConfig e rotation references).references a) := by
    simpa only [toClockConfig, he] using referenceWords
  have hp := (resolved_slice_widths p e h rotation references).1
  exact ⟨all_words_fit _ input hr t, output_packed_roundtrip _ input hp hr t⟩

theorem empty_family (p : Parameters) (h : resolveConfig p = .empty)
    (rotation : ComplexCode) (references : Nat → ComplexCode)
    (input : Nat → ClockInput) :
    familyTrace p rotation references input = none ∧
    familyInputs p = [] ∧ familyOutputs p = [] := by
  simp [familyTrace, familyInputs, familyOutputs, h]

theorem rejected_family (p : Parameters) (error : SourceError)
    (h : resolveConfig p = .sourceError error) (rotation : ComplexCode)
    (references : Nat → ComplexCode) (input : Nat → ClockInput) :
    familyTrace p rotation references input = none := by simp [familyTrace, h]

theorem boundary_family (p : Parameters) (error : ConfigError)
    (h : resolveConfig p = .adapterError error) (rotation : ComplexCode)
    (references : Nat → ComplexCode) (input : Nat → ClockInput) :
    familyTrace p rotation references input = none := by simp [familyTrace, h]

theorem resolved_event_delivery (p : Parameters) (e : Effective)
    (h : resolveConfig p = .ready e) (rotation : ComplexCode)
    (references : Nat → ComplexCode) (input : Nat → ClockInput) (event : Nat) :
    let trace := clockTrace (toClockConfig e rotation references) input
    (trace (event + e.timing.wcl + 1)).valid = (input event).enable ∧
    (trace (event + e.timing.wcl + 1)).syncOut = (input event).sync ∧
    (trace (event + e.timing.wcl + 1)).miscOut = (input event).misc := by
  have hp := public_delivery (toClockConfig e rotation references) input event
  rw [resolved_output_latency p e h] at hp
  simpa only [Nat.add_assoc] using hp

/-- Every meaningful width, rounding and storage class admits unbounded useful
input operation. The witness is parameterized and does not assume an output. -/
theorem resolved_productive (n r : Int) (q : Rounding) (m : MemoryKind)
    (hn : 0 < n) (hnmax : n ≤ 32) (hr : 0 < r) (hs : 4 * r ≤ 9007199254740992) (t : Nat) :
    let p := widthWitness n r q m
    let e := effective p (fullTiming p)
    resolveConfig p = .ready e ∧
    (clockTrace (toClockConfig e zeroCode (fun _ => zeroCode))
      (fun _ => { enable := true }) (t + (toClockConfig e zeroCode (fun _ => zeroCode)).outputLatency)).valid = true := by
  exact ⟨widths_productive n r q m hn hnmax hr hs, productive_every_config _ t⟩

end Casper.FeedbackOsc

/-! The two-column, one-uint64-per-row specialization of doubles2unsigned.
A resolved finite lane is the signed significand times 2^exponent. This
includes subnormals, integer inputs and zero. All operations after resolution
are exact integer operations. -/
namespace Casper.FeedbackOsc

inductive Lane where
  | finite (significand exponent : Int)
  | nan | posInf | negInf

/-- For a right shift the indicator is the highest discarded magnitude bit.
For a left shift the divisor is one. -/
def shiftedMagnitude (m shift : Int) : Int :=
  let d := pow2 (-shift).toNat
  let u := m * pow2 shift.toNat
  u / d + if d ≤ 2 * (u % d) then 1 else 0

def laneCode (n : Nat) (bp : Int) : Lane → Int
  | .nan => 0
  | .posInf => pow2 (n - 1) - 1
  | .negInf => -pow2 (n - 1)
  | .finite x e =>
    let magnitude := shiftedMagnitude (if x < 0 then -x else x) (e + bp)
    saturate n (if x < 0 then -magnitude else magnitude)

theorem magnitude_rounding (m s : Int) (hm : 0 ≤ m) :
    let u := m * pow2 s.toNat
    let d := pow2 (-s).toNat
    shiftedMagnitude m s = u / d + (if d ≤ 2 * (u % d) then 1 else 0) ∧
    -d ≤ 2 * (u - d * shiftedMagnitude m s) ∧
    2 * (u - d * shiftedMagnitude m s) < d ∧
    (2 * (u % d) = d → shiftedMagnitude m s = u / d + 1 ∧ 0 < shiftedMagnitude m s) := by
  refine ⟨rfl, ?_⟩
  have hd := pow2_pos (-s).toNat
  have hu := Int.mul_nonneg hm (Int.le_of_lt (pow2_pos s.toNat))
  have hq := Int.ediv_nonneg hu (Int.le_of_lt hd)
  have he := Int.mul_ediv_add_emod (m * pow2 s.toNat) (pow2 (-s).toNat)
  have hlo := Int.emod_nonneg (m * pow2 s.toNat) (pow2_ne_zero (-s).toNat)
  have hhi := Int.emod_lt_of_pos (m * pow2 s.toNat) hd
  dsimp only [shiftedMagnitude]
  by_cases hh : pow2 (-s).toNat ≤ 2 * (m * pow2 s.toNat % pow2 (-s).toNat)
  · simp only [hh, ↓reduceIte, Int.mul_add, Int.mul_one]; constructor <;> first | omega | (constructor <;> first | omega | (intro; exact ⟨True.intro, by omega⟩))
  · simp only [hh, ↓reduceIte, Int.add_zero]; omega

theorem lane_fits (n : Nat) (bp : Int) (x : Lane) : SignedFits n (laneCode n bp x) := by
  cases x with
  | finite => exact saturate_fits _ _
  | _ => have := pow2_pos (n - 1); simp only [laneCode, SignedFits]; omega

structure Sample where
  cosine : Lane
  negativeSine : Lane

def quantizedPair (n : Nat) (a : Sample) : ComplexCode :=
  ⟨laneCode n (n - 1 : Int) a.cosine, laneCode n (n - 1 : Int) a.negativeSine⟩

def doubles2unsigned (n : Nat) (a : Sample) : Int :=
  let z := quantizedPair n a
  unsigned n z.im + unsigned n z.re * pow2 n

theorem pair_fits (n : Nat) (a : Sample) : CodeFits n (quantizedPair n a) :=
  ⟨lane_fits _ _ _, lane_fits _ _ _⟩

theorem pack_range (n : Nat) (z : ComplexCode) :
    0 ≤ pack n z ∧ pack n z < pow2 (n + n) := by
  obtain ⟨ha, hb⟩ := unsigned_range n z.re
  obtain ⟨hc, hd⟩ := unsigned_range n z.im
  have hp := pow2_pos n
  have hm := Int.mul_le_mul_of_nonneg_right
    (show unsigned n z.re + 1 ≤ pow2 n by omega) (Int.le_of_lt hp)
  rw [Int.add_mul, Int.one_mul] at hm
  rw [pack, pow2_add]
  exact ⟨Int.add_nonneg (Int.mul_nonneg ha (Int.le_of_lt hp)) hc, by omega⟩

theorem pow2_mono {a b : Nat} (h : a ≤ b) : pow2 a ≤ pow2 b := by
  have he := pow2_add a (b - a)
  rw [Nat.add_sub_of_le h] at he
  rw [he]
  have hp := pow2_pos (b - a)
  exact Int.le_trans (Int.le_of_eq (Int.mul_one _).symm)
    (Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt (pow2_pos a)))

theorem doubles2unsigned_contract (n : Nat) (hn : 0 < n) (hw : n ≤ 32) (a : Sample) :
    let w := doubles2unsigned n a
    0 ≤ w ∧ w < pow2 (2*n) ∧ w < 18446744073709551616 ∧
    w / pow2 n = laneCode n (n - 1 : Int) a.cosine % pow2 n ∧
    w % pow2 n = laneCode n (n - 1 : Int) a.negativeSine % pow2 n ∧
    unpack n w = quantizedPair n a := by
  have he : doubles2unsigned n a = pack n (quantizedPair n a) := Int.add_comm _ _
  have h := pack_range n (quantizedPair n a)
  have hb : pow2 (n+n) ≤ 18446744073709551616 :=
    Int.le_trans (pow2_mono (b := 64) (by omega)) (by decide)
  dsimp only
  rw [he, Nat.two_mul]
  exact ⟨h.1, h.2, Int.lt_of_lt_of_le h.2 hb, pack_high _ _, pack_low _ _,
    unpack_pack n hn _ (pair_fits n a)⟩

/-- A ROM receives just one exactly representable integer per address.
For wide tables the high and low ROMs share the original address and latency. -/
inductive RomWord where
  | single (value : Int)
  | split (high low : Int)
  deriving DecidableEq

def unsignedCoeffRom (width : Nat) (word : Int) : RomWord :=
  if width ≤ 53 then .single word else .split (word / 4294967296) (word % 4294967296)

def concatenate : RomWord → Int
  | .single v => v
  | .split hi lo => hi * 4294967296 + lo

theorem rom_exact (width : Nat) (w : Int) (hw : width ≤ 64)
    (hb : 0 ≤ w ∧ w < pow2 width) :
    concatenate (unsignedCoeffRom width w) = w ∧
    (width ≤ 53 → unsignedCoeffRom width w = .single w ∧ w < 9007199254740992) ∧
    (53 < width → unsignedCoeffRom width w = .split (w / 4294967296) (w % 4294967296) ∧
      0 ≤ w / 4294967296 ∧ w / 4294967296 < pow2 (width - 32) ∧
      pow2 (width - 32) ≤ 4294967296 ∧ 0 ≤ w % 4294967296 ∧ w % 4294967296 < 4294967296) := by
  by_cases h : width ≤ 53
  · have hp := pow2_mono h
    have : pow2 53 = 9007199254740992 := by decide
    simp [unsignedCoeffRom, h, concatenate, show ¬53 < width by omega]
    omega
  · have hp : pow2 (width - 32) ≤ 4294967296 :=
      Int.le_trans (pow2_mono (b := 32) (by omega)) (by decide)
    have he : pow2 width = pow2 (width - 32) * 4294967296 := by
      rw [show (4294967296 : Int) = pow2 32 by decide, ← pow2_add,
        Nat.sub_add_cancel (show 32 ≤ width by omega)]
    simp [unsignedCoeffRom, h, concatenate, show 53 < width by omega]
    omega

/-- Legacy dyadic API, now including physical storage and signed recovery. -/
theorem referenceCode_contract (n chop : Nat) (hn : 0 < n) (hw : n ≤ 32) (a : ComplexCode) :
    let z := referenceCode n chop a
    Quantized n chop .nearestAway a.re z.re ∧ Quantized n chop .nearestAway a.im z.im ∧
    CodeFits n z ∧ unpack n (concatenate (unsignedCoeffRom (2*n) (pack n z))) = z := by
  have hf : CodeFits n (referenceCode n chop a) := ⟨quantize_fits _ _ _ _, quantize_fits _ _ _ _⟩
  refine ⟨quantize_contract _ _ _ _, quantize_contract _ _ _ _, hf, ?_⟩
  rw [Nat.two_mul, (rom_exact _ _ (by omega) (pack_range n _)).1, unpack_pack n hn _ hf]

theorem wide_low_bit :
    doubles2unsigned 32 ⟨.finite 1 0, .finite 1 (-31)⟩ = 9223372032559808513 ∧
    unsignedCoeffRom 64 9223372032559808513 = .split 2147483647 1 ∧
    doubles2unsigned 32 ⟨.finite (-1) (-31), .finite (-1) (-31)⟩ = 18446744073709551615 ∧
    doubles2unsigned 27 ⟨.finite (-1) 0, .finite 1 (-26)⟩ = 9007199254740993 := by decide

def burstIndex (e : Effective) (address : Nat) : Nat :=
  address / 2 ^ e.timing.wclBits * 2 ^ (e.parameters.phaseStepsBits.toNat - e.refBits) +
    address % 2 ^ e.timing.wclBits

def referenceWord (e : Effective) (samples : Nat → Sample) (address : Nat) : Int :=
  doubles2unsigned e.parameters.nBits.toNat (samples (burstIndex e address))

def physicalTable (e : Effective) (samples : Nat → Sample) (address : Nat) : ComplexCode :=
  let n := e.parameters.nBits.toNat
  unpack n (concatenate (unsignedCoeffRom (2*n) (referenceWord e samples address)))

theorem physical_table_exact (p : Parameters) (e : Effective) (h : resolveConfig p = .ready e)
    (samples : Nat → Sample) (address : Nat) :
    physicalTable e samples address = quantizedPair p.nBits.toNat (samples (burstIndex e address)) ∧
    CodeFits p.nBits.toNat (physicalTable e samples address) := by
  have he := ready_parameters_preserved p e h
  have hw := ready_positive_widths p e h
  have hd := doubles2unsigned_contract p.nBits.toNat (by omega) (by omega) (samples (burstIndex e address))
  have hr := rom_exact (2*p.nBits.toNat) _ (by omega) ⟨hd.1, hd.2.1⟩
  simp only [physicalTable, referenceWord, he, hr.1, hd.2.2.2.2.2]
  exact ⟨True.intro, pair_fits _ _⟩

theorem physical_rom_trace (p : Parameters) (e : Effective) (h : resolveConfig p = .ready e)
    (samples : Nat → Sample) (rotation : ComplexCode) (input : Nat → ClockInput) (t : Nat) :
    let c := toClockConfig e rotation (physicalTable e samples)
    let f := clockTrace c input t
    f.romRaw = quantizedPair p.nBits.toNat (samples (burstIndex e f.romAddress)) ∧
    FrameFits c.nBits f ∧ CoefficientContract c input (clockTrace c input) := by
  exact ⟨((clock_contract _ _).romRaw t).trans (physical_table_exact p e h samples _).1,
    (resolved_physical_words p e h rotation _ input (fun a => (physical_table_exact p e h samples a).2) t).1,
    resolved_coefficient_contract p e h _ _ _⟩

end Casper.FeedbackOsc

namespace Casper.FeedbackOsc

theorem toClockConfig_eq : toClockConfig = (
  fun (e : Effective) (rotation : ComplexCode)
      (references : Nat → ComplexCode) =>
    { nBits := e.parameters.nBits.toNat
      rotationBits := e.parameters.rotationBits.toNat
      phaseBits := e.parameters.phaseStepsBits.toNat
      refBits := e.refBits
      addressBits := e.timing.wclBits
      bramLatency := e.parameters.bramLatency.toNat
      workingLatency := e.timing.workingLatency
      multLatency := e.parameters.multLatency.toNat
      addLatency := e.timing.addLatency.toNat
      convLatency := e.parameters.convLatency.toNat
      muxLatency := e.timing.muxLatency
      rounding := e.parameters.quantization
      rotation, references }) := rfl

theorem shiftedMagnitude_eq : shiftedMagnitude = (
  fun (m shift : Int) =>
    let d := pow2 (-shift).toNat
    let u := m * pow2 shift.toNat
    u / d + if d ≤ 2 * (u % d) then 1 else 0) := rfl

theorem laneCode_eq : laneCode = (
  fun (n : Nat) (bp : Int) => fun
    | .nan => 0
    | .posInf => pow2 (n - 1) - 1
    | .negInf => -pow2 (n - 1)
    | .finite x e =>
      let magnitude := shiftedMagnitude (if x < 0 then -x else x) (e + bp)
      saturate n (if x < 0 then -magnitude else magnitude)) := rfl

theorem quantizedPair_eq : quantizedPair = (
  fun (n : Nat) (a : Sample) =>
    ⟨laneCode n (n - 1 : Int) a.cosine, laneCode n (n - 1 : Int) a.negativeSine⟩) := rfl

theorem doubles2unsigned_eq : doubles2unsigned = (
  fun (n : Nat) (a : Sample) =>
    let z := quantizedPair n a
    unsigned n z.im + unsigned n z.re * pow2 n) := rfl

theorem unsignedCoeffRom_eq : unsignedCoeffRom = (
  fun (width : Nat) (word : Int) =>
    if width ≤ 53 then .single word else .split (word / 4294967296) (word % 4294967296)) := rfl

theorem concatenate_eq : concatenate = (
  fun
    | .single v => v
    | .split hi lo => hi * 4294967296 + lo) := rfl

theorem burstIndex_eq : burstIndex = (
  fun (e : Effective) (address : Nat) =>
    address / 2 ^ e.timing.wclBits * 2 ^ (e.parameters.phaseStepsBits.toNat - e.refBits) +
      address % 2 ^ e.timing.wclBits) := rfl

theorem referenceWord_eq : referenceWord = (
  fun (e : Effective) (samples : Nat → Sample) (address : Nat) =>
    doubles2unsigned e.parameters.nBits.toNat (samples (burstIndex e address))) := rfl

theorem physicalTable_eq : physicalTable = (
  fun (e : Effective) (samples : Nat → Sample) (address : Nat) =>
    let n := e.parameters.nBits.toNat
    unpack n (concatenate (unsignedCoeffRom (2*n) (referenceWord e samples address)))) := rfl

end Casper.FeedbackOsc

namespace Casper.FeedbackOsc

theorem finite_lane_contract (n : Nat) (bp x e : Int) :
    let m := shiftedMagnitude (if x < 0 then -x else x) (e + bp)
    ClampSpec (-pow2 (n-1)) (pow2 (n-1)-1) (if x < 0 then -m else m)
      (laneCode n bp (.finite x e)) := by
  apply clamp_contract
  have := pow2_pos (n-1)
  omega

theorem exceptional_lanes (n : Nat) (bp : Int) :
    laneCode n bp .nan = 0 ∧ laneCode n bp .posInf = pow2 (n-1) - 1 ∧
    laneCode n bp .negInf = -pow2 (n-1) := ⟨rfl,rfl,rfl⟩

theorem clock_compensation (p : Parameters) (e : Effective) (h : resolveConfig p = .ready e)
    (rotation : ComplexCode) (references : Nat → ComplexCode) :
    let c := toClockConfig e rotation references
    c.loopLatency - c.bramLatency - c.muxLatency = (addressDelay e).toNat ∧
    (addressDelay e).toNat + c.bramLatency + c.muxLatency = c.loopLatency := by
  have hb := ready_address_delay p e h
  have he := ready_parameters_preserved p e h
  dsimp only
  rw [resolved_loop_latency p e h]
  simp only [toClockConfig, he]
  omega

end Casper.FeedbackOsc

namespace Casper.FeedbackOsc
namespace Simulink
open Casper.Simulink

open Casper.HW

def inputs (misc : Ty) : Ports := join (single flagTy) (single misc)

def outputs (c : ClockConfig) (misc : Ty) : Ports :=
  join (bus (Fin 2) (signedTy c.nBits (c.nBits - 1 : Int))) (inputs misc)

def encode {misc : Ty} (x : Stream (inputs misc)) (t : Nat) : ClockInput :=
  ⟨(x t).sync, ((x t).data (.inl ())).getLsbD 0, ((x t).data (.inr ())).toNat⟩

def frame (c : ClockConfig) (misc : Ty) (y : ClockFrame) : PortFrame (outputs c misc) :=
  ⟨Casper.Simulink.sumCase (fun i => BitVec.ofInt c.nBits (if i.val = 0 then y.coeff.re else y.coeff.im))
    (Casper.Simulink.sumCase (fun _ => BitVec.ofBool y.valid) (fun _ => BitVec.ofInt misc.w y.miscOut)),
    y.syncOut⟩

def block (c : ClockConfig) (misc : Ty) : SimulinkBlock (inputs misc) (outputs c misc) :=
  ⟨fun x t => frame c misc (clockTrace c (encode x) t)⟩

theorem spec (p : Parameters) (e : Effective) (h : resolveConfig p = .ready e)
    (rot : ComplexCode) (refs : Nat → ComplexCode) (misc : Ty) (x : Stream (inputs misc)) :
    let c := toClockConfig e rot refs
    ∃ trace, familyTrace p rot refs (encode x) = some trace ∧
      ClockContract c (encode x) trace ∧ CoefficientContract c (encode x) trace ∧
      (block c misc).run x = fun t => frame c misc (trace t) := by
  have hc := resolved_family_complete p e h rot refs (encode x)
  exact ⟨_, hc.1, hc.2.1, hc.2.2.1, rfl⟩

theorem sync (c : ClockConfig) (misc : Ty) : SyncContract (block c misc) c.outputLatency := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  funext t
  exact (clock_contract c (encode x)).syncOut t

end Simulink
end Casper.FeedbackOsc
