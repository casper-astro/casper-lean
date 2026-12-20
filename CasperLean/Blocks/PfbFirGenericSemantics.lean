import CasperLean.Blocks.PfbFirGenericSource
import CasperLean.Blocks.PfbFirCoeffGenRuntime
import CasperLean.Blocks.PfbFirTapsContract
import CasperLean.Blocks.BusConvertConfiguration

/-!
The fixed-point wrapper is interpreted by composing the accepted coefficient
ROM pipeline and the accepted tap RAM machine, followed by scalar conversion
and the source's output wiring. This is a specialized packed-word interpreter,
not `Netlist.run`. The reference side uses closed coefficient addresses,
committed-event tap ancestry, exact signed sums and positional bus encoding.
No child correctness premise is supplied by the caller.

The coefficient ROM uses the repaired conditional fold/full-table generator and
aligned bank selection. The taps child selects per-phase registers for short
periods and forwards RAM collisions for longer periods. Its independent
specification uses the exact ideal phase-indexed history in every storage mode.
-/
namespace Casper.PfbFirGeneric

structure Input where
  data : Nat → Nat → Nat
  sync : Bool
  en : Bool

abbrev History := Nat → Input
abbrev Coefficients := Casper.PfbFirCoeffGen.Coefficients
abbrev ResetPolicy := Casper.PfbFirCoeffGen.ResetPolicy

def portCount (c : Resolved) : Nat := c.streams * phaseLanes c
def inputPortWidth (c : Resolved) : Nat := componentsPerLane c * c.dataWidth
def outputPortWidth (c : Resolved) : Nat := componentsPerLane c * c.outputWidth
def coefficientLatency (c : Resolved) : Nat := (coefficientConfig c).latency
def tapLatency (c : Resolved) : Nat := Casper.PfbFirTaps.totalLatency (tapsConfig c)
def postLatency (c : Resolved) : Nat := tapLatency c + c.convLatency

/-- Public data ports use stream-major numbering; the packed bus is phase-major. -/
def inputWords (c : Resolved) (x : Input) : List Nat :=
  (List.range (portCount c)).map fun lane =>
    x.data (lane % c.streams) (lane / c.streams) % 2 ^ inputPortWidth c

def packInput (c : Resolved) (x : Input) : Nat :=
  Casper.PfbFirTaps.packWords (inputPortWidth c) (inputWords c x)

def inputSpecification (c : Resolved) (x : Input) : Nat :=
  Casper.PfbFirTaps.packPositional (inputPortWidth c) (inputWords c x)

theorem input_packing_correct (c : Resolved) (x : Input) :
    packInput c x = inputSpecification c x :=
  Casper.PfbFirTaps.packing_correct _ _

theorem input_shape (c : Resolved) (x : Input) :
    (inputWords c x).length = portCount c := by simp [inputWords]

theorem input_words_fit (c : Resolved) (x : Input) :
    ∀ word ∈ inputWords c x, word < 2 ^ inputPortWidth c := by
  intro word hw
  obtain ⟨lane, _, rfl⟩ := List.mem_map.mp hw
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem input_packing_roundtrip (c : Resolved) (x : Input) (lane : Nat)
    (hl : lane < portCount c) :
    Casper.PfbFirTaps.fieldBits (inputPortWidth c) (portCount c) lane (packInput c x) =
      x.data (lane % c.streams) (lane / c.streams) % 2 ^ inputPortWidth c := by
  rw [input_packing_correct]
  have h := Casper.PfbFirTaps.packed_field_roundtrip (inputPortWidth c) (inputWords c x)
    lane (input_words_fit c x) (by simpa [input_shape] using hl)
  simpa [inputSpecification, inputWords, List.getElem?_map, List.getElem?_range, hl] using h

def physicalPort (c : Resolved) (stream phase : Nat) : Nat := phase * c.streams + stream
def publicPort (c : Resolved) (stream phase : Nat) : Nat := stream * phaseLanes c + phase

theorem physical_port_coordinates (c : Resolved) (stream phase : Nat)
    (hs : stream < c.streams) :
    physicalPort c stream phase % c.streams = stream ∧
    physicalPort c stream phase / c.streams = phase := by
  have hp : 0 < c.streams := by omega
  constructor
  · simp [physicalPort, Nat.add_mod, Nat.mod_eq_of_lt hs]
  · unfold physicalPort
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hs]
    simp

theorem physical_port_injective (c : Resolved) (s p s' p' : Nat)
    (hs : s < c.streams) (hs' : s' < c.streams)
    (he : physicalPort c s p = physicalPort c s' p') : s = s' ∧ p = p' := by
  have h := physical_port_coordinates c s p hs
  have h' := physical_port_coordinates c s' p' hs'
  rw [he] at h
  exact ⟨by omega, by omega⟩

/-- Each tap coefficient is repeated for streams and adjacent real/imaginary
components. The tap order alone is reversed; phase order is unchanged. -/
def coefficientIndex (c : Resolved) (slot : Nat) : Nat :=
  (c.taps - 1 - slot / components c) * phaseLanes c +
    (slot % components c) / (componentsPerLane c * c.streams)

def coefficientReorder (c : Resolved) (words : List (BitVec c.coeffWidth)) : List Nat :=
  (List.range (c.taps * components c)).map fun slot =>
    (words[coefficientIndex c slot]?.getD 0).toNat

def mungeCoefficients (c : Resolved) (word : Nat) : Nat :=
  Casper.PfbFirTaps.packWords c.coeffWidth
    (coefficientReorder c
      (Casper.PfbFirCoeffGen.unpackWords c.coeffWidth (coefficientConfig c).count word))

def coefficientSpecification (c : Resolved) (words : List (BitVec c.coeffWidth)) : Nat :=
  Casper.PfbFirTaps.packPositional c.coeffWidth (coefficientReorder c words)

theorem coefficient_reorder_shape (c : Resolved) (words : List (BitVec c.coeffWidth)) :
    (coefficientReorder c words).length = c.taps * components c := by
  simp [coefficientReorder]

theorem coefficient_reorder_fit (c : Resolved) (words : List (BitVec c.coeffWidth)) :
    ∀ word ∈ coefficientReorder c words, word < 2 ^ c.coeffWidth := by
  intro word hw
  obtain ⟨slot, _, rfl⟩ := List.mem_map.mp hw
  exact (words[coefficientIndex c slot]?.getD 0).isLt

theorem coefficient_munge_correct (c : Resolved) (words : List (BitVec c.coeffWidth))
    (hw : words.length = (coefficientConfig c).count) :
    mungeCoefficients c (Casper.PfbFirCoeffGen.packed (coefficientConfig c) words).toNat =
      coefficientSpecification c words := by
  unfold mungeCoefficients
  exact (congrArg (fun ws => Casper.PfbFirTaps.packWords c.coeffWidth
    (coefficientReorder c ws))
      (Casper.PfbFirCoeffGen.packed_roundtrip (coefficientConfig c) words hw)).trans
        (Casper.PfbFirTaps.packing_correct _ _)

theorem coefficient_selection (c : Resolved) (words : List (BitVec c.coeffWidth))
    (slot : Nat) (hs : slot < c.taps * components c) :
    Casper.PfbFirTaps.fieldBits c.coeffWidth (c.taps * components c) slot
      (coefficientSpecification c words) =
      (words[coefficientIndex c slot]?.getD 0).toNat := by
  have h := Casper.PfbFirTaps.packed_field_roundtrip c.coeffWidth
    (coefficientReorder c words) slot (coefficient_reorder_fit c words)
    (by simpa [coefficient_reorder_shape] using hs)
  simpa [coefficientSpecification, coefficientReorder, List.getElem?_map,
    List.getElem?_range, hs] using h

theorem coefficient_child_count (c : Resolved) (he : c.taps % 2 = 0) :
    (coefficientConfig c).count = c.taps * phaseLanes c := by
  have ht : c.taps / 2 * 2 = c.taps := by
    have h := Nat.mod_add_div c.taps 2
    omega
  change 2 * (phaseLanes c * (c.taps / 2)) = c.taps * phaseLanes c
  calc
    _ = (c.taps / 2 * 2) * phaseLanes c := by ac_rfl
    _ = _ := by rw [ht]

/-- Range of the source's tap-reversal map, independently of coefficient values. -/
theorem reversed_coefficient_in_range (c : Resolved) (tap phase : Nat)
    (ht : tap < c.taps) (hp : phase < phaseLanes c) :
    (c.taps - 1 - tap) * phaseLanes c + phase < c.taps * phaseLanes c := by
  have hi : c.taps - 1 - tap + 1 ≤ c.taps := by omega
  have hm := Nat.mul_le_mul_right (phaseLanes c) hi
  simp only [Nat.add_mul, Nat.one_mul] at hm
  omega

def scalarPort (c : Resolved) (stream phase component : Nat) : Nat :=
  physicalPort c stream phase * componentsPerLane c + component

theorem scalar_port_range (c : Resolved) (stream phase component : Nat)
    (hs : stream < c.streams) (hp : phase < phaseLanes c)
    (hk : component < componentsPerLane c) :
    scalarPort c stream phase component < components c := by
  have hs' := Nat.mul_le_mul_right (componentsPerLane c) (Nat.succ_le_of_lt hs)
  have hp' := Nat.mul_le_mul_right (c.streams * componentsPerLane c) (Nat.succ_le_of_lt hp)
  simp only [Nat.succ_mul] at hs' hp'
  have hi : stream * componentsPerLane c + component < c.streams * componentsPerLane c := by
    omega
  have hm : scalarPort c stream phase component =
      phase * (c.streams * componentsPerLane c) +
        (stream * componentsPerLane c + component) := by
    simp only [scalarPort, physicalPort, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  have hc : components c = phaseLanes c * (c.streams * componentsPerLane c) := by
    unfold components dataLanes
    ac_rfl
  rw [hm, hc]
  omega

theorem coefficient_route (c : Resolved) (tap stream phase component : Nat)
    (hs : stream < c.streams) (hp : phase < phaseLanes c)
    (hk : component < componentsPerLane c) :
    coefficientIndex c (scalarPort c stream phase component + tap * components c) =
      (c.taps - 1 - tap) * phaseLanes c + phase := by
  have hl := scalar_port_range c stream phase component hs hp hk
  have hC : 0 < components c := by omega
  have hS : 0 < c.streams := by omega
  have hB : 0 < componentsPerLane c * c.streams :=
    Nat.mul_pos (components_per_lane_positive c) hS
  have hs' := Nat.mul_le_mul_right (componentsPerLane c) (Nat.succ_le_of_lt hs)
  simp only [Nat.succ_mul] at hs'
  have hi : stream * componentsPerLane c + component < componentsPerLane c * c.streams := by
    rw [Nat.mul_comm (componentsPerLane c) c.streams]
    omega
  have hm : scalarPort c stream phase component =
      phase * (componentsPerLane c * c.streams) +
        (stream * componentsPerLane c + component) := by
    simp only [scalarPort, physicalPort, Nat.add_mul]
    ac_rfl
  have hd : scalarPort c stream phase component / (componentsPerLane c * c.streams) = phase := by
    rw [hm, Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hi]
    simp
  simp only [coefficientIndex, Nat.add_mul_div_right _ _ hC,
    Nat.div_eq_of_lt hl, Nat.zero_add, Nat.add_mod,
    Nat.mul_mod, Nat.mod_self, Nat.mul_zero, Nat.zero_mod, Nat.add_zero,
    Nat.mod_eq_of_lt hl, hd]

/-- Coefficients preserve phase identity and repeat only across stream/component
coordinates, even when payload values happen to coincide. -/
theorem coefficient_route_in_range (c : Resolved) (tap stream phase component : Nat)
    (ht : tap < c.taps) (hs : stream < c.streams) (hp : phase < phaseLanes c)
    (hk : component < componentsPerLane c) (he : c.taps % 2 = 0) :
    coefficientIndex c (scalarPort c stream phase component + tap * components c) <
      (coefficientConfig c).count := by
  rw [coefficient_route c tap stream phase component hs hp hk, coefficient_child_count c he]
  exact reversed_coefficient_in_range c tap phase ht hp

def coefficientStage (policy : ResetPolicy) (c : Resolved) (coefficients : Coefficients)
    (x : History) (t : Nat) : Casper.PfbFirCoeffGen.Output (coefficientConfig c) Nat :=
  Casper.PfbFirCoeffGen.run policy (coefficientConfig c)
    (Casper.PfbFirCoeffGen.resolveROM (coefficientConfig c) coefficients) 0
    (fun n => packInput c (x n)) (fun n => (x n).sync) (fun n => (x n).en) t

def executableHistory (policy : ResetPolicy) (c : Resolved) (coefficients : Coefficients)
    (x : History) : Casper.PfbFirTaps.History := fun t =>
  { din := (coefficientStage policy c coefficients x t).data
    coeffs := mungeCoefficients c (coefficientStage policy c coefficients x t).coefficients.toNat
    sync := (coefficientStage policy c coefficients x t).sync
    en := (coefficientStage policy c coefficients x t).valid.getD true }

/-- Closed child input history, including initial ROM contents and the repaired
folded or full-table coefficient specification. -/
def referenceHistory (policy : ResetPolicy) (c : Resolved) (coefficients : Coefficients)
    (x : History) : Casper.PfbFirTaps.History := fun t =>
  { din := if t < coefficientLatency c then 0 else inputSpecification c (x (t - coefficientLatency c))
    coeffs := coefficientSpecification c
      (Casper.PfbFirCoeffGen.coefficientSpec policy (coefficientConfig c)
        (Casper.PfbFirCoeffGen.resolveROM (coefficientConfig c) coefficients)
        (fun n => (x n).sync) (fun n => (x n).en) t)
    sync := if t < coefficientLatency c then false else (x (t - coefficientLatency c)).sync
    en := if c.asyncMode then
      (if t < coefficientLatency c then false else (x (t - coefficientLatency c)).en)
      else true }

theorem child_history_correct (policy : ResetPolicy) (c : Resolved)
    (coefficients : Coefficients) (x : History) :
    executableHistory policy c coefficients x = referenceHistory policy c coefficients x := by
  funext t
  have hshape := Casper.PfbFirCoeffGen.coefficient_shape policy (coefficientConfig c)
    (Casper.PfbFirCoeffGen.resolveROM (coefficientConfig c) coefficients)
    (fun n => (x n).sync) (fun n => (x n).en) t
  rw [Casper.PfbFirCoeffGen.coefficients_refinement] at hshape
  simp only [executableHistory, coefficientStage, Casper.PfbFirCoeffGen.run_contract,
    Casper.PfbFirCoeffGen.specification]
  rw [coefficient_munge_correct c _ hshape]
  simp only [input_packing_correct]
  unfold referenceHistory coefficientLatency
  cases ha : c.asyncMode <;> simp [coefficientConfig, ha]

theorem child_input_alignment (policy : ResetPolicy) (c : Resolved)
    (coefficients : Coefficients) (x : History) (t : Nat) :
    (referenceHistory policy c coefficients x (t + coefficientLatency c)).din =
      inputSpecification c (x t) ∧
    (referenceHistory policy c coefficients x (t + coefficientLatency c)).sync = (x t).sync ∧
    (referenceHistory policy c coefficients x (t + coefficientLatency c)).en =
      (if c.asyncMode then (x t).en else true) := by
  have hfill : ¬ t + coefficientLatency c < coefficientLatency c := by omega
  simp [referenceHistory, hfill]

theorem tap_reset_priority (policy : ResetPolicy) (c : Resolved)
    (coefficients : Coefficients) (x : History) (t : Nat) (hs : (x t).sync = true) :
    Casper.PfbFirTaps.phaseExec (tapsConfig c) (executableHistory policy c coefficients x)
      (t + coefficientLatency c + 1) = 0 := by
  rw [child_history_correct]
  apply Casper.PfbFirTaps.phase_reset_priority
  simpa [referenceHistory] using hs

theorem tap_stall (policy : ResetPolicy) (c : Resolved)
    (coefficients : Coefficients) (x : History) (t : Nat)
    (ha : c.asyncMode = true) (hs : (x t).sync = false) (he : (x t).en = false) :
    Casper.PfbFirTaps.phaseExec (tapsConfig c) (executableHistory policy c coefficients x)
      (t + coefficientLatency c + 1) =
    Casper.PfbFirTaps.phaseExec (tapsConfig c) (executableHistory policy c coefficients x)
      (t + coefficientLatency c) := by
  rw [child_history_correct]
  apply Casper.PfbFirTaps.phase_stall
  · simpa [referenceHistory] using hs
  · simp [Casper.PfbFirTaps.enabled, tapsConfig, referenceHistory, ha, he]

def quantizer (c : Resolved) : Casper.BusConvertFamily.Quant :=
  match c.quantization with
  | .truncate => .truncate
  | .nearestAway => .roundAway
  | .nearestEven => .roundEven

/-- The signed input lane of the fixed converter passes its debus checks at
every index. Output lane settings play no role in validateInputLane. -/
theorem converter_input_lane_ready (c : Resolved) (hv : c.Valid) (index : Nat)
    (lane : Casper.BusConvertFamily.RawLane) (hw : lane.nIn = (sumWidth c : Int))
    (hp : lane.bpIn = scaledBinaryPoint c) (ht : lane.typeIn = 1) :
    Casper.BusConvertFamily.validateInputLane index lane = .ok () := by
  have hd : 0 < c.dataWidth := hv.2.2.2.2.1
  have hpos : ¬ (sumWidth c : Int) ≤ 0 := by unfold sumWidth; omega
  have hfit := valid_converter_input_format c hv
  have hexcess : ¬ (sumWidth c : Int) < scaledBinaryPoint c := by omega
  simp only [Casper.BusConvertFamily.validateInputLane, hw, hp, ht, if_neg hpos,
    if_neg hexcess] <;> rfl

/-- bus_scale preserves the bits. Admitted requests pass converter_input_lane_ready
before using this signed saturating conversion. -/
def scalarBits (c : Resolved) (value : Int) : Nat :=
  (Casper.BusConvertFamily.conversion (quantizer c) .saturate c.outputWidth
    (scaledBinaryPoint c) (outputBinaryPoint c) value).getD 0

theorem scalar_conversion_present (c : Resolved) (value : Int) :
    Casper.BusConvertFamily.conversion (quantizer c) .saturate c.outputWidth
      (scaledBinaryPoint c) (outputBinaryPoint c) value = some (scalarBits c value) := rfl

theorem scalar_conversion_contract (c : Resolved) (value : Int) (hw : 0 < c.outputWidth) :
    Casper.BusConvertFamily.ConversionContract (quantizer c) .saturate c.outputWidth
      (scaledBinaryPoint c) (outputBinaryPoint c) value (some (scalarBits c value)) := by
  rw [← scalar_conversion_present]
  exact Casper.BusConvertFamily.conversion_contract _ _ _ hw _ _ _

theorem scalar_bits_fit (c : Resolved) (value : Int) :
    scalarBits c value < 2 ^ c.outputWidth :=
  Casper.BusConvertFamily.conversion_some_bound _ _ _ _ _ _ _
    (scalar_conversion_present c value)

open Casper.ComplexConvert in
theorem scalar_saturation_bounds (c : Resolved) (value : Int) (hw : 0 < c.outputWidth) :
    let y := signedDecode c.outputWidth (scalarBits c value)
    (-(2 : Int) ^ (c.outputWidth - 1)) ≤ y ∧ y ≤ (2 : Int) ^ (c.outputWidth - 1) - 1 := by
  have h := signedDecode_range c.outputWidth hw _ (scalar_bits_fit c value)
  simp only [InSignedRange, pow2, Int.natCast_pow, show ((2 : Nat) : Int) = 2 by rfl] at h
  dsimp only
  omega

open Casper.ComplexConvert in
theorem scalar_positive_full_scale_saturates (c : Resolved) (value : Int) (hw : 0 < c.outputWidth)
    (hover : (2 : Int) ^ (c.outputWidth - 1) ≤
      requantize (quantizer c) value (scaledBinaryPoint c) (outputBinaryPoint c)) :
    signedDecode c.outputWidth (scalarBits c value) = (2 : Int) ^ (c.outputWidth - 1) - 1 := by
  change signedDecode c.outputWidth (convertBits (quantizer c) .saturate c.outputWidth
    (scaledBinaryPoint c) (outputBinaryPoint c) value) = _
  rw [convertBits_decode _ _ _ hw]
  have hp : 0 < (2 : Int) ^ (c.outputWidth - 1) := Int.pow_pos (by decide)
  simp only [fit, pow2, Int.natCast_pow, show ((2 : Nat) : Int) = 2 by rfl]
  split <;> omega

def convertBus (c : Resolved) (word : Nat) : Nat :=
  Casper.PfbFirTaps.packWords c.outputWidth
    ((List.range (Casper.PfbFirTaps.components (tapsConfig c))).map fun lane =>
      scalarBits c (Casper.PfbFirTaps.signedDecode
        (Casper.PfbFirTaps.outputWidth (tapsConfig c))
        (Casper.PfbFirTaps.fieldBits (Casper.PfbFirTaps.outputWidth (tapsConfig c))
          (Casper.PfbFirTaps.components (tapsConfig c)) lane word)))

def convertedSpecification (c : Resolved) (h : Casper.PfbFirTaps.History) (t : Nat) : Nat :=
  Casper.PfbFirTaps.packPositional c.outputWidth
    ((List.range (Casper.PfbFirTaps.components (tapsConfig c))).map fun lane =>
      scalarBits c (Casper.PfbFirTaps.laneSumSpec (tapsConfig c) h t lane))

theorem conversion_bus_correct (c : Resolved) (h : Casper.PfbFirTaps.History) (t : Nat)
    (hd : 0 < c.dataWidth) (hc : 0 < c.coeffWidth) :
    convertBus c (Casper.PfbFirTaps.arithmeticSpec (tapsConfig c) h t) =
      convertedSpecification c h t := by
  unfold convertBus convertedSpecification
  rw [Casper.PfbFirTaps.packing_correct]
  congr 1
  apply List.map_congr_left
  intro lane hl
  have hlt : lane < Casper.PfbFirTaps.components (tapsConfig c) := List.mem_range.mp hl
  rw [Casper.PfbFirTaps.packed_output_lane_decodes_exactly (tapsConfig c) h t lane hd hc hlt]

theorem converted_scalar_roundtrip (c : Resolved) (h : Casper.PfbFirTaps.History)
    (t lane : Nat) (hl : lane < Casper.PfbFirTaps.components (tapsConfig c)) :
    Casper.PfbFirTaps.fieldBits c.outputWidth
      (Casper.PfbFirTaps.components (tapsConfig c)) lane (convertedSpecification c h t) =
      scalarBits c (Casper.PfbFirTaps.laneSumSpec (tapsConfig c) h t lane) := by
  have hf : ∀ word ∈ ((List.range (Casper.PfbFirTaps.components (tapsConfig c))).map fun k =>
      scalarBits c (Casper.PfbFirTaps.laneSumSpec (tapsConfig c) h t k)),
      word < 2 ^ c.outputWidth := by
    intro word hw
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hw
    exact scalar_bits_fit c _
  have hr := Casper.PfbFirTaps.packed_field_roundtrip c.outputWidth
    ((List.range (Casper.PfbFirTaps.components (tapsConfig c))).map fun k =>
      scalarBits c (Casper.PfbFirTaps.laneSumSpec (tapsConfig c) h t k)) lane hf
    (by simpa using hl)
  simpa [convertedSpecification, List.getElem?_map, List.getElem?_range, hl] using hr

theorem executable_scalar_conversion_contract (c : Resolved) (h : Casper.PfbFirTaps.History)
    (t lane : Nat) (hl : lane < Casper.PfbFirTaps.components (tapsConfig c))
    (hd : 0 < c.dataWidth) (hc : 0 < c.coeffWidth) (hw : 0 < c.outputWidth) :
    Casper.BusConvertFamily.ConversionContract (quantizer c) .saturate c.outputWidth
      (scaledBinaryPoint c) (outputBinaryPoint c)
      (Casper.PfbFirTaps.laneSumSpec (tapsConfig c) h t lane)
      (some (Casper.PfbFirTaps.fieldBits c.outputWidth
        (Casper.PfbFirTaps.components (tapsConfig c)) lane
        (convertBus c (Casper.PfbFirTaps.arithmeticSpec (tapsConfig c) h t)))) := by
  rw [conversion_bus_correct c h t hd hc, converted_scalar_roundtrip c h t lane hl]
  exact scalar_conversion_contract c _ hw

/-- Reconnect each phase-major physical field to its stream-major public port. -/
def externalWords (c : Resolved) (word : Nat) : List Nat :=
  (List.range (portCount c)).map fun port =>
    Casper.PfbFirTaps.fieldBits (outputPortWidth c) (portCount c)
      (physicalPort c (port / phaseLanes c) (port % phaseLanes c)) word

theorem external_shape (c : Resolved) (word : Nat) :
    (externalWords c word).length = portCount c := by simp [externalWords]

theorem external_word_fit (c : Resolved) (word : Nat) :
    ∀ value ∈ externalWords c word, value < 2 ^ outputPortWidth c := by
  intro value hv
  obtain ⟨port, _, rfl⟩ := List.mem_map.mp hv
  exact Casper.PfbFirTaps.fieldBits_fit _ _ _ _

theorem public_output_port (c : Resolved) (word stream phase : Nat)
    (hs : stream < c.streams) (hp : phase < phaseLanes c) :
    (externalWords c word)[publicPort c stream phase]? =
      some (Casper.PfbFirTaps.fieldBits (outputPortWidth c) (portCount c)
        (physicalPort c stream phase) word) := by
  have hP : 0 < phaseLanes c := Nat.two_pow_pos _
  have hmul := Nat.mul_le_mul_right (phaseLanes c) (Nat.succ_le_of_lt hs)
  simp only [Nat.succ_mul] at hmul
  have hi : publicPort c stream phase < portCount c := by
    unfold publicPort portCount
    omega
  have hd : publicPort c stream phase / phaseLanes c = stream := by
    unfold publicPort
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hp]
    simp
  have hm : publicPort c stream phase % phaseLanes c = phase := by
    simp [publicPort, Nat.add_mod, Nat.mod_eq_of_lt hp]
  simp [externalWords, List.getElem?_map, List.getElem?_range, hi, hd, hm]

def inputOrigin (c : Resolved) (tapClock : Nat) : Option Nat :=
  Casper.PfbFirCoeffGen.delay none (coefficientLatency c) (fun n => some n) tapClock

def originSpecification (c : Resolved) (tapClock : Nat) : Option Nat :=
  if tapClock < coefficientLatency c then none else some (tapClock - coefficientLatency c)

theorem input_origin_correct (c : Resolved) (tapClock : Nat) :
    inputOrigin c tapClock = originSpecification c tapClock :=
  Casper.PfbCoeffGen.Runtime.delay_closed _ _ _ _

structure Packet where
  tapClock : Nat
  origin : Option Nat
  tapOrigins : List (Option Nat)
  data : List Nat
  deriving DecidableEq

def finishPacket (c : Resolved) (p : Casper.PfbFirTaps.OutputPacket) : Packet :=
  { tapClock := p.origin
    origin := inputOrigin c p.origin
    tapOrigins := p.taps.map fun sample => sample.origin.bind (inputOrigin c)
    data := externalWords c (convertBus c p.bits) }

def referencePacket (c : Resolved) (h : Casper.PfbFirTaps.History) (t : Nat) : Packet :=
  { tapClock := t
    origin := originSpecification c t
    tapOrigins := (Casper.PfbFirTaps.referenceFrame (tapsConfig c) h t).map
      fun sample => sample.origin.bind (originSpecification c)
    data := externalWords c (convertedSpecification c h t) }

theorem finish_packet_correct (c : Resolved) (h : Casper.PfbFirTaps.History) (t : Nat)
    (hd : 0 < c.dataWidth) (hc : 0 < c.coeffWidth) :
    finishPacket c (Casper.PfbFirTaps.referencePacket (tapsConfig c) h t) =
      referencePacket c h t := by
  have ho : inputOrigin c = originSpecification c := funext (input_origin_correct c)
  simp only [finishPacket, Casper.PfbFirTaps.referencePacket, referencePacket,
    conversion_bus_correct c h t hd hc, ho]

def packetStage (c : Resolved) (h : Casper.PfbFirTaps.History) (t : Nat) : Option Packet :=
  Casper.PfbFirTaps.registers
    (fun n => (Casper.PfbFirTaps.executePacket (tapsConfig c) h n).map (finishPacket c))
    c.convLatency t

def packetStageSpecification (c : Resolved) (h : Casper.PfbFirTaps.History) (t : Nat) : Option Packet :=
  if postLatency c ≤ t then some (referencePacket c h (t - postLatency c)) else none

theorem packet_stage_correct (c : Resolved) (h : Casper.PfbFirTaps.History) (t : Nat)
    (ht : 0 < c.taps) (hd : 0 < c.dataWidth) (hc : 0 < c.coeffWidth) :
    packetStage c h t = packetStageSpecification c h t := by
  unfold packetStage
  rw [Casper.PfbFirTaps.registers_clock]
  by_cases hconv : c.convLatency ≤ t
  · simp only [hconv, ↓reduceIte,
      Casper.PfbFirTaps.packet_contract (tapsConfig c) h _ ht,
      Casper.PfbFirTaps.packetSpecification]
    by_cases hpost : postLatency c ≤ t
    · have htl : Casper.PfbFirTaps.totalLatency (tapsConfig c) ≤ t - c.convLatency := by
        unfold postLatency tapLatency at hpost
        omega
      simp only [htl, ↓reduceIte, Option.map_some, finish_packet_correct c h _ hd hc]
      simp only [packetStageSpecification, hpost, ↓reduceIte]
      simp only [postLatency, tapLatency, Nat.sub_sub, Nat.add_comm]
    · have htl : ¬ Casper.PfbFirTaps.totalLatency (tapsConfig c) ≤ t - c.convLatency := by
        unfold postLatency tapLatency at hpost
        omega
      simp [htl, packetStageSpecification, hpost]
  · have hpost : ¬ postLatency c ≤ t := by unfold postLatency; omega
    simp [hconv, packetStageSpecification, hpost]

structure Output where
  data : Option (List Nat)
  syncOut : Option Bool
  valid : Option Bool
  deriving DecidableEq

def outputStage (c : Resolved) (h : Casper.PfbFirTaps.History) (t : Nat) : Output :=
  { data := (packetStage c h t).map Packet.data
    syncOut := Casper.PfbFirTaps.registers
      (fun n => (Casper.PfbFirTaps.execute (tapsConfig c) h n).syncOut) c.convLatency t
    valid := Casper.PfbFirTaps.registers
      (fun n => (Casper.PfbFirTaps.execute (tapsConfig c) h n).dvalid) c.convLatency t }

def outputStageSpecification (c : Resolved) (h : Casper.PfbFirTaps.History) (t : Nat) : Output :=
  if postLatency c ≤ t then
    { data := some (externalWords c (convertedSpecification c h (t - postLatency c)))
      syncOut := some (Casper.PfbFirTaps.syncSpec (tapsConfig c) h (t - postLatency c))
      valid := if c.asyncMode then some ((h (t - postLatency c)).en) else none }
  else ⟨none, none, none⟩

theorem output_stage_correct (c : Resolved) (h : Casper.PfbFirTaps.History) (t : Nat)
    (ht : 0 < c.taps) (hd : 0 < c.dataWidth) (hc : 0 < c.coeffWidth) :
    outputStage c h t = outputStageSpecification c h t := by
  simp only [outputStage, packet_stage_correct c h t ht hd hc,
    Casper.PfbFirTaps.registers_clock]
  by_cases hconv : c.convLatency ≤ t
  · simp only [hconv, ↓reduceIte,
      Casper.PfbFirTaps.public_outputs_correct (tapsConfig c) h _ ht,
      Casper.PfbFirTaps.specification]
    by_cases hpost : postLatency c ≤ t
    · have htl : Casper.PfbFirTaps.totalLatency (tapsConfig c) ≤ t - c.convLatency := by
        unfold postLatency tapLatency at hpost
        omega
      have he : t - c.convLatency - Casper.PfbFirTaps.totalLatency (tapsConfig c) =
          t - postLatency c := by simp [postLatency, tapLatency, Nat.sub_sub, Nat.add_comm]
      simp only [htl, ↓reduceIte, he, packetStageSpecification, hpost, Option.map_some,
        referencePacket, outputStageSpecification]
      rfl
    · have htl : ¬ Casper.PfbFirTaps.totalLatency (tapsConfig c) ≤ t - c.convLatency := by
        unfold postLatency tapLatency at hpost
        omega
      simp [htl, packetStageSpecification, hpost, outputStageSpecification]
  · have hpost : ¬ postLatency c ≤ t := by unfold postLatency; omega
    simp [hconv, packetStageSpecification, hpost, outputStageSpecification]

def execute (policy : ResetPolicy) (c : Resolved) (coefficients : Coefficients)
    (x : History) (t : Nat) : Output :=
  outputStage c (executableHistory policy c coefficients x) t

def specification (policy : ResetPolicy) (c : Resolved) (coefficients : Coefficients)
    (x : History) (t : Nat) : Output :=
  outputStageSpecification c (referenceHistory policy c coefficients x) t

def executePacket (policy : ResetPolicy) (c : Resolved) (coefficients : Coefficients)
    (x : History) (t : Nat) : Option Packet :=
  packetStage c (executableHistory policy c coefficients x) t

def packetSpecification (policy : ResetPolicy) (c : Resolved) (coefficients : Coefficients)
    (x : History) (t : Nat) : Option Packet :=
  packetStageSpecification c (referenceHistory policy c coefficients x) t

theorem public_outputs_correct (policy : ResetPolicy) (c : Resolved)
    (coefficients : Coefficients) (x : History) (t : Nat)
    (ht : 0 < c.taps) (hd : 0 < c.dataWidth) (hc : 0 < c.coeffWidth) :
    execute policy c coefficients x t = specification policy c coefficients x t := by
  unfold execute specification
  rw [output_stage_correct c _ t ht hd hc, child_history_correct]

theorem packet_contract (policy : ResetPolicy) (c : Resolved)
    (coefficients : Coefficients) (x : History) (t : Nat)
    (ht : 0 < c.taps) (hd : 0 < c.dataWidth) (hc : 0 < c.coeffWidth) :
    executePacket policy c coefficients x t = packetSpecification policy c coefficients x t := by
  unfold executePacket packetSpecification
  rw [packet_stage_correct c _ t ht hd hc, child_history_correct]

/-- When the source selects RAM, its state is related to independently selected
committed events. Short-period register storage has no RAM-state obligation. -/
theorem state_contract (policy : ResetPolicy) (c : Resolved)
    (coefficients : Coefficients) (x : History) (t : Nat) (ht : 0 < c.taps) :
    Casper.PfbFirTaps.historyStorage (tapsConfig c) = .ram →
    Casper.PfbFirTaps.MachineInvariant (tapsConfig c) (referenceHistory policy c coefficients x) t
      (Casper.PfbFirTaps.run (tapsConfig c) (executableHistory policy c coefficients x) t) := by
  intro hram
  rw [child_history_correct]
  have hd : 0 < Casper.PfbFirTaps.readLatency (tapsConfig c) := by
    unfold Casper.PfbFirTaps.historyStorage Casper.PfbFirTaps.storage at hram
    split at hram
    · cases hram
    · split at hram
      · cases hram
      · rename_i hnot; omega
  exact Casper.PfbFirTaps.run_invariant _ _ _ ht hd

/-- CASPER-066: the composed child history has exact phase-indexed ancestry
across register and RAM storage, for every collision oracle and input history. -/
theorem repaired_tap_history (policy : ResetPolicy) (c : Resolved)
    (coefficients : Coefficients) (x : History) (t : Nat)
    (oracle : Casper.PfbFirTaps.CollisionOracle) (ht : 0 < c.taps) :
    Casper.PfbFirTaps.executeFrameWithOracle (tapsConfig c)
      (executableHistory policy c coefficients x) oracle t =
    Casper.PfbFirTaps.referenceFrame (tapsConfig c)
      (referenceHistory policy c coefficients x) t := by
  rw [child_history_correct]
  exact Casper.PfbFirTaps.executeFrameWithOracle_correct _ _ _ _ ht

theorem pipeline_fill (policy : ResetPolicy) (c : Resolved)
    (coefficients : Coefficients) (x : History) (t : Nat)
    (ht : 0 < c.taps) (hd : 0 < c.dataWidth) (hc : 0 < c.coeffWidth)
    (hfill : t < postLatency c) :
    execute policy c coefficients x t = ⟨none, none, none⟩ := by
  rw [public_outputs_correct policy c coefficients x t ht hd hc]
  simp [specification, outputStageSpecification, show ¬ postLatency c ≤ t by omega]

/-- Every internal tap input clock has one output clock. During pipeline fill
the delayed data and sync are zero while coefficients follow the ROM startup. -/
theorem tap_clock_delivery (policy : ResetPolicy) (c : Resolved)
    (coefficients : Coefficients) (x : History) (t : Nat)
    (ht : 0 < c.taps) (hd : 0 < c.dataWidth) (hc : 0 < c.coeffWidth) :
    executePacket policy c coefficients x (t + postLatency c) =
      some (referencePacket c (referenceHistory policy c coefficients x) t) := by
  rw [packet_contract policy c coefficients x _ ht hd hc]
  simp [packetSpecification, packetStageSpecification]

/-- Original input identities start only after the coefficient pipeline fills. -/
theorem output_identity (policy : ResetPolicy) (c : Resolved)
    (coefficients : Coefficients) (x : History) (t : Nat)
    (ht : 0 < c.taps) (hd : 0 < c.dataWidth) (hc : 0 < c.coeffWidth) :
    (executePacket policy c coefficients x
      (t + coefficientLatency c + postLatency c)).bind Packet.origin = some t := by
  rw [tap_clock_delivery policy c coefficients x _ ht hd hc]
  simp [referencePacket, originSpecification]

theorem output_progress (policy : ResetPolicy) (c : Resolved)
    (coefficients : Coefficients) (x : History) (t : Nat)
    (ht : 0 < c.taps) (hd : 0 < c.dataWidth) (hc : 0 < c.coeffWidth)
    (ha : c.asyncMode = true) (he : (x t).en = true) :
    (execute policy c coefficients x
      (t + coefficientLatency c + postLatency c)).valid = some true := by
  rw [public_outputs_correct policy c coefficients x _ ht hd hc]
  simp [specification, outputStageSpecification, referenceHistory, ha, he]

theorem output_order (c : Resolved) (a b : Nat) :
    a + coefficientLatency c + postLatency c < b + coefficientLatency c + postLatency c ↔ a < b := by
  omega

theorem unbounded_progress (policy : ResetPolicy) (c : Resolved)
    (coefficients : Coefficients) (x : History)
    (ht : 0 < c.taps) (hd : 0 < c.dataWidth) (hc : 0 < c.coeffWidth)
    (ha : c.asyncMode = true) (service : ∀ n, ∃ t, n ≤ t ∧ (x t).en = true) :
    ∀ n, ∃ t, n ≤ t ∧ (execute policy c coefficients x t).valid = some true := by
  intro n
  obtain ⟨u, hu, he⟩ := service n
  exact ⟨u + coefficientLatency c + postLatency c, by omega,
    output_progress policy c coefficients x u ht hd hc ha he⟩


/-! ## Generated wrapper graph (Gate G1)

This graph records the actual wrapper nodes and numbered ports in the repaired
active (non-stub) initializer, including the floating branch. Coefficient generation and taps are
hierarchical child nodes whose internals are governed by the imported contracts.
A `BoundaryPath` proves their external wrapper wiring. The separate legacy SLX
obstruction is not an edge in this generated wrapper graph.
-/

def generatedBaseNodes : List SourceNode :=
  [.sync, .busCreate, .coefficients, .coefficientMunge, .taps, .busExpand, .syncOut]

def generatedDataNodes (c : Resolved) : List SourceNode :=
  (List.range c.streams).flatMap fun stream =>
    (List.range (phaseLanes c)).flatMap fun phase =>
      [.inputData stream phase, .outputData stream phase]

def generatedNodes (c : Resolved) (floating : Bool) : List SourceNode :=
  generatedBaseNodes ++
    (if floating then [] else [.scale, .convert, .syncDelay]) ++
    (if c.asyncMode then [.enable, .validOut] ++
      (if floating then [] else [.validDelay]) else []) ++ generatedDataNodes c

def generatedCommonWires : List SourceWire :=
  [((.sync, 1), (.coefficients, 1)),
   ((.busCreate, 1), (.coefficients, 2)),
   ((.coefficients, 1), (.taps, 1)),
   ((.coefficients, 2), (.taps, 2)),
   ((.coefficients, 3), (.coefficientMunge, 1)),
   ((.coefficientMunge, 1), (.taps, 3))]

def generatedOutputWires (floating : Bool) : List SourceWire :=
  if floating then
    [((.taps, 2), (.busExpand, 1)),
     ((.taps, 1), (.syncOut, 1))]
  else
    [((.taps, 2), (.scale, 1)),
     ((.scale, 1), (.convert, 1)),
     ((.convert, 1), (.busExpand, 1)),
     ((.taps, 1), (.syncDelay, 1)),
     ((.syncDelay, 1), (.syncOut, 1))]

def generatedAsyncWires (floating : Bool) : List SourceWire :=
  [((.enable, 1), (.coefficients, 3)),
   ((.coefficients, 4), (.taps, 4))] ++
    (if floating then [((.taps, 3), (.validOut, 1))]
     else [((.taps, 3), (.validDelay, 1)),
           ((.validDelay, 1), (.validOut, 1))])

def generatedDataWires (c : Resolved) : List SourceWire :=
  (List.range c.streams).flatMap fun stream =>
    (List.range (phaseLanes c)).flatMap fun phase => dataPortWires c stream phase

def generatedWires (c : Resolved) (floating : Bool) : List SourceWire :=
  generatedCommonWires ++ generatedOutputWires floating ++
    (if c.asyncMode then generatedAsyncWires floating else []) ++ generatedDataWires c

def generatedInputArity (c : Resolved) : SourceNode → Nat
  | .sync | .enable | .inputData _ _ => 0
  | .busCreate => dataLanes c
  | .coefficients => if c.asyncMode then 3 else 2
  | .taps => if c.asyncMode then 4 else 3
  | .coefficientMunge | .scale | .convert | .busExpand | .syncDelay | .validDelay
  | .syncOut | .validOut | .outputData _ _ => 1

def generatedOutputArity (c : Resolved) : SourceNode → Nat
  | .sync | .enable | .inputData _ _ | .busCreate | .coefficientMunge
  | .scale | .convert | .syncDelay | .validDelay => 1
  | .coefficients => if c.asyncMode then 4 else 3
  | .taps => if c.asyncMode then 3 else 2
  | .busExpand => dataLanes c
  | .syncOut | .validOut | .outputData _ _ => 0

def GeneratedInputEndpoint (c : Resolved) (floating : Bool) (p : SourcePort) : Prop :=
  p.1 ∈ generatedNodes c floating ∧ 0 < p.2 ∧ p.2 ≤ generatedInputArity c p.1

def GeneratedOutputEndpoint (c : Resolved) (floating : Bool) (p : SourcePort) : Prop :=
  p.1 ∈ generatedNodes c floating ∧ 0 < p.2 ∧ p.2 ≤ generatedOutputArity c p.1

def WireEndpointsExist (c : Resolved) (floating : Bool) (w : SourceWire) : Prop :=
  GeneratedOutputEndpoint c floating w.1 ∧ GeneratedInputEndpoint c floating w.2

/-- Public obligations are defined from the mask interface, independently of the
generated node and wire lists. In particular, `syncOut` is always required. -/
def PublicOutput (c : Resolved) : SourceNode → Prop
  | .syncOut => True
  | .validOut => c.asyncMode = true
  | .outputData stream phase => stream < c.streams ∧ phase < phaseLanes c
  | _ => False

def InternalNode : SourceNode → Prop
  | .busCreate | .coefficients | .coefficientMunge | .taps | .scale | .convert
  | .busExpand | .syncDelay | .validDelay => True
  | _ => False

def ConcreteDriver (c : Resolved) (floating : Bool) (output : SourceNode) : Prop :=
  ∃ source : SourcePort,
    (source, (output, 1)) ∈ generatedWires c floating ∧
    WireEndpointsExist c floating (source, (output, 1)) ∧ InternalNode source.1

/-- Non-reflexive reachability through actual wrapper wires. Traversing a child
node is a hierarchical boundary step, not a claim about that child's internals. -/
inductive BoundaryPath (c : Resolved) (floating : Bool) : SourceNode → SourceNode → Prop
  | wire {source target : SourcePort} :
      (source, target) ∈ generatedWires c floating →
      BoundaryPath c floating source.1 target.1
  | join {a b d : SourceNode} : BoundaryPath c floating a b →
      BoundaryPath c floating b d → BoundaryPath c floating a d

end Casper.PfbFirGeneric
