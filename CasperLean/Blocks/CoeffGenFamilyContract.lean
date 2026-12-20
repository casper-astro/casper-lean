import CasperLean.Mathlib
import CasperLean.Core.Ports
import CasperLean.Blocks.CoeffGenFamilyModel

namespace Casper.CoeffGenFamily

open Casper.Blocks

theorem modulus_positive (bits : Nat) : 0 < modulus bits := by
  exact Nat.pow_pos (by decide)

/-- Exact `2^(width-1)` rounding grid and scaling (`coeff_gen_init.m:185-186`). -/
theorem static_scaled_exact (c : StaticConfig) (sample : Rat) :
    staticScaled c sample = sample * powTwo ((c.width : Int) - 1) := rfl

theorem static_requested_value_exact (c : StaticConfig) (sample : Rat) :
    staticRequestedValue c sample =
      (staticRoundedInteger c sample : Rat) / powTwo ((c.width : Int) - 1) := rfl

/-- Exact closed form `1 - 2^(1-width) = 1 - 1 / 2^(width-1)` for `width ≥ 1`
(`coeff_gen_init.m:197-198`). -/
theorem static_positive_rail_exact (width : Nat) (hw : 0 < width) :
    staticPositiveRail width = 1 - 1 / ((2 ^ (width - 1) : Nat) : Rat) := by
  obtain ⟨k, rfl⟩ : ∃ k, width = k + 1 := ⟨width - 1, by omega⟩
  have hk : (1 : Int) - ((k + 1 : Nat) : Int) = -(k : Int) := by omega
  simp only [staticPositiveRail, hk, Nat.add_sub_cancel]
  by_cases h0 : k = 0
  · subst h0
    simp [powTwo]
  · have hneg : (-(k : Int)) < 0 := by omega
    have hk0 : 0 < k := by omega
    simp [powTwo, hk0]

/-- Restated witness for CASPER-052 and CASPER-053: fixed singleton constants
round at the `2^(width-1)` grid and clamp to the signed positive rail
`1 - 2^(1 - width)`; floating singletons bypass fixed rounding/clamping. The
grid and the rail are pinned to their exact closed forms (not merely to
`staticPositiveRail`), so changing the rail, its exponent, or the grid breaks
this theorem. -/
theorem static_rounding_contract (c : StaticConfig) (sample : Rat)
    (_hf : c.format = .fixed) :
    FeedbackOsc.NearestSpec (decide (0 ≤ (staticScaled c sample).num))
      (staticScaled c sample).num ((staticScaled c sample).den : Int)
      (staticRoundedInteger c sample) ∧
    staticClampedRequestedValue c sample ≤ staticPositiveRail c.width ∧
    staticScaled c sample = sample * powTwo ((c.width : Int) - 1) ∧
    staticRequestedValue c sample =
      (staticRoundedInteger c sample : Rat) / powTwo ((c.width : Int) - 1) ∧
    staticPositiveRail c.width = 1 - 1 / ((2 ^ (c.width - 1) : Nat) : Rat) ∧
    -powTwo (-(c.width : Int)) ≤ staticRequestedValue c sample - sample ∧
    staticRequestedValue c sample - sample ≤ powTwo (-(c.width : Int)) := by
  let grid := powTwo ((c.width : Int) - 1)
  obtain ⟨k, hk⟩ : ∃ k, c.width = k + 1 := ⟨c.width - 1, by have := c.widthPositive; omega⟩
  have geq : grid = (2 : Rat)^k := by
    unfold grid powTwo
    rw [hk, show ((k + 1 : Nat) : Int) - 1 = (k : Int) by omega]
    simp
  have hg : 0 < grid := by rw [geq]; positivity
  have hhalf : powTwo (-(c.width : Int)) = (1 / 2 : Rat) / grid := by
    rw [geq, hk, powTwo, ite_eq_left (by omega), neg_neg, show ((k + 1 : Nat) : Int).toNat = k + 1 by omega]
    rw [pow_succ]
    field_simp
  let x := staticScaled c sample
  have hd := x.den_pos
  have hnear := FeedbackOsc.nearest_error (decide (0 ≤ x.num)) x.num (x.den : Int) (by omega)
  change -(x.den : Int) ≤ 2 * (x.num - (x.den : Int) * staticRoundedInteger c sample) ∧
    2 * (x.num - (x.den : Int) * staticRoundedInteger c sample) ≤ (x.den : Int) at hnear
  have hn : -((x.den : Nat) : Rat) ≤ 2 * ((x.num : Rat) - (x.den : Rat) * staticRoundedInteger c sample) ∧
      2 * ((x.num : Rat) - (x.den : Rat) * staticRoundedInteger c sample) ≤ (x.den : Rat) := by
    exact_mod_cast hnear
  have hx : x * (x.den : Rat) = x.num := by
    exact (eq_div_iff (by positivity : (x.den : Rat) ≠ 0)).mp (Rat.num_div_den x).symm
  have hnear' : |(staticRoundedInteger c sample : Rat) - x| ≤ 1 / 2 := by
    rw [abs_le]
    constructor <;> apply le_of_mul_le_mul_right _ (show (0 : Rat) < x.den by positivity) <;>
      linarith only [hx, hn.1, hn.2]
  have herr : -powTwo (-(c.width : Int)) ≤ staticRequestedValue c sample - sample ∧
      staticRequestedValue c sample - sample ≤ powTwo (-(c.width : Int)) := by
    have heq : staticRequestedValue c sample - sample =
        ((staticRoundedInteger c sample : Rat) - x) / grid := by
      change _ / grid - sample = (_ - sample * grid) / grid
      rw [sub_div, mul_div_cancel_right₀ _ hg.ne']
    rw [← abs_le, heq, hhalf, abs_div, abs_of_pos hg]
    exact div_le_div_of_nonneg_right hnear' hg.le
  refine ⟨FeedbackOsc.nearest_contract _ _ _, ?_, ?_, ?_, ?_, herr.1, herr.2⟩
  · unfold staticClampedRequestedValue
    split
    · exact Rat.le_refl
    · rename_i h
      exact Rat.le_of_lt (Rat.not_le.mp h)
  · exact static_scaled_exact c sample
  · exact static_requested_value_exact c sample
  · exact static_positive_rail_exact c.width c.widthPositive

/-- Half-LSB (`2^(-width)`) rational rounding accuracy for fixed-point singletons,
matching `bin_pt = coeff_bit_width - 1` (`1 LSB = 2^(1 - width)`, `0.5 LSB = 2^(-width)`). -/
theorem static_half_lsb_accuracy (c : StaticConfig) (sample : Rat)
    (hf : c.format = .fixed) :
    |staticRequestedValue c sample - sample| ≤ powTwo (-(c.width : Int)) ∧
    (sample ≤ staticPositiveRail c.width →
      |staticClampedRequestedValue c sample - sample| ≤ powTwo (-(c.width : Int))) := by
  have h := static_rounding_contract c sample hf
  have hlo := h.2.2.2.2.2.1
  have hhi := h.2.2.2.2.2.2
  have habs : |staticRequestedValue c sample - sample| ≤ powTwo (-(c.width : Int)) := by
    rw [abs_le]
    exact ⟨hlo, hhi⟩
  refine ⟨habs, fun hrail => ?_⟩
  unfold staticClampedRequestedValue
  split
  · rename_i hclamp
    rw [abs_le]
    constructor <;> linarith
  · exact habs

/-- Exact half-step error at the resolved rational scaling boundary. -/
theorem static_rounding_error (c : StaticConfig) (sample : Rat) :
    let x := staticScaled c sample;
    -(x.den : Int) ≤ 2 * (x.num - (x.den : Int) * staticRoundedInteger c sample) ∧
    2 * (x.num - (x.den : Int) * staticRoundedInteger c sample) ≤ (x.den : Int) := by
  have hp := (staticScaled c sample).den_pos
  exact FeedbackOsc.nearest_error _ _ _ (by omega)

/-- CASPER-052 positive contract: floating singleton constants emit `c.format`
(`.single` or `.custom`) with `binaryPoint = 0` and full `c.width`. -/
theorem static_floating_format_contract (c : StaticConfig) (data : ResolvedData)
    (miscWidth : Nat) (input : Nat → Input) (t : Nat) (hfl : c.format ≠ .fixed) :
    ∃ word, (staticOutput c data miscWidth input t).coefficient = some word ∧
      word.format = c.format ∧ word.binaryPoint = 0 ∧ word.componentWidth = c.width := by
  refine ⟨_, rfl, rfl, ?_, rfl⟩
  simp [hfl]

/-- CASPER-007 & CASPER-053 positive contract: 32-bit high/low split used by
`draw_wide_constant`, `packed_rom_init_vector`, and `unsigned_coeff_rom`
roundtrips losslessly for every `word < 2^width` with `32 ≤ width ≤ 64`. -/
theorem splitWord32_roundtrip (width word : Nat) (hlo : 32 ≤ width) (hw : word < modulus width) :
    let parts := splitWord32 word
    joinWord32 parts.1 parts.2 = word ∧
    parts.1 < modulus (width - 32) ∧
    parts.2 < modulus 32 := by
  have hp32 : 0 < modulus 32 := modulus_positive 32
  have hmul : modulus width = modulus (width - 32) * modulus 32 := by
    simp only [modulus, ← Nat.pow_add]
    exact congrArg (2 ^ ·) (by omega)
  refine ⟨?_, ?_, Nat.mod_lt word hp32⟩
  · simp only [splitWord32, joinWord32]
    simpa [Nat.mul_comm] using Nat.div_add_mod word (modulus 32)
  · simp only [splitWord32]
    rw [Nat.div_lt_iff_lt_mul hp32, ← hmul]
    exact hw

theorem packed_bus_format (w : ComplexWord) :
    packedWidth w = 2 * w.componentWidth ∧ packedBinaryPoint w = 0 ∧
      packedSigned w = false := ⟨rfl, rfl, rfl⟩

theorem packed_roundtrip (w : ComplexWord)
    (hi : w.imaginaryBits < modulus w.componentWidth) :
    w.packed / modulus w.componentWidth = w.realBits ∧
    w.packed % modulus w.componentWidth = w.imaginaryBits :=
  ⟨CosinFamily.unpackHigh_packWords _ _ _ hi,
    CosinFamily.unpackLow_packWords _ _ _ hi⟩

theorem packed_bound (w : ComplexWord)
    (hr : w.realBits < modulus w.componentWidth)
    (hi : w.imaginaryBits < modulus w.componentWidth) :
    w.packed < modulus (packedWidth w) := by
  rw [packedWidth, Nat.two_mul, modulus, Nat.pow_add]
  exact CosinFamily.packWords_bound _ _ _ hr hi

/-- The original enable occupies exactly the high bit of the misc carrier. -/
theorem sideband_valid (p : Parameters) (miscWidth : Nat) (u : Input)
    (ha : p.async = true) :
    validBit p miscWidth (sideband p miscWidth u) = u.enable := by
  cases hm : p.misc with
  | false => cases he : u.enable <;> simp [validBit, sideband, ha, hm, bit, he]
  | true =>
    have hq : sideband p miscWidth u / modulus miscWidth = bit u.enable := by
      simpa [sideband, ha, hm, CosinFamily.unpackHigh, CosinFamily.packWords,
        CosinFamily.wordModulus, modulus] using
        CosinFamily.unpackHigh_packWords miscWidth (bit u.enable)
        (u.misc % modulus miscWidth) (Nat.mod_lt _ (modulus_positive _))
    simp only [validBit, hm, ↓reduceIte, hq]
    cases he : u.enable <;> simp [bit]

theorem sideband_misc (p : Parameters) (miscWidth : Nat) (u : Input)
    (hm : p.misc = true) :
    miscBits miscWidth (sideband p miscWidth u) = u.misc % modulus miscWidth := by
  cases ha : p.async with
  | false => simp [miscBits, sideband, ha, hm]
  | true =>
    simp [miscBits, sideband, ha, hm, modulus]

/-- An arbitrary reset/enable history, not just a reset-free trace. -/
theorem counter_event_identity (bits : Nat) (async : Bool) (input : Nat → Input) (t : Nat) :
    counter bits async input t = counterSpec bits async input t := by
  induction t with
  | zero => simp [counter, counterSpec, events]
  | succ t ih =>
    cases hr : (input t).reset <;> cases he : enabled async (input t) <;>
      simp [counter, counterSpec, events, hr, he, ih, counterSpec, Nat.add_mod]

theorem counter_bounded (bits : Nat) (async : Bool) (input : Nat → Input) (t : Nat) :
    counter bits async input t < modulus bits := by
  rw [counter_event_identity]
  exact Nat.mod_lt _ (modulus_positive bits)

theorem events_before (async : Bool) (input : Nat → Input) (t i : Nat)
    (h : i ∈ events async input t) : i < t := by
  induction t with
  | zero => simp [events] at h
  | succ t ih =>
    cases hr : (input t).reset
    · cases he : enabled async (input t)
      · simp [events, hr, he] at h
        exact Nat.lt_succ_of_lt (ih h)
      · simp [events, hr, he] at h
        rcases h with h | rfl
        · exact Nat.lt_succ_of_lt (ih h)
        · omega
    · simp [events, hr] at h

theorem events_nodup (async : Bool) (input : Nat → Input) (t : Nat) :
    (events async input t).Nodup := by
  induction t with
  | zero => simp [events]
  | succ t ih =>
    have hn : t ∉ events async input t := by
      intro h
      have := events_before async input t t h
      omega
    cases hr : (input t).reset <;> cases he : enabled async (input t) <;>
      simp [events, hr, he, ih, List.nodup_append]
    intro a ha heq
    subst a
    exact hn ha

theorem counter_reset_priority (bits : Nat) (async : Bool) (input : Nat → Input)
    (t : Nat) (h : (input t).reset = true) : counter bits async input (t + 1) = 0 := by
  simp [counter, h]

theorem counter_stall (bits : Nat) (input : Nat → Input) (t : Nat)
    (hr : (input t).reset = false) (he : (input t).enable = false) :
    counter bits true input (t + 1) = counter bits true input t := by
  simp [counter, enabled, hr, he]

theorem reverseBits_bound (bits n : Nat) : reverseBits bits n < modulus bits := by
  induction bits generalizing n with
  | zero => simp [reverseBits, modulus]
  | succ bits ih =>
    have h := ih (n / 2)
    have hm : n % 2 < 2 := Nat.mod_lt _ (by decide)
    have hp := modulus_positive bits
    simp only [reverseBits, modulus, Nat.pow_succ] at *
    have hbit : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hbit with hb | hb <;> simp only [hb, Nat.zero_mul, Nat.zero_add, Nat.one_mul] <;> omega

theorem lookupAddress_bounded (c : LookupConfig) (input : Nat → Input) (t : Nat) :
    lookupAddress c input t < 2 ^ c.tableBits := by
  unfold lookupAddress lookupAddressFrom
  split
  · exact reverseBits_bound _ _
  · exact Nat.mod_lt _ (modulus_positive _)

theorem lookupAddress_eq_spec (c : LookupConfig) (input : Nat → Input) (t : Nat) :
    lookupAddress c input t = lookupAddressSpec c input t := by
  simp only [lookupAddress, lookupAddressSpec, counter_event_identity]

theorem lookup_inputs_refine (child : CosinFamily.Config) (c : LookupConfig)
    (miscWidth : Nat) (input : Nat → Input) :
    lookupInputsFor child c miscWidth input = lookupInputsSpecFor child c miscWidth input := by
  funext port t
  simp only [lookupInputsFor, lookupInputsSpecFor, lookupAddress_eq_spec]

theorem lookup_child_inputs_legal (c : LookupConfig) (plan : StoragePlan)
    (raw : CosinFamily.RawConfig) (child : CosinFamily.Config)
    (hr : CosinFamily.resolveRaw raw = .active child) (hm : c.mode = .cosin plan raw child hr)
    (miscWidth : Nat) (input : Nat → Input) :
    CosinFamily.LegalInputs child (lookupInputsFor child c miscWidth input) := by
  have htb : child.tableBits = c.tableBits := (lookup_child_shape c plan raw child hr hm).2.2.1
  constructor
  · intro lane t
    refine ⟨lookupAddress c input t, ?_⟩
    exact CosinFamily.constantInputs_addressAt child _ _
      (htb ▸ lookupAddress_bounded c input t) lane t
  · intro hmisc t
    refine ⟨sideband c.source miscWidth (input t), ?_⟩
    exact CosinFamily.constantInputs_rawMisc child _ _ t hmisc

/-- Restated witness for CASPER-047: exact lookup refinement across both `cosin`
and `explicit` lookup paths, aligned latency, and `%.17g` phase formatting. -/
theorem lookup_contract (c : LookupConfig) (data : ResolvedData) (miscWidth : Nat)
    (input : Nat → Input) (t : Nat) :
    lookupOutput c data miscWidth input t = lookupSpecification c data miscWidth input t ∧
    lookupLatency c = expectedLookupLatency c.source ∧
    phaseFormatSpecifier = "%.17g" := by
  refine ⟨?_, lookup_latency_exact c, rfl⟩
  cases hm : c.mode with
  | cosin plan raw child hr =>
    have hd := CosinFamily.resolveRaw_active_domain raw child hr
    have ht : child.tableBits ≠ 0 := by omega
    simp only [lookupOutput, lookupSpecification, hm,
      CosinFamily.dataOutput_eq_dataSpec _ _ _ _ _ ht,
      CosinFamily.miscOutput_eq_miscSpec, lookup_inputs_refine]
  | explicit plan useBram canPack wideSplit fmt width hw ew fw hfd bramL addrD =>
    simp only [lookupOutput, lookupSpecification, hm, explicitLookupAt]
    split
    · rfl
    · simp only [lookupAddress_eq_spec]

theorem oscillator_inputs_refine (c : OscConfig) (miscWidth : Nat) (input : Nat → Input) :
    oscillatorInputs c miscWidth input = oscillatorInputsSpec c miscWidth input := by
  funext t
  simp only [oscillatorInputs, oscillatorInputsSpec, oscillatorEnable,
    oscillatorEnableSpec, counter_event_identity]

/-- CASPER-047 & CASPER-007 replacement for retired `oscillator_reference_words`:
reference codes fit the oscillator width, `doubles2unsigned` / `unsignedCoeffRom`
roundtrips exact packed words up to 64 bits, and `phase_initial` uses `%.17g`. -/
theorem oscillator_reference_codes_fit (c : OscConfig) (data : ResolvedData) (a : Nat) :
    FeedbackOsc.CodeFits c.child.parameters.nBits.toNat (oscillatorReferences c data a) ∧
    FeedbackOsc.unpack c.child.parameters.nBits.toNat
      (FeedbackOsc.concatenate (FeedbackOsc.unsignedCoeffRom
        (2 * c.child.parameters.nBits.toNat)
        (FeedbackOsc.pack c.child.parameters.nBits.toNat (oscillatorReferences c data a)))) =
      oscillatorReferences c data a ∧
    phaseFormatSpecifier = "%.17g" := by
  have hpos := FeedbackOsc.ready_positive_widths c.childParameters c.child c.childReady
  have hpar := FeedbackOsc.ready_parameters_preserved c.childParameters c.child c.childReady
  have hgt : 0 < c.child.parameters.nBits.toNat := by rw [hpar]; omega
  have hle : c.child.parameters.nBits.toNat ≤ 32 := by rw [hpar]; omega
  have hc := FeedbackOsc.referenceCode_contract c.child.parameters.nBits.toNat
    (data.referenceValues c a).1 hgt hle (data.referenceValues c a).2
  exact ⟨hc.2.2.1, hc.2.2.2, rfl⟩

theorem oscillator_child_contract (c : OscConfig) (data : ResolvedData) (miscWidth : Nat)
    (input : Nat → Input) :
    FeedbackOsc.ClockContract (oscillatorClock c data)
      (oscillatorInputsSpec c miscWidth input) (oscillatorTrace c data miscWidth input) ∧
    FeedbackOsc.CoefficientContract (oscillatorClock c data)
      (oscillatorInputsSpec c miscWidth input) (oscillatorTrace c data miscWidth input) := by
  simp only [oscillatorTrace, oscillator_inputs_refine]
  exact ⟨FeedbackOsc.clock_contract _ _,
    FeedbackOsc.resolved_coefficient_contract c.childParameters c.child c.childReady _ _ _⟩

theorem static_contract (c : StaticConfig) (data : ResolvedData) (miscWidth : Nat)
    (input : Nat → Input) : StaticContract c data miscWidth input
      (staticOutput c data miscWidth input) := by
  intro t
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem static_words_fit (c : StaticConfig) (data : ResolvedData) (miscWidth : Nat)
    (input : Nat → Input) (t : Nat) (word : ComplexWord)
    (h : (staticOutput c data miscWidth input t).coefficient = some word) :
    word.realBits < modulus word.componentWidth ∧
    word.imaginaryBits < modulus word.componentWidth := by
  simp only [staticOutput, Option.some.injEq] at h
  cases h
  exact ⟨(data.staticWords c).1.isLt, (data.staticWords c).2.isLt⟩

/-- Complete executable-family refinement; no child law or desired output is a hypothesis. -/
theorem family_contract (c : Config) (data : ResolvedData) (miscWidth : Nat)
    (input : Nat → Input) : FamilyContract c data miscWidth input
      (execute c data miscWidth input) := by
  cases c with
  | constant c => exact static_contract c data miscWidth input
  | lookup c => intro t; exact (lookup_contract c data miscWidth input t).1
  | oscillator c =>
    exact ⟨oscillatorTrace c data miscWidth input,
      (oscillator_child_contract c data miscWidth input).1,
      (oscillator_child_contract c data miscWidth input).2, fun _ => rfl⟩

theorem run_shape (c : Config) (data : ResolvedData) (miscWidth : Nat)
    (input : Nat → Input) (horizon : Nat) :
    (run c data miscWidth input horizon).length = horizon + 1 := by simp [run]

theorem run_sample (c : Config) (data : ResolvedData) (miscWidth : Nat)
    (input : Nat → Input) (horizon t : Nat) (ht : t ≤ horizon) :
    (run c data miscWidth input horizon)[t]? = some (execute c data miscWidth input t) := by
  simp [run, show t < horizon + 1 by omega]

theorem run_prefix (c : Config) (data : ResolvedData) (miscWidth : Nat)
    (input : Nat → Input) (short long : Nat) (h : short ≤ long) :
    (run c data miscWidth input long).take (short + 1) = run c data miscWidth input short := by
  simp [run, ← List.map_take, List.take_range, Nat.min_eq_left (by omega : short + 1 ≤ long + 1)]

theorem resolved_family_contract (p : Parameters) (c : Config) (data : ResolvedData)
    (miscWidth : Nat) (input : Nat → Input) (horizon : Nat)
    (h : resolve p = .ready c) :
    runResolved p data miscWidth input horizon = run c data miscWidth input horizon ∧
    FamilyContract c data miscWidth input (execute c data miscWidth input) ∧
    (runResolved p data miscWidth input horizon).length = horizon + 1 := by
  constructor
  · simp [runResolved, h]
  · exact ⟨family_contract _ _ _ _, by simpa [runResolved, h] using run_shape c data miscWidth input horizon⟩

theorem empty_execution (p : Parameters) (data : ResolvedData) (miscWidth : Nat)
    (input : Nat → Input) (horizon : Nat) (h : p.fftSize = 0) :
    runResolved p data miscWidth input horizon = [] := by
  simp [runResolved, empty_first p h]

theorem lookup_productive (c : LookupConfig) (data : ResolvedData) (miscWidth : Nat)
    (input : Nat → Input) (t : Nat) :
    ∃ word, (lookupOutput c data miscWidth input (t + lookupLatency c)).coefficient =
      some word ∧ word.realOrigin = some t ∧ word.imaginaryOrigin = some t := by
  cases hm : c.mode with
  | cosin plan raw child hr =>
    have hd := CosinFamily.resolveRaw_active_domain raw child hr
    have ht : child.tableBits ≠ 0 := by omega
    have hh := CosinFamily.legal_histories_productive child
      (CosinFamily.constructedImages child data.tableValues)
      (lookupInputsFor child c miscWidth input) ht
      (lookup_child_inputs_legal c plan raw child hr hm miscWidth input)
    obtain ⟨re, hre, hore, _⟩ := hh false t
    obtain ⟨im, him, hoim, _⟩ := hh true t
    refine ⟨⟨re.bits, im.bits, re.width, re.binaryPoint, re.format, re.dataOrigin, im.dataOrigin⟩,
      ?_, hore, hoim⟩
    simp [lookupOutput, lookupLatency, hm, hre, him, joinLookup]
  | explicit plan useBram canPack wideSplit fmt width hw ew fw hfd bramL addrD =>
    simp only [lookupOutput, lookupLatency, hm, explicitLookupAt]
    have hnot : ¬ t + (addrD + bramL) < addrD + bramL := by omega
    simp only [hnot, ↓reduceIte, Nat.add_sub_cancel]
    exact ⟨_, rfl, rfl, rfl⟩

theorem lookup_words_fit (c : LookupConfig) (data : ResolvedData) (miscWidth : Nat)
    (input : Nat → Input) (t : Nat) (word : ComplexWord)
    (h : (lookupOutput c data miscWidth input t).coefficient = some word) :
    word.realBits < modulus word.componentWidth ∧
    word.imaginaryBits < modulus word.componentWidth := by
  cases hm : c.mode with
  | cosin plan raw child hr =>
    simp only [lookupOutput, hm] at h
    cases hre : CosinFamily.dataOutput
        (CosinFamily.generate child (CosinFamily.constructedImages child data.tableValues))
        (lookupInputsFor child c miscWidth input) false t with
    | none => simp [hre, joinLookup] at h
    | some re =>
      cases him : CosinFamily.dataOutput
          (CosinFamily.generate child (CosinFamily.constructedImages child data.tableValues))
          (lookupInputsFor child c miscWidth input) true t with
      | none => simp [hre, him, joinLookup] at h
      | some im =>
        have hrr := (CosinFamily.resolved_word_contract raw child data.tableValues
          (lookupInputsFor child c miscWidth input) false t re hr hre).1
        have hir := (CosinFamily.resolved_word_contract raw child data.tableValues
          (lookupInputsFor child c miscWidth input) true t im hr him).1
        simp only [hre, him, joinLookup, Option.pure_def] at h
        cases h
        change re.bits < modulus re.width ∧ im.bits < modulus re.width
        rw [hrr.2.1]
        exact ⟨hrr.1, hir.1⟩
  | explicit plan useBram canPack wideSplit fmt width hw ew fw hfd bramL addrD =>
    have hout : c.outputWidth = width := by simp [LookupConfig.outputWidth, hm]
    simp only [lookupOutput, hm, explicitLookupAt] at h
    split at h
    · simp only [Option.some.injEq] at h
      cases h
      exact ⟨modulus_positive _, modulus_positive _⟩
    · simp only [Option.some.injEq] at h
      cases h
      have h1 := (data.explicitWords c (lookupAddress c input (t - (addrD + bramL)))).1.isLt
      have h2 := (data.explicitWords c (lookupAddress c input (t - (addrD + bramL)))).2.isLt
      exact ⟨by simpa only [← hout] using h1, by simpa only [← hout] using h2⟩

theorem lookup_public_sidebands (c : LookupConfig) (data : ResolvedData)
    (miscWidth : Nat) (input : Nat → Input) (t : Nat) :
    let out := lookupOutput c data miscWidth input (t + lookupLatency c)
    out.dvalid = (if c.source.async then some (input t).enable else none) ∧
    out.misc = (if c.source.misc then some ((input t).misc % modulus miscWidth) else none) := by
  cases hm : c.mode with
  | cosin plan raw child hr =>
    have hcm : child.misc = (c.source.misc || c.source.async) :=
      (lookup_child_shape c plan raw child hr hm).2.1
    have hd := CosinFamily.misc_delivery child
      (CosinFamily.constructedImages child data.tableValues)
      (lookupInputsFor child c miscWidth input) 0 t
    have hraw (hchild : child.misc = true) :
        CosinFamily.rawMisc child (lookupInputsFor child c miscWidth input) t =
          some ⟨sideband c.source miscWidth (input t), some t⟩ :=
      CosinFamily.constantInputs_rawMisc child _ _ t hchild
    simp only [lookupOutput, lookupLatency, hm, hd]
    constructor
    · cases ha : c.source.async with
      | false => simp
      | true =>
        have hc : child.misc = true := by simp [hcm, ha]
        simp [hraw hc, sideband_valid _ _ _ ha]
    · cases hmis : c.source.misc with
      | false => simp
      | true =>
        have hc : child.misc = true := by simp [hcm, hmis]
        simp [hraw hc, sideband_misc _ _ _ hmis]
  | explicit plan useBram canPack wideSplit fmt width hw ew fw hfd bramL addrD =>
    simp only [lookupOutput, lookupLatency, hm, explicitLookupAt]
    have hnot : ¬ t + (addrD + bramL) < addrD + bramL := by omega
    simp only [hnot, ↓reduceIte, Nat.add_sub_cancel]
    constructor
    · cases ha : c.source.async with
      | false => simp
      | true => simp [sideband_valid _ _ _ ha]
    · cases hmis : c.source.misc with
      | false => simp
      | true => simp [sideband_misc _ _ _ hmis]

theorem delivery_no_loss_or_reordering (latency a b : Nat) :
    (a + latency = b + latency ↔ a = b) ∧
    (a + latency < b + latency ↔ a < b) := by omega

theorem oscillator_words_fit (c : OscConfig) (data : ResolvedData) (miscWidth : Nat)
    (input : Nat → Input) (t : Nat) :
    FeedbackOsc.FrameFits (oscillatorClock c data).nBits
      (oscillatorTrace c data miscWidth input t) := by
  exact FeedbackOsc.all_words_fit _ _ (fun a => (oscillator_reference_codes_fit c data a).1) t

theorem oscillator_exact_latency (c : OscConfig) (data : ResolvedData) :
    oscillatorTotalLatency c data = c.child.timing.wcl + 1 + c.extraConvertLatency := by
  unfold oscillatorTotalLatency oscillatorClock
  rw [FeedbackOsc.resolved_output_latency c.childParameters c.child c.childReady]

theorem oscillator_public_misc_delivery (c : OscConfig) (data : ResolvedData)
    (miscWidth : Nat) (input : Nat → Input) (t : Nat) :
    (oscillatorTrace c data miscWidth input (t + (oscillatorClock c data).outputLatency)).miscOut =
      (sideband c.source miscWidth (input t) : Int) := by
  exact (FeedbackOsc.public_delivery (oscillatorClock c data)
    (oscillatorInputs c miscWidth input) t).2.2

theorem oscillator_actual_child_enable (c : OscConfig) (data : ResolvedData)
    (miscWidth : Nat) (input : Nat → Input) (t : Nat) :
    (oscillatorTrace c data miscWidth input (t + (oscillatorClock c data).outputLatency)).valid =
      oscillatorEnable c input t := by
  exact (FeedbackOsc.public_delivery (oscillatorClock c data)
    (oscillatorInputs c miscWidth input) t).1

/-- CASPER-050 positive contract: floating oscillator converts fixed `feedback_osc`
components via `CosinFamily.fixedToFloat`, sets `format = c.outputFormat`,
`binaryPoint = 0`, `componentWidth = c.outputWidth`, and delays both data and
sidebands by `c.extraConvertLatency` (`conv_latency`). -/
theorem floating_oscillator_converts_output (c : OscConfig) (data : ResolvedData)
    (miscWidth : Nat) (input : Nat → Input) (t : Nat) (hfl : c.outputFormat ≠ .fixed) :
    let out := oscillatorPublic c data miscWidth (oscillatorTrace c data miscWidth input)
      (t + oscillatorTotalLatency c data)
    ∃ word, out.coefficient = some word ∧
      word.format = c.outputFormat ∧
      word.binaryPoint = 0 ∧
      word.componentWidth = c.outputWidth ∧
      word.realOrigin = some t ∧
      word.imaginaryOrigin = some t ∧
      word.realBits = CosinFamily.fixedToFloat (oscillatorClock c data).nBits
        (((oscillatorClock c data).nBits : Int) - 1) c.outputExpWidth c.outputFracWidth
        (FeedbackOsc.unsigned (oscillatorClock c data).nBits
          (oscillatorTrace c data miscWidth input
            (t + (oscillatorClock c data).outputLatency)).coeff.re).toNat ∧
      word.imaginaryBits = CosinFamily.fixedToFloat (oscillatorClock c data).nBits
        (((oscillatorClock c data).nBits : Int) - 1) c.outputExpWidth c.outputFracWidth
        (FeedbackOsc.unsigned (oscillatorClock c data).nBits
          (oscillatorTrace c data miscWidth input
            (t + (oscillatorClock c data).outputLatency)).coeff.im).toNat := by
  simp only [oscillatorPublic, oscillatorTotalLatency, hfl, ↓reduceIte]
  have h1 : ¬ t + ((oscillatorClock c data).outputLatency + c.extraConvertLatency) <
      c.extraConvertLatency := by omega
  have h2 : ¬ t + ((oscillatorClock c data).outputLatency + c.extraConvertLatency) <
      (oscillatorClock c data).outputLatency + c.extraConvertLatency := by omega
  have hsub1 : t + ((oscillatorClock c data).outputLatency + c.extraConvertLatency) -
      c.extraConvertLatency = t + (oscillatorClock c data).outputLatency := by omega
  have hsub2 : t + ((oscillatorClock c data).outputLatency + c.extraConvertLatency) -
      ((oscillatorClock c data).outputLatency + c.extraConvertLatency) = t := by omega
  simp only [h1, h2, ↓reduceIte, hsub1, hsub2]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem oscillator_public_sidebands (c : OscConfig) (data : ResolvedData)
    (miscWidth : Nat) (input : Nat → Input) (t : Nat) :
    let out := oscillatorPublic c data miscWidth (oscillatorTrace c data miscWidth input)
      (t + oscillatorTotalLatency c data)
    out.dvalid = (if c.source.async then some (input t).enable else none) ∧
    out.misc = (if c.source.misc then some ((input t).misc % modulus miscWidth) else none) := by
  have hd := oscillator_public_misc_delivery c data miscWidth input t
  by_cases hfx : c.outputFormat = .fixed
  · have hzero := c.extraConvertLatencyZero hfx
    simp only [oscillatorPublic, oscillatorTotalLatency, hfx, hzero, Nat.add_zero,
      ↓reduceIte, hd, Int.toNat_natCast]
    constructor
    · cases ha : c.source.async with
      | false => simp
      | true => simp [sideband_valid _ _ _ ha]
    · cases hm : c.source.misc with
      | false => simp
      | true => simp [sideband_misc _ _ _ hm]
  · simp only [oscillatorPublic, oscillatorTotalLatency, hfx, ↓reduceIte]
    have hnot : ¬ t + ((oscillatorClock c data).outputLatency + c.extraConvertLatency) <
        c.extraConvertLatency := by omega
    have hsub : t + ((oscillatorClock c data).outputLatency + c.extraConvertLatency) -
        c.extraConvertLatency = t + (oscillatorClock c data).outputLatency := by omega
    simp only [hnot, ↓reduceIte, hsub, hd, Int.toNat_natCast]
    constructor
    · cases ha : c.source.async with
      | false => simp
      | true => simp [sideband_valid _ _ _ ha]
    · cases hm : c.source.misc with
      | false => simp
      | true => simp [sideband_misc _ _ _ hm]

theorem pow2_as_nat (bits : Nat) : FeedbackOsc.pow2 bits = (modulus bits : Int) := by
  induction bits with
  | zero => rfl
  | succ bits ih => simp [FeedbackOsc.pow2, ih, modulus, Nat.pow_succ, Int.mul_comm]

theorem oscillator_public_words_fit (c : OscConfig) (data : ResolvedData)
    (miscWidth : Nat) (trace : Nat → FeedbackOsc.ClockFrame) (t : Nat)
    (word : ComplexWord)
    (h : (oscillatorPublic c data miscWidth trace t).coefficient = some word) :
    word.realBits < modulus word.componentWidth ∧
    word.imaginaryBits < modulus word.componentWidth := by
  by_cases hfx : c.outputFormat = .fixed
  · simp only [oscillatorPublic, hfx, ↓reduceIte, Option.some.injEq] at h
    cases h
    have hr := FeedbackOsc.unsigned_range (oscillatorClock c data).nBits (trace t).coeff.re
    have hi := FeedbackOsc.unsigned_range (oscillatorClock c data).nBits (trace t).coeff.im
    rw [pow2_as_nat] at hr hi
    change (FeedbackOsc.unsigned (oscillatorClock c data).nBits (trace t).coeff.re).toNat <
      modulus (oscillatorClock c data).nBits ∧
      (FeedbackOsc.unsigned (oscillatorClock c data).nBits (trace t).coeff.im).toNat <
      modulus (oscillatorClock c data).nBits
    constructor <;> omega
  · simp only [oscillatorPublic, hfx, ↓reduceIte, Option.some.injEq] at h
    cases h
    have hdom := c.outputFloatDomain.resolve_left hfx
    have hweq := c.outputWidthEq hfx
    have hfw := CosinFamily.floatWordWidth_eq c.outputExpWidth c.outputFracWidth hdom.2
    have hmod : modulus c.outputWidth =
        CosinFamily.wordModulus (CosinFamily.floatWordWidth c.outputExpWidth c.outputFracWidth) := by
      rw [hweq, hfw]; rfl
    change (if t < c.extraConvertLatency then 0 else _) < modulus c.outputWidth ∧
      (if t < c.extraConvertLatency then 0 else _) < modulus c.outputWidth
    split
    · exact ⟨modulus_positive _, modulus_positive _⟩
    · rw [hmod]
      exact ⟨CosinFamily.fixedToFloat_bound _ _ _ _ _,
        CosinFamily.fixedToFloat_bound _ _ _ _ _⟩

theorem execute_word_bounds (c : Config) (data : ResolvedData) (miscWidth : Nat)
    (input : Nat → Input) (t : Nat) (word : ComplexWord)
    (h : (execute c data miscWidth input t).coefficient = some word) :
    word.realBits < modulus word.componentWidth ∧
    word.imaginaryBits < modulus word.componentWidth := by
  cases c with
  | constant c => exact static_words_fit c data miscWidth input t word h
  | lookup c => exact lookup_words_fit c data miscWidth input t word h
  | oscillator c => exact oscillator_public_words_fit c data miscWidth _ t word h

theorem execute_packed_contract (c : Config) (data : ResolvedData) (miscWidth : Nat)
    (input : Nat → Input) (t : Nat) (word : ComplexWord)
    (h : (execute c data miscWidth input t).coefficient = some word) :
    word.packed < modulus (packedWidth word) ∧
    word.packed / modulus word.componentWidth = word.realBits ∧
    word.packed % modulus word.componentWidth = word.imaginaryBits := by
  have hw := execute_word_bounds c data miscWidth input t word h
  exact ⟨packed_bound word hw.1 hw.2, packed_roundtrip word hw.2⟩

theorem oscillator_productive (c : OscConfig) (data : ResolvedData) (miscWidth : Nat)
    (input : Nat → Input) (t : Nat) :
    ∃ word, (execute (.oscillator c) data miscWidth input
      (t + oscillatorTotalLatency c data)).coefficient = some word ∧
      word.realOrigin = some t ∧ word.imaginaryOrigin = some t := by
  by_cases hfx : c.outputFormat = .fixed
  · have hzero := c.extraConvertLatencyZero hfx
    simp only [execute, oscillatorPublic, oscillatorTotalLatency, hfx, hzero, Nat.add_zero, ↓reduceIte]
    have hnot : ¬ t + (oscillatorClock c data).outputLatency <
        (oscillatorClock c data).outputLatency := by omega
    simp only [hnot, ↓reduceIte, Nat.add_sub_cancel]
    exact ⟨_, rfl, rfl, rfl⟩
  · simp only [execute, oscillatorPublic, oscillatorTotalLatency, hfx, ↓reduceIte]
    have hnot : ¬ t + ((oscillatorClock c data).outputLatency + c.extraConvertLatency) <
        (oscillatorClock c data).outputLatency + c.extraConvertLatency := by omega
    simp only [hnot, ↓reduceIte, Nat.add_sub_cancel]
    exact ⟨_, rfl, rfl, rfl⟩


/-! ### Universal structural netlist connectivity (Gate G1 §9.2) -/

/-- Extract the owning block name from a Simulink `"block/port"` endpoint string. -/
def wireBlock (port : String) : String :=
  String.ofList (port.toList.takeWhile (fun ch => ch != '/'))

/-- Block names declared in the generated node inventory. -/
def generatedNodeNames (c : Config) : List String :=
  (generatedNodes c).map Prod.fst

/-- Predicate identifying the packed fixed-point explicit lookup mode, the sole
branch where `packed_coefficients/1` directly drives public output `w/1`. -/
def isPackedExplicitLookup : Config → Bool
  | .lookup lc =>
    match lc.mode with
    | .explicit _ _ canPack _ fmt _ _ _ _ _ _ _ => fmt == .fixed && canPack
    | .cosin _ _ _ _ => false
  | _ => false

private theorem all_endpoints_of_check {ws : List (String × String)} {ns : List String}
    (h : ws.all (fun w => ns.contains (wireBlock w.1) && ns.contains (wireBlock w.2)) = true) :
    ∀ w ∈ ws, wireBlock w.1 ∈ ns ∧ wireBlock w.2 ∈ ns := by
  intro w hw
  have h1 := List.all_eq_true.mp h w hw
  simp only [Bool.and_eq_true, List.contains_iff_mem] at h1
  exact h1

/-- Every generated wire's source and destination block exists in
`generatedNodes c`, universally across all `c : Config` (all 5 drawing modes
and all `async`/`misc` sideband combinations). -/
theorem generatedWires_endpoints_in_nodes (c : Config) :
    ∀ w ∈ generatedWires c,
      wireBlock w.1 ∈ generatedNodeNames c ∧ wireBlock w.2 ∈ generatedNodeNames c := by
  apply all_endpoints_of_check
  cases c with
  | constant sc =>
    cases hA : sc.source.async <;> cases hM : sc.source.misc <;> cases hW : sc.wideSplit <;>
      (simp only [generatedWires, generatedNodeNames, generatedNodes, Config.source, hA, hM, hW]
       decide)
  | lookup lc =>
    cases hMode : lc.mode with
    | explicit _ _ canPack wideSplit fmt _ _ _ _ _ _ _ =>
      cases hA : lc.source.async <;> cases hM : lc.source.misc <;>
        cases fmt <;> cases canPack <;> cases wideSplit <;>
        (simp only [generatedWires, generatedNodeNames, generatedNodes, Config.source, hMode, hA, hM]
         decide)
    | cosin _ _ _ _ =>
      cases hA : lc.source.async <;> cases hM : lc.source.misc <;> cases hR : lc.reverseAddress <;>
        (simp only [generatedWires, generatedNodeNames, generatedNodes, Config.source, hMode, hA, hM, hR]
         decide)
  | oscillator oc =>
    by_cases hStep : oc.stepPeriod = 0 <;> by_cases hExtra : 0 < oc.extraConvertLatency <;>
      cases hA : oc.source.async <;> cases hM : oc.source.misc <;> cases hFl : oc.source.floating <;>
      (dsimp only [generatedWires, generatedNodeNames, generatedNodes, Config.source]
       simp only [hA, hM, hFl, hStep, hExtra, ne_eq, not_true_eq_false, not_false_eq_true,
         decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.true_or, Bool.false_or,
         Bool.not_true, Bool.not_false, ↓reduceIte]
       decide)

/-- Public output `w/1` is always declared and wired for every `c : Config`:
from `packed_coefficients/1` in packed fixed-point explicit lookup and from
`ri_to_c/1` in every other mode (non-wide/wide constant, fixed/wide/floating
explicit lookup, cosin lookup, and fixed/floating oscillator). -/
theorem generatedWires_public_output_w (c : Config) :
    ("w", "built-in/outport") ∈ generatedNodes c ∧
    (if isPackedExplicitLookup c then
      ("packed_coefficients/1", "w/1") ∈ generatedWires c
    else
      ("ri_to_c/1", "w/1") ∈ generatedWires c) := by
  cases c with
  | constant sc =>
    cases hA : sc.source.async <;> cases hM : sc.source.misc <;> cases hW : sc.wideSplit <;>
      simp [isPackedExplicitLookup, generatedNodes, generatedWires, Config.source, hA, hM, hW]
  | lookup lc =>
    cases hMode : lc.mode with
    | explicit _ _ canPack wideSplit fmt _ _ _ _ _ _ _ =>
      cases hA : lc.source.async <;> cases hM : lc.source.misc <;>
        cases fmt <;> cases canPack <;> cases wideSplit <;>
        simp [isPackedExplicitLookup, generatedNodes, generatedWires, Config.source, hMode, hA, hM]
    | cosin _ _ _ _ =>
      cases hA : lc.source.async <;> cases hM : lc.source.misc <;> cases hR : lc.reverseAddress <;>
        simp [isPackedExplicitLookup, generatedNodes, generatedWires, Config.source, hMode, hA, hM, hR]
  | oscillator oc =>
    by_cases hStep : oc.stepPeriod = 0 <;> by_cases hExtra : 0 < oc.extraConvertLatency <;>
      cases hA : oc.source.async <;> cases hM : oc.source.misc <;> cases hFl : oc.source.floating <;>
      simp [isPackedExplicitLookup, generatedNodes, generatedWires, Config.source,
        hA, hM, hFl, hStep, hExtra]

/-- Nonemptiness of both `generatedNodes c` and `generatedWires c`, plus
universal public sideband port declaration and output wiring (`dvalid/1` when
`async`, `misco/1` when `misc`) across all `c : Config`. -/
theorem generatedWires_sideband_outputs (c : Config) :
    generatedNodes c ≠ [] ∧
    generatedWires c ≠ [] ∧
    (c.source.async = true →
      ("en", "built-in/inport") ∈ generatedNodes c ∧
      ("dvalid", "built-in/outport") ∈ generatedNodes c ∧
      ∃ src, (src, "dvalid/1") ∈ generatedWires c) ∧
    (c.source.misc = true →
      ("misci", "built-in/inport") ∈ generatedNodes c ∧
      ("misco", "built-in/outport") ∈ generatedNodes c ∧
      ∃ src, (src, "misco/1") ∈ generatedWires c) := by
  cases c with
  | constant sc =>
    cases hA : sc.source.async <;> cases hM : sc.source.misc <;> cases hW : sc.wideSplit <;>
      simp [generatedNodes, generatedWires, Config.source, hA, hM, hW]
  | lookup lc =>
    cases hMode : lc.mode with
    | explicit _ _ canPack wideSplit fmt _ _ _ _ _ _ _ =>
      cases hA : lc.source.async <;> cases hM : lc.source.misc <;>
        cases fmt <;> cases canPack <;> cases wideSplit <;>
        simp [generatedNodes, generatedWires, Config.source, hMode, hA, hM]
    | cosin _ _ _ _ =>
      cases hA : lc.source.async <;> cases hM : lc.source.misc <;> cases hR : lc.reverseAddress <;>
        simp [generatedNodes, generatedWires, Config.source, hMode, hA, hM, hR]
  | oscillator oc =>
    by_cases hStep : oc.stepPeriod = 0 <;> by_cases hExtra : 0 < oc.extraConvertLatency <;>
      cases hA : oc.source.async <;> cases hM : oc.source.misc <;> cases hFl : oc.source.floating <;>
      simp [generatedNodes, generatedWires, Config.source, hA, hM, hFl, hStep, hExtra]

/-- Universal structural connectivity for constant (singleton) mode, covering
both non-wide (`Constant` -> `ri_to_c` -> `w`) and wide-split (`Constant` pair
-> `Concat` -> `ri_to_c` -> `w`), plus reset termination and sideband pass-through. -/
theorem generatedGraph_constant_complete (sc : StaticConfig) :
    let nodes := generatedNodes (.constant sc)
    let wires := generatedWires (.constant sc)
    ("Terminator", "built-in/Terminator") ∈ nodes ∧
    ("rst/1", "Terminator/1") ∈ wires ∧
    ("ri_to_c/1", "w/1") ∈ wires ∧
    (sc.wideSplit = true →
      ("real_part1", "xbsIndex_r4/Constant") ∈ nodes ∧
      ("real_part2", "xbsIndex_r4/Constant") ∈ nodes ∧
      ("real", "xbsIndex_r4/Concat") ∈ nodes ∧
      ("imaginary_part1", "xbsIndex_r4/Constant") ∈ nodes ∧
      ("imaginary_part2", "xbsIndex_r4/Constant") ∈ nodes ∧
      ("imaginary", "xbsIndex_r4/Concat") ∈ nodes ∧
      ("real_part1/1", "real/1") ∈ wires ∧
      ("real_part2/1", "real/2") ∈ wires ∧
      ("real/1", "ri_to_c/1") ∈ wires ∧
      ("imaginary_part1/1", "imaginary/1") ∈ wires ∧
      ("imaginary_part2/1", "imaginary/2") ∈ wires ∧
      ("imaginary/1", "ri_to_c/2") ∈ wires) ∧
    (sc.wideSplit = false →
      ("real", "xbsIndex_r4/Constant") ∈ nodes ∧
      ("imaginary", "xbsIndex_r4/Constant") ∈ nodes ∧
      ("real/1", "ri_to_c/1") ∈ wires ∧
      ("imaginary/1", "ri_to_c/2") ∈ wires) ∧
    (sc.source.async = true → ("en/1", "dvalid/1") ∈ wires) ∧
    (sc.source.misc = true → ("misci/1", "misco/1") ∈ wires) := by
  cases hA : sc.source.async <;> cases hM : sc.source.misc <;> cases hW : sc.wideSplit <;>
    simp [generatedNodes, generatedWires, Config.source, hA, hM, hW]

/-- Universal structural connectivity for explicit lookup mode, covering all 4
sub-branches: packed fixed ROM (`packed_coefficients -> w/1`), wide-split fixed
ROMs (`coefficient_rom{1,2}_{low,high} -> Concat -> ri_to_c -> w/1`), floating
`Single Port RAM` (`lookup_address`/`lookup_din`/`lookup_we` -> `coefficient_rom{1,2}`
-> `ri_to_c -> w/1`), and standard fixed explicit ROM (`<= 53` bits,
`lookup_address -> coefficient_rom{1,2} -> ri_to_c -> w/1`), plus counter/slice
addressing and `lookup_misc_delay` sideband routing. -/
theorem generatedGraph_lookup_explicit_complete (lc : LookupConfig)
    {plan useBram canPack wideSplit fmt w hw ew fw hfd bl ad}
    (hmode : lc.mode = .explicit plan useBram canPack wideSplit fmt w hw ew fw hfd bl ad) :
    let nodes := generatedNodes (.lookup lc)
    let wires := generatedWires (.lookup lc)
    ("Counter", "xbsIndex_r4/Counter") ∈ nodes ∧
    ("Slice", "xbsIndex_r4/Slice") ∈ nodes ∧
    ("lookup_address", "xbsIndex_r4/Delay") ∈ nodes ∧
    ("rst/1", "Counter/1") ∈ wires ∧
    ("Counter/1", "Slice/1") ∈ wires ∧
    ("Slice/1", "lookup_address/1") ∈ wires ∧
    (lc.source.async = true → ("en/1", "Counter/2") ∈ wires) ∧
    (fmt = .fixed ∧ canPack = true →
      ("packed_coefficients", "xbsIndex_r4/ROM") ∈ nodes ∧
      ("lookup_address/1", "packed_coefficients/1") ∈ wires ∧
      ("packed_coefficients/1", "w/1") ∈ wires) ∧
    (fmt = .fixed ∧ canPack = false ∧ wideSplit = true →
      ("coefficient_rom1_low", "xbsIndex_r4/ROM") ∈ nodes ∧
      ("coefficient_rom1_high", "xbsIndex_r4/ROM") ∈ nodes ∧
      ("coefficient_rom1", "xbsIndex_r4/Concat") ∈ nodes ∧
      ("coefficient_rom2_low", "xbsIndex_r4/ROM") ∈ nodes ∧
      ("coefficient_rom2_high", "xbsIndex_r4/ROM") ∈ nodes ∧
      ("coefficient_rom2", "xbsIndex_r4/Concat") ∈ nodes ∧
      ("lookup_address/1", "coefficient_rom1_low/1") ∈ wires ∧
      ("lookup_address/1", "coefficient_rom1_high/1") ∈ wires ∧
      ("coefficient_rom1_high/1", "coefficient_rom1/1") ∈ wires ∧
      ("coefficient_rom1_low/1", "coefficient_rom1/2") ∈ wires ∧
      ("coefficient_rom1/1", "ri_to_c/1") ∈ wires ∧
      ("lookup_address/1", "coefficient_rom2_low/1") ∈ wires ∧
      ("lookup_address/1", "coefficient_rom2_high/1") ∈ wires ∧
      ("coefficient_rom2_high/1", "coefficient_rom2/1") ∈ wires ∧
      ("coefficient_rom2_low/1", "coefficient_rom2/2") ∈ wires ∧
      ("coefficient_rom2/1", "ri_to_c/2") ∈ wires ∧
      ("ri_to_c/1", "w/1") ∈ wires) ∧
    (fmt ≠ .fixed →
      ("lookup_din", "xbsIndex_r4/Constant") ∈ nodes ∧
      ("lookup_we", "xbsIndex_r4/Constant") ∈ nodes ∧
      ("coefficient_rom1", "xbsIndex_r4/Single Port RAM") ∈ nodes ∧
      ("coefficient_rom2", "xbsIndex_r4/Single Port RAM") ∈ nodes ∧
      ("lookup_address/1", "coefficient_rom1/1") ∈ wires ∧
      ("lookup_din/1", "coefficient_rom1/2") ∈ wires ∧
      ("lookup_we/1", "coefficient_rom1/3") ∈ wires ∧
      ("coefficient_rom1/1", "ri_to_c/1") ∈ wires ∧
      ("lookup_address/1", "coefficient_rom2/1") ∈ wires ∧
      ("lookup_din/1", "coefficient_rom2/2") ∈ wires ∧
      ("lookup_we/1", "coefficient_rom2/3") ∈ wires ∧
      ("coefficient_rom2/1", "ri_to_c/2") ∈ wires ∧
      ("ri_to_c/1", "w/1") ∈ wires) ∧
    (fmt = .fixed ∧ canPack = false ∧ wideSplit = false →
      ("coefficient_rom1", "xbsIndex_r4/ROM") ∈ nodes ∧
      ("coefficient_rom2", "xbsIndex_r4/ROM") ∈ nodes ∧
      ("lookup_address/1", "coefficient_rom1/1") ∈ wires ∧
      ("coefficient_rom1/1", "ri_to_c/1") ∈ wires ∧
      ("lookup_address/1", "coefficient_rom2/1") ∈ wires ∧
      ("coefficient_rom2/1", "ri_to_c/2") ∈ wires ∧
      ("ri_to_c/1", "w/1") ∈ wires) ∧
    (lc.source.async = true ∧ lc.source.misc = true →
      ("Concat", "xbsIndex_r4/Concat") ∈ nodes ∧
      ("lookup_misc_delay", "xbsIndex_r4/Delay") ∈ nodes ∧
      ("Slice1", "xbsIndex_r4/Slice") ∈ nodes ∧
      ("Slice2", "xbsIndex_r4/Slice") ∈ nodes ∧
      ("en/1", "Concat/1") ∈ wires ∧
      ("misci/1", "Concat/2") ∈ wires ∧
      ("Concat/1", "lookup_misc_delay/1") ∈ wires ∧
      ("lookup_misc_delay/1", "Slice1/1") ∈ wires ∧
      ("Slice1/1", "dvalid/1") ∈ wires ∧
      ("lookup_misc_delay/1", "Slice2/1") ∈ wires ∧
      ("Slice2/1", "misco/1") ∈ wires) ∧
    (lc.source.async = true ∧ lc.source.misc = false →
      ("lookup_misc_delay", "xbsIndex_r4/Delay") ∈ nodes ∧
      ("en/1", "lookup_misc_delay/1") ∈ wires ∧
      ("lookup_misc_delay/1", "dvalid/1") ∈ wires) ∧
    (lc.source.async = false ∧ lc.source.misc = true →
      ("lookup_misc_delay", "xbsIndex_r4/Delay") ∈ nodes ∧
      ("misci/1", "lookup_misc_delay/1") ∈ wires ∧
      ("lookup_misc_delay/1", "misco/1") ∈ wires) := by
  intro nodes wires
  have hN : nodes = generatedNodes (.lookup lc) := rfl
  have hW : wires = generatedWires (.lookup lc) := rfl
  cases hA : lc.source.async <;> cases hM : lc.source.misc <;>
    cases fmt <;> cases canPack <;> cases wideSplit <;>
    (simp only [generatedNodes, generatedWires, Config.source, hmode, hA, hM,
       BEq.beq, bne, decide_true, decide_false, Bool.false_eq_true,
       Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false,
       Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
       Bool.not_true, Bool.not_false, ↓reduceIte, beq_self_eq_true,
       bne_self_eq_false, List.cons_append, List.nil_append, List.append_assoc] at hN hW
     simp only [hN, hW, hA, hM, Bool.false_eq_true, ne_eq, reduceCtorEq,
       not_true_eq_false, not_false_eq_true, true_and, false_and, and_true, and_false,
       true_implies, false_implies, ← List.contains_iff_mem]
     decide)

/-- Universal structural connectivity for `cosin` lookup mode, covering counter/slice
addressing, optional `bit_reverse`, `cosin` -> `ri_to_c` -> `w/1`, and sideband
routing through `cosin/2` and `cosin/3`. -/
theorem generatedGraph_lookup_cosin_complete (lc : LookupConfig)
    {plan childRaw child childReady}
    (hmode : lc.mode = .cosin plan childRaw child childReady) :
    let nodes := generatedNodes (.lookup lc)
    let wires := generatedWires (.lookup lc)
    ("Counter", "xbsIndex_r4/Counter") ∈ nodes ∧
    ("Slice", "xbsIndex_r4/Slice") ∈ nodes ∧
    ("cosin", "casper_library_downconverter/cosin") ∈ nodes ∧
    ("rst/1", "Counter/1") ∈ wires ∧
    ("Counter/1", "Slice/1") ∈ wires ∧
    ("cosin/1", "ri_to_c/1") ∈ wires ∧
    ("cosin/2", "ri_to_c/2") ∈ wires ∧
    ("ri_to_c/1", "w/1") ∈ wires ∧
    (lc.source.async = true → ("en/1", "Counter/2") ∈ wires) ∧
    (lc.reverseAddress = true →
      ("bit_reverse", "casper_library_misc/bit_reverse") ∈ nodes ∧
      ("Slice/1", "bit_reverse/1") ∈ wires ∧
      ("bit_reverse/1", "cosin/1") ∈ wires) ∧
    (lc.reverseAddress = false → ("Slice/1", "cosin/1") ∈ wires) ∧
    (lc.source.async = true ∧ lc.source.misc = true →
      ("Concat", "xbsIndex_r4/Concat") ∈ nodes ∧
      ("Slice1", "xbsIndex_r4/Slice") ∈ nodes ∧
      ("Slice2", "xbsIndex_r4/Slice") ∈ nodes ∧
      ("en/1", "Concat/1") ∈ wires ∧
      ("misci/1", "Concat/2") ∈ wires ∧
      ("Concat/1", "cosin/2") ∈ wires ∧
      ("cosin/3", "Slice1/1") ∈ wires ∧
      ("Slice1/1", "dvalid/1") ∈ wires ∧
      ("cosin/3", "Slice2/1") ∈ wires ∧
      ("Slice2/1", "misco/1") ∈ wires) ∧
    (lc.source.async = true ∧ lc.source.misc = false →
      ("en/1", "cosin/2") ∈ wires ∧ ("cosin/3", "dvalid/1") ∈ wires) ∧
    (lc.source.async = false ∧ lc.source.misc = true →
      ("misci/1", "cosin/2") ∈ wires ∧ ("cosin/3", "misco/1") ∈ wires) := by
  intro nodes wires
  have hN : nodes = generatedNodes (.lookup lc) := rfl
  have hW : wires = generatedWires (.lookup lc) := rfl
  cases hA : lc.source.async <;> cases hM : lc.source.misc <;> cases hR : lc.reverseAddress <;>
    (simp only [generatedNodes, generatedWires, Config.source, hmode, hA, hM, hR,
       Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false,
       Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
       Bool.not_true, Bool.not_false, ↓reduceIte,
       List.cons_append, List.nil_append] at hN hW
     simp only [hN, hW, hA, hM, hR, Bool.false_eq_true, true_and, false_and, and_true, and_false,
       true_implies, false_implies, ← List.contains_iff_mem]
     decide)

/-- Universal structural connectivity for oscillator mode, covering both fixed-point
(`feedback_osc/{2,3} -> ri_to_c/{1,2} -> w/1`) and floating-point (`osc_float1/2`
+ optional `osc_misc_delay`), both `stepPeriod ≠ 0` (period counter/relational gate)
and `stepPeriod = 0` (`en` gate), terminators `t0`/`t1`/`t2`, and sideband routing. -/
theorem generatedGraph_oscillator_complete (oc : OscConfig) :
    let p := oc.source
    let nodes := generatedNodes (.oscillator oc)
    let wires := generatedWires (.oscillator oc)
    let hasDelay := p.floating && decide (0 < oc.extraConvertLatency) && (p.async || p.misc)
    let oscMiscSrc := if hasDelay then "osc_misc_delay/1" else "feedback_osc/5"
    ("feedback_osc", "casper_library_downconverter/feedback_osc") ∈ nodes ∧
    ("t0", "built-in/Terminator") ∈ nodes ∧
    ("t1", "built-in/Terminator") ∈ nodes ∧
    ("rst/1", "feedback_osc/1") ∈ wires ∧
    ("feedback_osc/1", "t0/1") ∈ wires ∧
    ("feedback_osc/4", "t1/1") ∈ wires ∧
    ("ri_to_c/1", "w/1") ∈ wires ∧
    (oc.stepPeriod ≠ 0 →
      ("counter", "xbsIndex_r4/Counter") ∈ nodes ∧
      ("relational", "xbsIndex_r4/Relational") ∈ nodes ∧
      ("constant", "xbsIndex_r4/Constant") ∈ nodes ∧
      ("rst/1", "counter/1") ∈ wires ∧
      ("constant/1", "relational/2") ∈ wires ∧
      ("relational/1", "feedback_osc/2") ∈ wires ∧
      (p.async = true →
        ("concat1", "xbsIndex_r4/Concat") ∈ nodes ∧
        ("en/1", "counter/2") ∈ wires ∧
        ("counter/1", "concat1/1") ∈ wires ∧
        ("en/1", "concat1/2") ∈ wires ∧
        ("concat1/1", "relational/1") ∈ wires) ∧
      (p.async = false → ("counter/1", "relational/1") ∈ wires)) ∧
    (oc.stepPeriod = 0 →
      ("en/1", "feedback_osc/2") ∈ wires ∧
      (p.async = false → ("en", "xbsIndex_r4/Constant") ∈ nodes)) ∧
    (p.floating = true →
      ("osc_float1", "xbsIndex_r4/Convert") ∈ nodes ∧
      ("osc_float2", "xbsIndex_r4/Convert") ∈ nodes ∧
      ("feedback_osc/2", "osc_float1/1") ∈ wires ∧
      ("osc_float1/1", "ri_to_c/1") ∈ wires ∧
      ("feedback_osc/3", "osc_float2/1") ∈ wires ∧
      ("osc_float2/1", "ri_to_c/2") ∈ wires) ∧
    (p.floating = false →
      ("feedback_osc/2", "ri_to_c/1") ∈ wires ∧
      ("feedback_osc/3", "ri_to_c/2") ∈ wires) ∧
    (hasDelay = true →
      ("osc_misc_delay", "xbsIndex_r4/Delay") ∈ nodes ∧
      ("feedback_osc/5", "osc_misc_delay/1") ∈ wires) ∧
    (p.async = true ∧ p.misc = true →
      ("Concat", "xbsIndex_r4/Concat") ∈ nodes ∧
      ("Slice1", "xbsIndex_r4/Slice") ∈ nodes ∧
      ("Slice2", "xbsIndex_r4/Slice") ∈ nodes ∧
      ("en/1", "Concat/1") ∈ wires ∧
      ("misci/1", "Concat/2") ∈ wires ∧
      ("Concat/1", "feedback_osc/3") ∈ wires ∧
      (oscMiscSrc, "Slice1/1") ∈ wires ∧
      ("Slice1/1", "dvalid/1") ∈ wires ∧
      (oscMiscSrc, "Slice2/1") ∈ wires ∧
      ("Slice2/1", "misco/1") ∈ wires) ∧
    (p.async = true ∧ p.misc = false →
      ("en/1", "feedback_osc/3") ∈ wires ∧ (oscMiscSrc, "dvalid/1") ∈ wires) ∧
    (p.async = false ∧ p.misc = true →
      ("misci/1", "feedback_osc/3") ∈ wires ∧ (oscMiscSrc, "misco/1") ∈ wires) ∧
    (p.async = false ∧ p.misc = false →
      ("t2", "built-in/Terminator") ∈ nodes ∧
      ("rst/1", "feedback_osc/3") ∈ wires ∧
      (oscMiscSrc, "t2/1") ∈ wires) := by
  intro p nodes wires hasDelay oscMiscSrc
  have hN : nodes = generatedNodes (.oscillator oc) := rfl
  have hW : wires = generatedWires (.oscillator oc) := rfl
  have hD : hasDelay = (oc.source.floating && decide (0 < oc.extraConvertLatency) && (oc.source.async || oc.source.misc)) := rfl
  have hS : oscMiscSrc = (if hasDelay then "osc_misc_delay/1" else "feedback_osc/5") := rfl
  by_cases hStep : oc.stepPeriod = 0 <;> by_cases hExtra : 0 < oc.extraConvertLatency <;>
    cases hA : oc.source.async <;> cases hM : oc.source.misc <;> cases hFl : oc.source.floating <;>
    (simp only [generatedNodes, generatedWires, Config.source, hA, hM, hFl, hStep, hExtra,
       ne_eq, not_true_eq_false, not_false_eq_true, decide_true, decide_false,
       Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false,
       Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
       Bool.not_true, Bool.not_false, ↓reduceIte,
       List.cons_append, List.nil_append] at hN hW hD
     rw [hD] at hS
     simp only [↓reduceIte, Bool.false_eq_true] at hS
     simp only [p, hN, hW, hD, hS, hA, hM, hStep, ne_eq, Bool.false_eq_true,
       not_true_eq_false, not_false_eq_true, true_and, false_and, and_true, and_false,
       true_implies, false_implies, ← List.contains_iff_mem]
     decide)

/-- Master universal structural netlist contract across every ready `Config`:
every wire endpoint resolves to a declared node, public output `w/1` and
enabled sidebands (`dvalid/1`, `misco/1`) are wired, and every drawing mode
satisfies its complete node and wire specification. -/
theorem generated_graph_complete (c : Config) :
    (∀ w ∈ generatedWires c,
      wireBlock w.1 ∈ generatedNodeNames c ∧ wireBlock w.2 ∈ generatedNodeNames c) ∧
    ("w", "built-in/outport") ∈ generatedNodes c ∧
    (if isPackedExplicitLookup c then
      ("packed_coefficients/1", "w/1") ∈ generatedWires c
    else
      ("ri_to_c/1", "w/1") ∈ generatedWires c) ∧
    generatedNodes c ≠ [] ∧
    generatedWires c ≠ [] ∧
    (c.source.async = true →
      ("en", "built-in/inport") ∈ generatedNodes c ∧
      ("dvalid", "built-in/outport") ∈ generatedNodes c ∧
      ∃ src, (src, "dvalid/1") ∈ generatedWires c) ∧
    (c.source.misc = true →
      ("misci", "built-in/inport") ∈ generatedNodes c ∧
      ("misco", "built-in/outport") ∈ generatedNodes c ∧
      ∃ src, (src, "misco/1") ∈ generatedWires c) := by
  have h1 := generatedWires_endpoints_in_nodes c
  have h2 := generatedWires_public_output_w c
  have h3 := generatedWires_sideband_outputs c
  exact ⟨h1, h2.1, h2.2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩

end Casper.CoeffGenFamily

namespace Casper.CoeffGenFamily
namespace Simulink
open Casper.Simulink

/-- Reset is an input pin. The generator has no output sync pin. -/
def inputs (c : Config) (w : Nat) : Ports :=
  noSync (join (single flagTy) (join (bus (PLift (c.source.async = true)) flagTy)
    (bus (PLift (c.source.misc = true)) (packed w))))

def width (c : Config) (data : ResolvedData) : Nat :=
  match c with
  | .constant s => s.width
  | .lookup l => l.outputWidth
  | .oscillator o => if o.outputFormat = .fixed then (oscillatorClock o data).nBits
                      else o.outputWidth

def outputs (c : Config) (data : ResolvedData) (w : Nat) : Ports :=
  noSync (join (single (packed (2 * width c data)))
    (join (bus (PLift (c.source.async = true)) flagTy)
      (bus (PLift (c.source.misc = true)) (packed w))))

variable (c : Config) (data : ResolvedData) (w : Nat)

def encode (x : Casper.Simulink.Stream (inputs c w)) (t : Nat) : Input :=
  { reset := (x t).data (.inl ()) != 0
    enable := if h : c.source.async then (x t).data (.inr (.inl ⟨h⟩)) != 0 else true
    misc := if h : c.source.misc then ((x t).data (.inr (.inr ⟨h⟩))).toNat else 0 }

def decode (y : Output) : PortFrame (outputs c data w) :=
  ⟨fun i => BitVec.ofNat _ (Sum.elim (fun _ => (y.coefficient.map ComplexWord.packed).getD 0)
    (Sum.elim (fun _ => bit (y.dvalid.getD false)) (fun _ => y.misc.getD 0)) i), false⟩

def block : SimulinkBlock (inputs c w) (outputs c data w) :=
  ⟨fun x => decode c data w ∘ execute c data w (encode c w x)⟩

theorem spec (x : Casper.Simulink.Stream (inputs c w)) :
    ∃ y, FamilyContract c data w (encode c w x) y ∧
      (block c data w).run x = decode c data w ∘ y :=
  ⟨_, family_contract c data w (encode c w x), rfl⟩

end Simulink
end Casper.CoeffGenFamily
