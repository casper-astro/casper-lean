import CasperLean.Blocks.BusConvertContract

/-!
# Packed public interface of `bus_convert` (`6989d899`)

Connects the per-lane interpreter output (honoring both signed `type_out = 1` and unsigned
`type_out = 0`, plus post-rounding `convert_of` and `unsigned_overflow` detectors) to the
packed public data word, per-lane overflow bitmap, and miscellaneous word.
-/

namespace Casper.BusConvertFamily

theorem lane_ofFn (c : Configuration) : List.ofFn (laneAt c) = c.lanes := by
  change List.ofFn (fun i : Fin c.lanes.length => c.lanes[i.val]) = c.lanes
  exact List.ofFn_getElem

theorem lane_ofFn_map {α : Type} (c : Configuration) (f : LaneConfig → α) :
    List.ofFn (fun i : LaneIndex c => f (laneAt c i)) = c.lanes.map f := by
  simpa only [List.map_ofFn, Function.comp_def] using
    congrArg (List.map f) (lane_ofFn c)

theorem packWords_zero_map {α : Type} (items : List α) (width : α → Nat) :
    packWords (items.map (fun a => (width a, 0))) = 0 := by
  induction items with
  | nil => rfl
  | cons a rest ih => simp [packWords, ih]

theorem gatherData_widths (c : Configuration) (out : Output c)
    (words : List (Nat × Nat)) (hg : gatherData c out = some words) :
    words.map Prod.fst = c.lanes.map (·.nOut) := by
  have hw := gatherFields_widths _ words hg
  calc
    words.map Prod.fst =
        (List.ofFn (fun i : LaneIndex c => ((laneAt c i).nOut, (out.data i).value))).map Prod.fst := hw
    _ = List.ofFn (fun i : LaneIndex c => (laneAt c i).nOut) := by simp [Function.comp_def]
    _ = c.lanes.map (·.nOut) := lane_ofFn_map c (·.nOut)

theorem gatherData_packedWidth (c : Configuration) (out : Output c)
    (words : List (Nat × Nat)) (hg : gatherData c out = some words) :
    packedWidth words = outputWidth c := by
  rw [packedWidth_eq_sum, gatherData_widths c out words hg]
  rfl

theorem gatherData_lane_values (c : Configuration) (out : Output c)
    (words : List (Nat × Nat)) (hg : gatherData c out = some words) :
    List.ofFn (fun i : LaneIndex c => (out.data i).value) =
      words.map (fun field => some field.2) := by
  have he := gatherFields_some _ words hg
  have hv := congrArg (List.map Prod.snd) he
  simpa [List.map_map, Function.comp_def] using hv

theorem data_value_bound (c : Configuration) (ty : BusType)
    (input : Nat → Input ty) (time : Nat) (i : LaneIndex c) (value : Nat)
    (hv : ((outputAt (sourceCircuit c ty) input time).data i).value = some value) :
    value < 2 ^ (laneAt c i).nOut := by
  rw [data_output_exact] at hv
  split at hv
  next ht => exact laneConversion_some_bound _ _ _ _ _ _ _ value hv
  next ht =>
    have hz : 0 = value := Option.some.inj hv
    subst value
    exact Nat.two_pow_pos _

theorem executed_fields_valid (c : Configuration) (ty : BusType)
    (input : Nat → Input ty) (time : Nat) :
    PresentFieldsValid (List.ofFn (fun i : LaneIndex c =>
      ((laneAt c i).nOut, ((outputAt (sourceCircuit c ty) input time).data i).value))) := by
  intro width value hm
  rcases List.mem_ofFn.mp hm with ⟨i, he⟩
  have hw := congrArg Prod.fst he
  have hv := congrArg Prod.snd he
  dsimp at hw hv
  rw [← hw]
  exact data_value_bound c ty input time i value hv

theorem public_data_none_iff (c : Configuration) (ty : BusType) (out : Output c) :
    (publicOutput c ty out).data = none ↔ ∃ i : LaneIndex c, (out.data i).value = none := by
  constructor
  · intro hd
    have hg : gatherData c out = none := by
      cases he : gatherData c out with
      | none => rfl
      | some words => simp [publicOutput, he] at hd
    rcases (gatherFields_none_iff _).mp hg with ⟨width, hm⟩
    rcases List.mem_ofFn.mp hm with ⟨i, he⟩
    exact ⟨i, congrArg Prod.snd he⟩
  · rintro ⟨i, hi⟩
    have hg : gatherData c out = none := by
      apply (gatherFields_none_iff _).mpr
      refine ⟨(laneAt c i).nOut, List.mem_ofFn.mpr ⟨i, ?_⟩⟩
      simp [hi]
    simp [publicOutput, hg]

theorem public_data_error_iff (c : Configuration) (ty : BusType)
    (input : Nat → Input ty) (time : Nat) :
    (publicOutput c ty (outputAt (sourceCircuit c ty) input time)).data = none ↔
      c.latency ≤ time ∧ ∃ i : LaneIndex c,
        laneConversion (laneAt c i).requestedTypeOut (laneAt c i).quantization
          (laneAt c i).overflow (laneAt c i).nOut (laneAt c i).bpIn (laneAt c i).bpOut
          (sourceInteger c ty i (input (time - c.latency))) = none := by
  rw [public_data_none_iff]
  constructor
  · rintro ⟨i, hi⟩
    rw [data_output_exact] at hi
    split at hi
    next ht => exact ⟨ht, i, hi⟩
    next ht => simp [initialData] at hi
  · rintro ⟨ht, i, hi⟩
    refine ⟨i, ?_⟩
    rw [data_output_exact, ite_eq_left ht]
    exact hi

theorem public_data_bound (c : Configuration) (ty : BusType)
    (input : Nat → Input ty) (time bits : Nat)
    (hd : (publicOutput c ty (outputAt (sourceCircuit c ty) input time)).data = some bits) :
    bits < 2 ^ outputWidth c := by
  cases hg : gatherData c (outputAt (sourceCircuit c ty) input time) with
  | none => simp [publicOutput, hg] at hd
  | some words =>
      have hb : packWords words = bits := by simpa [publicOutput, hg] using hd
      have hp := gatherFields_pack_bound _ words (executed_fields_valid c ty input time) hg
      have hw := gatherData_packedWidth c _ words hg
      simpa [hb, hw, Casper.ComplexConvert.pow2] using hp

theorem public_data_decode (c : Configuration) (ty : BusType)
    (input : Nat → Input ty) (time bits : Nat)
    (hd : (publicOutput c ty (outputAt (sourceCircuit c ty) input time)).data = some bits) :
    ∃ words : List (Nat × Nat),
      gatherData c (outputAt (sourceCircuit c ty) input time) = some words ∧
      bits = packWords words ∧
      words.map Prod.fst = c.lanes.map (·.nOut) ∧
      unpackWords (c.lanes.map (·.nOut)) bits = words.map Prod.snd ∧
      List.ofFn (fun i : LaneIndex c =>
        ((outputAt (sourceCircuit c ty) input time).data i).value) =
        words.map (fun field => some field.2) := by
  cases hg : gatherData c (outputAt (sourceCircuit c ty) input time) with
  | none => simp [publicOutput, hg] at hd
  | some words =>
      have hb : packWords words = bits := by simpa [publicOutput, hg] using hd
      have hw := gatherData_widths c _ words hg
      refine ⟨words, rfl, hb.symm, hw, ?_, gatherData_lane_values c _ words hg⟩
      rw [← hb, ← hw]
      exact unpackWords_packWords words
        (gatherFields_valid _ words (executed_fields_valid c ty input time) hg)

def flagWords (c : Configuration) (out : Output c) : List (Nat × Nat) :=
  List.ofFn (fun i : LaneIndex c => (1, if out.flags i then 1 else 0))

theorem flagWords_valid (c : Configuration) (out : Output c) : WordsValid (flagWords c out) := by
  apply wordsValid_of_forall
  intro field hm
  rcases List.mem_ofFn.mp hm with ⟨i, hi⟩
  rw [← hi]
  cases hb : out.flags i <;> simp [Casper.ComplexConvert.pow2]

theorem packedWidth_ones (values : List Nat) :
    packedWidth (values.map (fun value => (1, value))) = values.length := by
  induction values with
  | nil => rfl
  | cons value rest ih => simp [packedWidth, ih, Nat.add_comm]

theorem flagWords_width (c : Configuration) (out : Output c) :
    packedWidth (flagWords c out) = c.lanes.length := by
  have he : flagWords c out =
      (List.ofFn (fun i : LaneIndex c => if out.flags i then 1 else 0)).map
        (fun value => (1, value)) := by simp [flagWords, Function.comp_def]
  rw [he, packedWidth_ones, List.length_ofFn]

theorem flagWords_widths (c : Configuration) (out : Output c) :
    (flagWords c out).map Prod.fst = List.replicate c.lanes.length 1 := by
  apply List.ext_getElem <;> simp [flagWords]

theorem public_overflow_bound (c : Configuration) (ty : BusType) (out : Output c) (bits : Nat)
    (ho : (publicOutput c ty out).overflow = some bits) : bits < 2 ^ c.lanes.length := by
  cases he : c.of with
  | false => simp [publicOutput, he] at ho
  | true =>
      have hb : packWords (flagWords c out) = bits := by
        simpa [publicOutput, he, flagWords] using ho
      have h := packWords_bound (flagWords c out) (flagWords_valid c out)
      simpa [hb, flagWords_width, Casper.ComplexConvert.pow2] using h

theorem public_overflow_decode (c : Configuration) (ty : BusType) (out : Output c) (bits : Nat)
    (ho : (publicOutput c ty out).overflow = some bits) :
    unpackWords (List.replicate c.lanes.length 1) bits =
      List.ofFn (fun i : LaneIndex c => if out.flags i then 1 else 0) := by
  cases he : c.of with
  | false => simp [publicOutput, he] at ho
  | true =>
      have hb : packWords (flagWords c out) = bits := by
        simpa [publicOutput, he, flagWords] using ho
      have hp := unpackWords_packWords (flagWords c out) (flagWords_valid c out)
      rw [flagWords_widths, hb] at hp
      simpa [flagWords, Function.comp_def] using hp

theorem public_misc_exact (c : Configuration) (ty : BusType)
    (input : Nat → Input ty) (time : Nat) :
    (publicOutput c ty (outputAt (sourceCircuit c ty) input time)).misc =
      if c.misc then some (if c.latency ≤ time then
        (input (time - c.latency)).misc.val else 0) else none := by
  change ((outputAt (sourceCircuit c ty) input time).misc).map (·.value) = _
  rw [misc_output_exact]
  cases hm : c.misc <;> by_cases ht : c.latency ≤ time <;> simp [ht, initialMisc]

theorem public_misc_bound (c : Configuration) (ty : BusType)
    (input : Nat → Input ty) (time bits : Nat)
    (hm : (publicOutput c ty (outputAt (sourceCircuit c ty) input time)).misc = some bits) :
    bits < 2 ^ ty.miscWidth := by
  rw [public_misc_exact] at hm
  cases he : c.misc with
  | false => simp [he] at hm
  | true =>
      by_cases ht : c.latency ≤ time
      · have hb : (input (time - c.latency)).misc.val = bits := by simpa [he, ht] using hm
        rw [← hb]
        exact (input (time - c.latency)).misc.isLt
      · have hb : 0 = bits := by simpa [he, ht] using hm
        subst bits
        exact Nat.two_pow_pos _

theorem misc_data_alignment (c : Configuration) (ty : BusType)
    (input : Nat → Input ty) (time : Nat) (i : LaneIndex c) (hm : c.misc = true) :
    ((outputAt (sourceCircuit c ty) input time).misc).map (·.origin) =
      some (((outputAt (sourceCircuit c ty) input time).data i).origin) := by
  rw [misc_output_exact, output_event]
  by_cases ht : c.latency ≤ time <;> simp [hm, ht, initialMisc]

theorem zero_data_value (c : Configuration) (ty : BusType) (time : Nat) (i : LaneIndex c) :
    ((outputAt (sourceCircuit c ty) (fun _ => zeroInput ty) time).data i).value = some 0 := by
  rw [data_output_exact]
  split
  next ht =>
    simp [convertedLane, sourceCircuit, sourceRouting, sliceLane, zeroInput,
      zeroBusWord, inputInteger_zero, laneConversion_zero]
  next ht => rfl

theorem public_data_exact (c : Configuration) (ty : BusType)
    (input : Nat → Input ty) (time : Nat) :
    (publicOutput c ty (outputAt (sourceCircuit c ty) input time)).data =
      if c.latency ≤ time then
        (gatherFields (List.ofFn (fun i : LaneIndex c =>
          ((laneAt c i).nOut,
            laneConversion (laneAt c i).requestedTypeOut (laneAt c i).quantization
              (laneAt c i).overflow (laneAt c i).nOut
              (laneAt c i).bpIn (laneAt c i).bpOut
              (sourceInteger c ty i (input (time - c.latency))))))).map packWords
      else some 0 := by
  by_cases ht : c.latency ≤ time
  · simp only [publicOutput, gatherData, data_output_exact, ite_eq_left ht]
    rfl
  · simp only [publicOutput, gatherData, data_output_exact, ite_eq_right ht, initialData]
    rw [lane_ofFn_map c (fun lane => (lane.nOut, some 0)), gatherFields_all_some_map]
    simp [packWords_zero_map]

theorem zero_public_data (c : Configuration) (ty : BusType) (time : Nat) :
    (publicOutput c ty (outputAt (sourceCircuit c ty) (fun _ => zeroInput ty) time)).data = some 0 := by
  simp only [publicOutput, gatherData, zero_data_value]
  rw [lane_ofFn_map c (fun lane => (lane.nOut, some 0)), gatherFields_all_some_map]
  simp [packWords_zero_map]

theorem zero_public_misc (c : Configuration) (ty : BusType) (time : Nat) :
    (publicOutput c ty (outputAt (sourceCircuit c ty) (fun _ => zeroInput ty) time)).misc =
      if c.misc then some 0 else none := by
  rw [public_misc_exact]
  simp [zeroInput, zeroBusWord]

theorem every_configuration_productive (c : Configuration) (hc : Valid c)
    (miscWidth event : Nat) :
    let ty : BusType := { width := inputWidth c, miscWidth := miscWidth }
    generate c ty = some (sourceCircuit c ty) ∧
    (publicOutput c ty (outputAt (sourceCircuit c ty) (fun _ => zeroInput ty)
      (event + c.latency))).data = some 0 ∧
    (publicOutput c ty (outputAt (sourceCircuit c ty) (fun _ => zeroInput ty)
      (event + c.latency))).misc = (if c.misc then some 0 else none) ∧
    ∀ i : LaneIndex c,
      ((outputAt (sourceCircuit c ty) (fun _ => zeroInput ty)
        (event + c.latency)).data i).origin = some event := by
  dsimp
  refine ⟨by simp [generate, hc], zero_public_data _ _ _, zero_public_misc _ _ _, ?_⟩
  intro i
  exact no_loss c _ _ event i

def pulseConfiguration (latency : Nat) : Configuration :=
  ⟨[⟨3, 3, 0, 0, .unsigned, false, .truncate, .wrap⟩,
    ⟨2, 2, 0, 0, .unsigned, true, .truncate, .wrap⟩],
    latency, true, true, false⟩

def pulseType : BusType := { width := 5, miscWidth := 2 }

def pulseInput (event time : Nat) : Input pulseType :=
  if time = event then ⟨⟨21, by decide⟩, ⟨2, by decide⟩⟩ else zeroInput pulseType

theorem pulse_configuration_valid (latency : Nat) : Valid (pulseConfiguration latency) := by
  simp [Valid, pulseConfiguration, LaneConfig.Valid, ConvertOfLaneValid, maxExpandBusBits]

theorem asymmetric_pulse_exact (latency event time : Nat) :
    (publicOutput (pulseConfiguration latency) pulseType
      (outputAt (sourceCircuit (pulseConfiguration latency) pulseType) (pulseInput event) time)).data =
      (if time = event + latency then some 21 else some 0) ∧
    (publicOutput (pulseConfiguration latency) pulseType
      (outputAt (sourceCircuit (pulseConfiguration latency) pulseType) (pulseInput event) time)).misc =
      (if time = event + latency then some 2 else some 0) := by
  rw [public_data_exact, public_misc_exact]
  by_cases ht : latency ≤ time
  · have he : time - latency = event ↔ time = event + latency := by omega
    by_cases hp : time = event + latency
    · have hd : time - latency = event := he.mpr hp
      simp [pulseConfiguration, ht, hd, hp, pulseInput, pulseType, sourceInteger,
        inputOffset, laneAt, inputInteger, laneConversion, conversion, unsignedConversion,
        Casper.ComplexConvert.convertBits, Casper.ComplexConvert.requantize,
        Casper.ComplexConvert.fit, Casper.ComplexConvert.signedDecode,
        Casper.ComplexConvert.encode, Casper.ComplexConvert.pow2,
        gatherFields, packWords, packedWidth]
      decide
    · have hd : time - latency ≠ event := by exact fun h => hp (he.mp h)
      simp [pulseConfiguration, ht, hd, hp, pulseInput, zeroInput, zeroBusWord, pulseType,
        sourceInteger, inputOffset, laneAt, inputInteger, laneConversion, conversion,
        unsignedConversion, Casper.ComplexConvert.convertBits, Casper.ComplexConvert.requantize,
        Casper.ComplexConvert.fit, Casper.ComplexConvert.signedDecode,
        Casper.ComplexConvert.encode, Casper.ComplexConvert.pow2,
        gatherFields, packWords, packedWidth]
  · have hp : time ≠ event + latency := by omega
    simp [pulseConfiguration, ht, hp]

/-- One `convert_of` lane discarding one integer bit (4 → 3 bits, BP 0). -/
def flagConfiguration (latency : Nat) : Configuration :=
  ⟨[⟨4, 3, 0, 0, .signed, true, .truncate, .wrap⟩], latency, false, true, false⟩

def flagType : BusType := { width := 4, miscWidth := 0 }

def flagInput (event time : Nat) : Input flagType :=
  if time = event then ⟨⟨4, by decide⟩, ⟨0, by decide⟩⟩ else zeroInput flagType

theorem flag_configuration_valid (latency : Nat) : Valid (flagConfiguration latency) := by
  simp [Valid, flagConfiguration, LaneConfig.Valid, ConvertOfLaneValid, maxExpandBusBits]

theorem nonzero_overflow_flag_exact (latency event time : Nat)
    (i : LaneIndex (flagConfiguration latency)) :
    (outputAt (sourceCircuit (flagConfiguration latency) flagType) (flagInput event) time).flags i =
      decide (time = event + latency) := by
  obtain ⟨k, hk⟩ := i
  have hk0 : k = 0 := by simp [flagConfiguration] at hk; omega
  subst hk0
  rw [flag_output_exact]
  by_cases ht : latency ≤ time
  · by_cases hp : time = event + latency
    · simp [flagConfiguration, hp, flagInput, laneAt, sliceLane, inputOffset, flagType]
      decide
    · have hd : time - latency ≠ event := by omega
      simp [flagConfiguration, ht, hd, hp, flagInput, zeroInput, zeroBusWord,
        laneAt, sliceLane]
      decide
  · have hp : time ≠ event + latency := by omega
    simp [flagConfiguration, ht, hp]

theorem public_overflow_uniform (c : Configuration) (ty : BusType) (out : Output c) (b : Bool)
    (ho : c.of = true) (h : ∀ i, out.flags i = b) :
    (publicOutput c ty out).overflow =
      some (packWords (List.replicate c.lanes.length (1, if b then 1 else 0))) := by
  have hfun : out.flags = fun _ => b := funext h
  simp only [publicOutput, ho, ite_true]
  rw [hfun]
  congr 2
  apply List.ext_getElem <;> simp

theorem nonzero_public_overflow_exact (latency event time : Nat) :
    (publicOutput (flagConfiguration latency) flagType
      (outputAt (sourceCircuit (flagConfiguration latency) flagType) (flagInput event) time)).overflow =
      some (if time = event + latency then 1 else 0) := by
  rw [public_overflow_uniform _ _ _ (decide (time = event + latency)) rfl
    (nonzero_overflow_flag_exact latency event time)]
  by_cases hp : time = event + latency <;> simp [flagConfiguration, hp, packWords_single]

/-- Positive `CASPER-008` execution witness: drives the rounding-induced overflow pulse
(`7/4 = 1.75` in `Fix_4_2 → Fix_3_1` with `roundAway`) through `outputAt` and proves
that the `convert_of` rounding register bank flags overflow at `event + latency`. -/
def roundingFlagConfiguration (latency : Nat) : Configuration :=
  ⟨[⟨4, 3, 2, 1, .signed, true, .roundAway, .saturate⟩], latency, false, true, false⟩

def roundingFlagInput (event time : Nat) : Input flagType :=
  if time = event then ⟨⟨7, by decide⟩, ⟨0, by decide⟩⟩ else zeroInput flagType

theorem nonzero_rounding_overflow_flag_exact (latency event time : Nat) :
    (publicOutput (roundingFlagConfiguration latency) flagType
      (outputAt (sourceCircuit (roundingFlagConfiguration latency) flagType)
        (roundingFlagInput event) time)).overflow =
      some (if time = event + latency then 1 else 0) := by
  have hlane : ∀ i : LaneIndex (roundingFlagConfiguration latency),
      (outputAt (sourceCircuit (roundingFlagConfiguration latency) flagType)
        (roundingFlagInput event) time).flags i = decide (time = event + latency) := by
    intro ⟨k, hk⟩
    have hk0 : k = 0 := by simp [roundingFlagConfiguration] at hk; omega
    subst hk0
    rw [flag_output_exact]
    by_cases ht : latency ≤ time
    · by_cases hp : time = event + latency
      · simp [roundingFlagConfiguration, hp, roundingFlagInput, laneAt, sliceLane,
          inputOffset, flagType]
        decide
      · have hd : time - latency ≠ event := by omega
        simp [roundingFlagConfiguration, ht, hd, hp, roundingFlagInput, zeroInput, zeroBusWord,
          laneAt, sliceLane]
        decide
    · have hp : time ≠ event + latency := by omega
      simp [roundingFlagConfiguration, ht, hp]
  rw [public_overflow_uniform _ _ _ (decide (time = event + latency)) rfl hlane]
  by_cases hp : time = event + latency <;> simp [roundingFlagConfiguration, hp, packWords_single]

/-- Positive `CASPER-083` execution witness: drives an unsigned-output (`type_out = 0`)
signed input pulse (`-1` = `15` in 4-bit signed → 3-bit unsigned Saturate) through
`outputAt`, proving both unsigned saturation (`0`) and `unsigned_overflow` (`1`) at
`event + latency`. -/
def unsignedOutConfiguration (latency : Nat) : Configuration :=
  ⟨[⟨4, 3, 0, 0, .signed, false, .truncate, .saturate⟩], latency, false, true, false⟩

def unsignedOutInput (event time : Nat) : Input flagType :=
  if time = event then ⟨⟨15, by decide⟩, ⟨0, by decide⟩⟩ else zeroInput flagType

theorem nonzero_unsigned_overflow_exact (latency event time : Nat) :
    (publicOutput (unsignedOutConfiguration latency) flagType
      (outputAt (sourceCircuit (unsignedOutConfiguration latency) flagType)
        (unsignedOutInput event) time)).data = some 0 ∧
    (publicOutput (unsignedOutConfiguration latency) flagType
      (outputAt (sourceCircuit (unsignedOutConfiguration latency) flagType)
        (unsignedOutInput event) time)).overflow =
      some (if time = event + latency then 1 else 0) := by
  constructor
  · rw [public_data_exact]
    by_cases ht : latency ≤ time
    · by_cases hp : time = event + latency
      · have hd : time - latency = event := by omega
        simp [unsignedOutConfiguration, ht, hd, unsignedOutInput, flagType, sourceInteger,
          inputOffset, laneAt, inputInteger, laneConversion, unsignedConversion, unsignedFit,
          Casper.ComplexConvert.requantize, Casper.ComplexConvert.signedDecode,
          Casper.ComplexConvert.pow2, gatherFields, packWords, packedWidth]
        decide
      · have hd : time - latency ≠ event := by omega
        simp [unsignedOutConfiguration, ht, hd, unsignedOutInput, zeroInput, zeroBusWord,
          flagType, sourceInteger, inputOffset, laneAt, inputInteger, laneConversion,
          unsignedConversion, unsignedFit, Casper.ComplexConvert.requantize,
          Casper.ComplexConvert.signedDecode, Casper.ComplexConvert.pow2,
          gatherFields, packWords, packedWidth]
    · simp [unsignedOutConfiguration, ht]
  · have hlane : ∀ i : LaneIndex (unsignedOutConfiguration latency),
        (outputAt (sourceCircuit (unsignedOutConfiguration latency) flagType)
          (unsignedOutInput event) time).flags i = decide (time = event + latency) := by
      intro ⟨k, hk⟩
      have hk0 : k = 0 := by simp [unsignedOutConfiguration] at hk; omega
      subst hk0
      rw [flag_output_exact]
      by_cases ht : latency ≤ time
      · by_cases hp : time = event + latency
        · simp [unsignedOutConfiguration, hp, unsignedOutInput, laneAt, sliceLane,
            inputOffset, flagType]
          decide
        · have hd : time - latency ≠ event := by omega
          simp [unsignedOutConfiguration, ht, hd, hp, unsignedOutInput, zeroInput, zeroBusWord,
            laneAt, sliceLane]
          decide
      · have hp : time ≠ event + latency := by omega
        simp [unsignedOutConfiguration, ht, hp]
    rw [public_overflow_uniform _ _ _ (decide (time = event + latency)) rfl hlane]
    by_cases hp : time = event + latency <;> simp [unsignedOutConfiguration, hp, packWords_single]

end Casper.BusConvertFamily
