import CasperLean.Blocks.XengTvg

/-!
Numerical bounds, resolved-domain witnesses, and productive/control histories.
These witnesses are consequences of the executable circuit, with no assumed
child-correctness or output-contract hypothesis. The zero-sync-period example
uses the explicitly resolved modular start; vendor acceptance remains external.
-/

namespace Casper.Blocks.XengTvg

theorem intOfNat_as_cast (n : Nat) : Int.ofNat n = (n : Int) := rfl

theorem format_binpt_shift_exact (f : Format) :
    (outputBinPt f : Int) = f.binPt + (inputShift f : Int) := by
  simp only [inputShift, outputBinPt, intOfNat_as_cast]
  omega

theorem inputShift_negative_binpt (f : Format) :
    inputShift f = (-f.binPt).toNat := by
  simp only [inputShift, outputBinPt, intOfNat_as_cast]
  omega

theorem outputWidth_covers_input (f : Format) :
    f.width + inputShift f ≤ outputWidth f :=
  Nat.le_max_left _ _

theorem outputWidth_covers_generated (f : Format) :
    16 + outputBinPt f + (if f.signed then 1 else 0) ≤ outputWidth f :=
  Nat.le_max_right _ _

theorem outputWidth_positive (f : Format) : 0 < outputWidth f := by
  have h := outputWidth_covers_generated f
  omega

/-- Both sides are numerators over the positive denominator 2^outputBinPt. -/
theorem promoteInput_exact_scaling (f : Format) (bits : BitVec f.width) :
    promoteInput f bits = decode f bits * Int.ofNat (2 ^ (-f.binPt).toNat) := by
  simp [promoteInput, inputShift_negative_binpt]

/-- Generated integer codes have the same value in the common binary-point format. -/
theorem promoteCode_exact_scaling (f : Format) (code : Nat) :
    promoteCode f code = Int.ofNat (code * 2 ^ outputBinPt f) := by
  simp [promoteCode]

theorem packRamp_lt_65536 (up down : Nat) (hu : up < 16) (hd : down < 16) :
    packRamp up down < 65536 := by
  unfold packRamp
  omega

theorem packed_polarizations (up down : Nat) (hu : up < 16) (hd : down < 16) :
    packRamp up down < 65536 ∧
    packRamp up down / 4096 = up ∧
    packRamp up down / 256 % 16 = down ∧
    packRamp up down / 16 % 16 = up ∧
    packRamp up down % 16 = down := by
  refine ⟨packRamp_lt_65536 up down hu hd, ?_⟩
  have hpair : up * 16 + down < 256 := by omega
  have hdiv256 : packRamp up down / 256 = up * 16 + down := by
    unfold packRamp
    omega
  have hdiv16 : packRamp up down / 16 = (up * 16 + down) * 16 + up := by
    unfold packRamp
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold packRamp
    omega
  · rw [hdiv256]
    omega
  · rw [hdiv16]
    omega
  · unfold packRamp
    omega

theorem constantCode_lt_65536 (nibble : Fin 16) :
    constantCode nibble < 65536 := by
  have h := nibble.isLt
  unfold constantCode
  omega

theorem constantCode_digits (nibble : Fin 16) :
    constantCode nibble / 4096 = nibble.val ∧
    constantCode nibble / 256 % 16 = 10 ∧
    constantCode nibble / 16 % 16 = 4 ∧
    constantCode nibble % 16 = 14 := by
  have h := nibble.isLt
  unfold constantCode
  omega

theorem canonical_constant_code : constantCode ⟨1, by decide⟩ = 6734 := by
  decide

theorem tableCode_lt_65536 (registers : Fin 8 → BitVec 32) (row : Nat) :
    tableCode registers row < 65536 := by
  exact Nat.mod_lt _ (by decide)

theorem twoPow_positive (width : Nat) : 0 < 2 ^ width := by
  induction width with
  | zero => decide
  | succ width ih =>
    simpa [Nat.pow_succ] using Nat.mul_pos ih (by decide : 0 < (2 : Nat))

theorem promoteCode_range (f : Format) (code : Nat) (h : code < 65536) :
    0 ≤ promoteCode f code ∧ promoteCode f code < Int.ofNat (2 ^ (16 + outputBinPt f)) := by
  have hnat : code * 2 ^ outputBinPt f < 2 ^ (16 + outputBinPt f) := by
    calc
      code * 2 ^ outputBinPt f < 65536 * 2 ^ outputBinPt f :=
        Nat.mul_lt_mul_of_pos_right h (twoPow_positive _)
      _ = 2 ^ (16 + outputBinPt f) := by rw [Nat.pow_add]
  rw [promoteCode_exact_scaling]
  simp only [intOfNat_as_cast]
  omega

/-- Only the addressed low word matters, even for rows beyond the first cycle. -/
theorem register_slice (left right : Fin 8 → BitVec 32) (row : Nat)
    (h : (left ⟨row % 8, Nat.mod_lt _ (by decide)⟩).toNat % 65536 =
         (right ⟨row % 8, Nat.mod_lt _ (by decide)⟩).toNat % 65536) :
    tableCode left row = tableCode right (row + 8) ∧
    tableCode left row = (left ⟨row % 8, Nat.mod_lt _ (by decide)⟩).toNat % 65536 := by
  simp only [tableCode, Nat.add_mod_right, h, and_self]

theorem tableCode_of_bounded_row (registers : Fin 8 → BitVec 32) (row : Nat)
    (h : row < 8) : tableCode registers row = (registers ⟨row, h⟩).toNat % 65536 := by
  simp [tableCode, Nat.mod_eq_of_lt h]

theorem counter_bounded (width initial delta : Nat)
    (reset enable : Stream Bool) (t : Nat) :
    counter width initial delta reset enable t < 2 ^ width := by
  induction t with
  | zero => exact Nat.mod_lt _ (twoPow_positive width)
  | succ t ih =>
    simp only [counter]
    split
    · exact Nat.mod_lt _ (twoPow_positive width)
    · split
      · exact Nat.mod_lt _ (twoPow_positive width)
      · exact ih

theorem rampCode_bounded (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat) :
    packRamp (upCounter c input t) (downCounter c input t) < 65536 := by
  apply packRamp_lt_65536
  · exact counter_bounded 4 0 1 _ _ t
  · exact counter_bounded 4 15 15 _ _ t

theorem row_bounded (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat) :
    rowCounter c input t < 8 :=
  counter_bounded 3 0 1 _ _ t

theorem decode_unsigned (f : Format) (bits : BitVec f.width) (h : f.signed = false) :
    decode f bits = Int.ofNat bits.toNat := by
  simp [decode, h]

theorem decode_signed_negative (f : Format) (bits : BitVec f.width)
    (hs : f.signed = true) (hb : 2 ^ (f.width - 1) ≤ bits.toNat) :
    decode f bits = Int.ofNat bits.toNat - Int.ofNat (2 ^ f.width) := by
  simp [decode, hs, hb]

theorem decode_signed_range (f : Format) (bits : BitVec f.width)
    (hw : 0 < f.width) (hs : f.signed = true) :
    -Int.ofNat (2 ^ (f.width - 1)) ≤ decode f bits ∧
    decode f bits < Int.ofNat (2 ^ (f.width - 1)) := by
  have hbits := bits.isLt
  have hpositive := twoPow_positive (f.width - 1)
  have hpow : 2 ^ f.width = 2 ^ (f.width - 1) * 2 := by
    calc
      2 ^ f.width = 2 ^ ((f.width - 1) + 1) :=
        congrArg (fun n : Nat => 2 ^ n) (by omega)
      _ = 2 ^ (f.width - 1) * 2 := Nat.pow_succ _ _
  by_cases hb : 2 ^ (f.width - 1) ≤ bits.toNat
  · rw [decode_signed_negative f bits hs hb]
    simp only [intOfNat_as_cast]
    omega
  · have hdecode : decode f bits = Int.ofNat bits.toNat := by
      simp [decode, hs, hb]
    rw [hdecode]
    simp only [intOfNat_as_cast]
    omega

/-- Exact stored-integer range of a signed or unsigned fixed-point format. -/
def FitsFormat (f : Format) (numerator : Int) : Prop :=
  if f.signed then
    -Int.ofNat (2 ^ (f.width - 1)) ≤ numerator ∧ numerator < Int.ofNat (2 ^ (f.width - 1))
  else 0 ≤ numerator ∧ numerator < Int.ofNat (2 ^ f.width)

/-- Promotion of every legal input word fits the common format without overflow. -/
theorem promoteInput_representable (f : Format) (bits : BitVec f.width)
    (hw : 0 < f.width) : FitsFormat (outputFormat f) (promoteInput f bits) := by
  cases hs : f.signed with
  | false =>
    simp only [FitsFormat, outputFormat, hs, Bool.false_eq_true, ↓reduceIte]
    have hnat : bits.toNat * 2 ^ inputShift f < 2 ^ (f.width + inputShift f) := by
      calc
        bits.toNat * 2 ^ inputShift f < 2 ^ f.width * 2 ^ inputShift f :=
          Nat.mul_lt_mul_of_pos_right bits.isLt (twoPow_positive _)
        _ = 2 ^ (f.width + inputShift f) := (Nat.pow_add _ _ _).symm
    have hcap := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat))
      (outputWidth_covers_input f)
    have hnum : promoteInput f bits = Int.ofNat (bits.toNat * 2 ^ inputShift f) := by
      simp only [promoteInput, decode_unsigned f bits hs, intOfNat_as_cast, Int.natCast_mul]
    rw [hnum]
    simp only [intOfNat_as_cast]
    omega
  | true =>
    simp only [FitsFormat, outputFormat, hs, ↓reduceIte]
    have hr := decode_signed_range f bits hw hs
    have hscale : 0 < Int.ofNat (2 ^ inputShift f) := by
      have h := twoPow_positive (inputShift f)
      simp only [intOfNat_as_cast]
      omega
    have hlo := Int.mul_le_mul_of_nonneg_right hr.1 (Int.le_of_lt hscale)
    have hhi := Int.mul_lt_mul_of_pos_right hr.2 hscale
    have hmul : Int.ofNat (2 ^ (f.width - 1)) * Int.ofNat (2 ^ inputShift f) =
        Int.ofNat (2 ^ ((f.width - 1) + inputShift f)) := by
      simp only [Nat.pow_add, intOfNat_as_cast, Int.natCast_mul]
    rw [Int.neg_mul, hmul] at hlo
    rw [hmul] at hhi
    have hwidth : (f.width - 1) + inputShift f ≤ outputWidth f - 1 := by
      have h := outputWidth_covers_input f
      omega
    have hcap := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) hwidth
    unfold promoteInput
    simp only [intOfNat_as_cast] at *
    omega

/-- Every unsigned generated U16 code fits the same format, including its sign bit. -/
theorem promoteCode_representable (f : Format) (code : Nat) (hcode : code < 65536) :
    FitsFormat (outputFormat f) (promoteCode f code) := by
  have hr := promoteCode_range f code hcode
  have hw := outputWidth_covers_generated f
  cases hs : f.signed with
  | false =>
    simp only [FitsFormat, outputFormat, hs, Bool.false_eq_true, ↓reduceIte]
    have he : 16 + outputBinPt f ≤ outputWidth f := by
      simp only [hs, Bool.false_eq_true, ↓reduceIte] at hw
      omega
    have hcap := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) he
    simp only [intOfNat_as_cast] at *
    omega
  | true =>
    simp only [FitsFormat, outputFormat, hs, ↓reduceIte]
    have he : 16 + outputBinPt f ≤ outputWidth f - 1 := by
      simp only [hs, ↓reduceIte] at hw
      omega
    have hcap := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) he
    simp only [intOfNat_as_cast] at *
    omega

theorem signed_unsigned_distinguishing_witness :
    decode ⟨4, 3, true⟩ (BitVec.ofNat 4 15) = -1 ∧
    decode ⟨4, 3, false⟩ (BitVec.ofNat 4 15) = 15 ∧
    promoteInput ⟨4, -2, true⟩ (BitVec.ofNat 4 15) = -4 := by
  decide

theorem reset_over_enable (width initial delta : Nat)
    (reset enable : Stream Bool) (t : Nat) (hreset : reset t = true) :
    counter width initial delta reset enable (t + 1) = initial % 2 ^ width := by
  simp [counter, hreset]

theorem counter_stall (width initial delta : Nat)
    (reset enable : Stream Bool) (t : Nat)
    (hreset : reset t = false) (henable : enable t = false) :
    counter width initial delta reset enable (t + 1) =
      counter width initial delta reset enable t := by
  simp [counter, hreset, henable]

/-- Processor registers carrying a nonzero low word, with distinct high bits. -/
def witnessRegisters : Fin 8 → BitVec 32 :=
  fun row => BitVec.ofNat 32 (65536 * row.val + 43981)

/-- Literal simulation constants attached to tv0 through tv7 in the parent. -/
def simulationRegisters : Fin 8 → BitVec 32 :=
  fun row => BitVec.ofNat 32 (4369 * row.val)

theorem simulationRegisters_low16 (row : Fin 8) :
    (simulationRegisters row).toNat % 65536 = 4369 * row.val := by
  have hr := row.isLt
  have h32 : 4369 * row.val < 2 ^ 32 := by omega
  have h16 : 4369 * row.val < 65536 := by omega
  simp only [simulationRegisters, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h32, Nat.mod_eq_of_lt h16]

theorem simulation_table_row (row : Nat) :
    tableCode simulationRegisters row = 4369 * (row % 8) := by
  exact simulationRegisters_low16 _

def simulationInput (c : Config) (selector : Nat) (active : Bool) :
    Stream (Input c.dataFormat) :=
  fun _ => ⟨selector, false, BitVec.ofNat c.dataFormat.width 7, active, simulationRegisters⟩

def witnessInput (c : Config) (selector : Nat) (active : Bool) :
    Stream (Input c.dataFormat) :=
  fun _ => ⟨selector, false, BitVec.ofNat c.dataFormat.width 7, active, witnessRegisters⟩

theorem delay_constant_witness {α : Type} (cycles : Nat) (value : α) :
    delay cycles value (fun _ => value) = (fun _ => value) := by
  funext t
  induction cycles generalizing t with
  | zero => rfl
  | succ cycles ih =>
    cases t with
    | zero => rfl
    | succ t => exact ih t

theorem witness_use_mode_zero (c : Config) (active : Bool) :
    useTvg (witnessInput c 0 active) = (fun _ => false) := by
  simp [useTvg, witnessInput, delay_constant_witness]

/-- Pass-through carries a distinct source-clock identity for every input clock. -/
theorem mode_zero_productive (c : Config) (t : Nat) :
    (runCircuit c (witnessInput c 0 true) (t + 3)).data =
      some ⟨promoteInput c.dataFormat (BitVec.ofNat c.dataFormat.width 7), .input t⟩ ∧
    (runCircuit c (witnessInput c 0 true) (t + 3)).valid = true ∧
    (runCircuit c (witnessInput c 0 true) (t + 3)).sync = false := by
  have huse := witness_use_mode_zero c true
  simp [runCircuit, dataMux, delay, muxData, inputPacket, witnessInput,
    selectedValid, selectedSync, huse]

theorem mode_one_productive (c : Config) (t : Nat) :
    (runCircuit c (witnessInput c 1 false) (t + 5)).data =
      some (rampPacket c (witnessInput c 1 false) (t + 3)) ∧
    (runCircuit c (witnessInput c 1 false) (t + 5)).valid = true := by
  simp [runCircuit, dataMux, delay, muxData, witnessInput, selectedValid, useTvg]

theorem mode_two_productive (c : Config) (t : Nat) :
    (runCircuit c (witnessInput c 2 false) (t + 5)).data = some (constantPacket c) ∧
    (runCircuit c (witnessInput c 2 false) (t + 5)).valid = true := by
  simp [runCircuit, dataMux, delay, muxData, witnessInput, selectedValid, useTvg]

theorem mode_three_productive (c : Config) (t : Nat) :
    (runCircuit c (witnessInput c 3 false) (t + 5)).data =
      some (tablePacket c (witnessInput c 3 false) (t + 3)) ∧
    (runCircuit c (witnessInput c 3 false) (t + 5)).valid = true := by
  simp [runCircuit, dataMux, delay, muxData, witnessInput, selectedValid, useTvg]

theorem simulation_table_productive (c : Config) (t : Nat) :
    (runCircuit c (simulationInput c 3 false) (t + 5)).data =
      some ⟨promoteCode c.dataFormat (4369 * rowCounter c (simulationInput c 3 false) (t + 3)),
        .table (t + 3) (rowCounter c (simulationInput c 3 false) (t + 3))⟩ ∧
    (runCircuit c (simulationInput c 3 false) (t + 5)).valid = true := by
  have hr := row_bounded c (simulationInput c 3 false) (t + 3)
  simp [runCircuit, dataMux, delay, muxData, simulationInput, tablePacket,
    selectedValid, useTvg, simulation_table_row, Nat.mod_eq_of_lt hr]

theorem muxData_invalid (selector : Nat) (pass ramp fixed table : Packet)
    (h : 4 ≤ selector) : muxData selector pass ramp fixed table = none := by
  have heq : selector = (selector - 4) + 4 := by omega
  rw [heq]
  rfl

/-- Out-of-range selectors are diagnostic absent-data cases, not hardware modes. -/
theorem invalid_selector_absent (c : Config) (input : Stream (Input c.dataFormat))
    (t : Nat) (h : 4 ≤ (input t).selector) :
    (runCircuit c input (t + 2)).data = none := by
  simp only [runCircuit, dataMux, delay]
  exact muxData_invalid _ _ _ _ _ h

theorem invalid_selector_can_still_assert_valid (c : Config) (selector t : Nat)
    (h : 4 ≤ selector) :
    (runCircuit c (witnessInput c selector false) (t + 5)).data = none ∧
    (runCircuit c (witnessInput c selector false) (t + 5)).valid = true := by
  constructor
  · exact invalid_selector_absent c _ (t + 3) h
  · have hn : selector ≠ 0 := by omega
    simp [runCircuit, delay, selectedValid, useTvg, witnessInput, hn]

theorem generated_valid_startup_discrepancy (c : Config) :
    (runCircuit c (witnessInput c 2 false) 2).data = some (constantPacket c) ∧
    (runCircuit c (witnessInput c 2 false) 2).valid = false ∧
    (runCircuit c (witnessInput c 2 false) 5).valid = true := by
  simp [runCircuit, dataMux, delay, muxData, witnessInput, selectedValid, useTvg]

def switchingWitness (c : Config) : Stream (Input c.dataFormat) :=
  fun t => witnessInput c (if t < 3 then 0 else 2) false t

/-- A switch at clock 3 selects constant data at 5, but generated valid only at 8. -/
theorem switching_selector_discrepancy (c : Config) :
    (runCircuit c (switchingWitness c) 5).data = some (constantPacket c) ∧
    (runCircuit c (switchingWitness c) 5).valid = false ∧
    (runCircuit c (switchingWitness c) 8).valid = true := by
  simp [runCircuit, dataMux, delay, muxData, switchingWitness, witnessInput,
    selectedValid, useTvg]

def zeroParameterConfig : Config :=
  { defaultConfig with xIntBits := 0, syncPeriod := 0 }

theorem zero_parameter_trace :
    syncStart 0 = 1 ∧
    generatedSync zeroParameterConfig 0 = true ∧
    generatedSync zeroParameterConfig 1 = true ∧
    runCircuit zeroParameterConfig (witnessInput zeroParameterConfig 1 false) 5 =
      ⟨true, some ⟨11565, .ramp 3⟩, true⟩ ∧
    runCircuit zeroParameterConfig (witnessInput zeroParameterConfig 1 false) 6 =
      ⟨true, some ⟨3855, .ramp 4⟩, true⟩ := by
  decide

def simulationTraceConfig : Config :=
  { defaultConfig with xIntBits := 0, syncPeriod := 3 }

theorem single_clock_rows :
    runCircuit simulationTraceConfig (simulationInput simulationTraceConfig 3 false) 3 =
      ⟨false, some ⟨0, .table 1 0⟩, false⟩ ∧
    runCircuit simulationTraceConfig (simulationInput simulationTraceConfig 3 false) 4 =
      ⟨false, some ⟨4369, .table 2 1⟩, false⟩ ∧
    runCircuit simulationTraceConfig (simulationInput simulationTraceConfig 3 false) 5 =
      ⟨true, some ⟨8738, .table 3 2⟩, true⟩ ∧
    runCircuit simulationTraceConfig (simulationInput simulationTraceConfig 3 false) 6 =
      ⟨false, some ⟨0, .table 4 0⟩, true⟩ := by
  decide

theorem resolve_negative_integration (r : RawConfig) (h : r.xIntBits < 0) :
    resolve r = .error .negativeIntegrationBit := by
  simp [resolve, h]

theorem resolve_negative_sync (r : RawConfig)
    (hx : 0 ≤ r.xIntBits) (hs : r.syncPeriod < 0) :
    resolve r = .error .negativeSyncBit := by
  have hx' : ¬r.xIntBits < 0 := by omega
  simp [resolve, hx', hs]

theorem resolve_nonpositive_width (r : RawConfig)
    (hx : 0 ≤ r.xIntBits) (hs : 0 ≤ r.syncPeriod) (hw : r.dataWidth ≤ 0) :
    resolve r = .error .nonpositiveDataWidth := by
  have hx' : ¬r.xIntBits < 0 := by omega
  have hs' : ¬r.syncPeriod < 0 := by omega
  simp [resolve, hx', hs', hw]

theorem resolve_mixed_floating (r : RawConfig)
    (hx : 0 ≤ r.xIntBits) (hs : 0 ≤ r.syncPeriod)
    (hw : 0 < r.dataWidth) (ha : r.arithmetic = .floating) :
    resolve r = .error .mixedFloatingPoint := by
  have hx' : ¬r.xIntBits < 0 := by omega
  have hs' : ¬r.syncPeriod < 0 := by omega
  have hw' : ¬r.dataWidth ≤ 0 := by omega
  simp [resolve, hx', hs', hw', ha]

theorem resolve_fixed_success (r : RawConfig)
    (hx : 0 ≤ r.xIntBits) (hs : 0 ≤ r.syncPeriod)
    (hw : 0 < r.dataWidth) (ha : r.arithmetic = .fixed) :
    resolve r = .ok ⟨r.antBits, r.xIntBits.toNat, r.syncPeriod.toNat,
      ⟨r.dataWidth.toNat, r.dataBinPt, r.signed⟩, r.constantNibble⟩ := by
  have hx' : ¬r.xIntBits < 0 := by omega
  have hs' : ¬r.syncPeriod < 0 := by omega
  have hw' : ¬r.dataWidth ≤ 0 := by omega
  simp [resolve, hx', hs', hw', ha]

theorem raw_resolution_priority_witnesses :
    resolve ⟨0, -1, -1, 0, 0, false, .floating, ⟨1, by decide⟩⟩ =
      .error .negativeIntegrationBit ∧
    resolve ⟨0, 0, -1, 0, 0, false, .floating, ⟨1, by decide⟩⟩ =
      .error .negativeSyncBit ∧
    resolve ⟨0, 0, 0, 0, 0, false, .floating, ⟨1, by decide⟩⟩ =
      .error .nonpositiveDataWidth ∧
    resolve ⟨0, 0, 0, 1, 0, false, .floating, ⟨1, by decide⟩⟩ =
      .error .mixedFloatingPoint := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end Casper.Blocks.XengTvg
