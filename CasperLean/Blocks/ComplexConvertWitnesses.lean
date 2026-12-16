import CasperLean.Blocks.ComplexConvertContract

/-! Legal productive histories and distinguishing execution witnesses.
Concrete checks use kernel reduction (`decide`), never an external evaluator.
The parameterized pulse proves physical packed-value timing separately from
the ghost event indices. All declarations remain family-scoped. -/

namespace Casper.ComplexConvert.Witnesses

/-- Observe the physical public payload, without any ghost provenance. -/
def publicBits (c : Configuration) (ty : InputType)
    (input : Nat → Word ty.width) (time : Nat) : Nat :=
  (packOutput c.nOut (outputAt (sourceCircuit c ty) input time)).bits

abbrev pulseConfig (latency : Nat) : Configuration :=
  { nIn := 3, nOut := 3, latency := latency, bpIn := 0, bpOut := 0,
    quantization := .truncate, overflow := .wrap }

abbrev pulseType : InputType := ⟨6, false, 0⟩

/-- Packed real = 1, imaginary = -2; unequal halves detect a lane swap. -/
def pulseWord : Word 6 := ⟨14, by decide⟩

def pulseInput (event time : Nat) : Word 6 :=
  if time = event then pulseWord else zeroWord 6

theorem pulse_config_valid (latency : Nat) : Valid (pulseConfig latency) := by
  simp [Valid]

theorem pulse_configuration_admitted (latency : Nat) :
    (pulseConfig latency).toRaw.resolve = .ok (pulseConfig latency) ∧
    generate (pulseConfig latency) pulseType =
      some (sourceCircuit (pulseConfig latency) pulseType) := by
  constructor
  · exact resolve_roundtrip _ (pulse_config_valid latency)
  · exact (generate_exact _ _).mpr ⟨pulse_config_valid latency, by change 3 ≤ 6; decide⟩

theorem converted_zero_bits (c : Configuration) (ty : InputType) (event : Nat) :
    (packOutput c.nOut
      (convertedInputs (sourceCircuit c ty) event (zeroWord ty.width))).bits = 0 := by
  simp [packOutput, convertedInputs, sourceCircuit, sourceRouting, selectChannel,
    splitWord, convertWord, zeroWord]

theorem converted_pulse_bits (latency event : Nat) :
    (packOutput 3
      (convertedInputs (sourceCircuit (pulseConfig latency) pulseType) event pulseWord)).bits = 14 := by
  change (packOutput 3
    (convertedInputs (sourceCircuit (pulseConfig 0) pulseType) 0 pulseWord)).bits = 14
  decide

/-- For arbitrary source index and arbitrary latency, one nonzero physical
sample appears at exactly the correct output index. No origin field occurs
in this statement, so equal-zero startup payloads cannot hide a timing error. -/
theorem pulse_exact (latency event time : Nat) :
    publicBits (pulseConfig latency) pulseType (pulseInput event) time =
      if time = event + latency then 14 else 0 := by
  unfold publicBits
  dsimp only [pulseType]
  rw [output_exact]
  change (packOutput 3
    (if latency ≤ time then
      convertedInputs (sourceCircuit (pulseConfig latency) pulseType)
        (time - latency) (pulseInput event (time - latency))
    else (initialToken 3, initialToken 3))).bits = _
  by_cases h : latency ≤ time
  · rw [ite_eq_left h]
    by_cases he : time - latency = event
    · have ht : time = event + latency := by omega
      rw [ite_eq_left ht]
      simp only [pulseInput, ite_eq_left he]
      exact converted_pulse_bits latency (time - latency)
    · have ht : time ≠ event + latency := by omega
      rw [ite_eq_right ht]
      simp only [pulseInput, ite_eq_right he]
      exact converted_zero_bits _ _ _
  · rw [ite_eq_right h]
    have ht : time ≠ event + latency := by omega
    rw [ite_eq_right ht]
    rfl

theorem pulse_unique_delivery (latency event time : Nat) :
    publicBits (pulseConfig latency) pulseType (pulseInput event) time = 14 ↔
      time = event + latency := by
  rw [pulse_exact]
  by_cases h : time = event + latency <;> simp [h]

theorem pulse_delivered_with_identity (latency event : Nat) :
    publicBits (pulseConfig latency) pulseType (pulseInput event) (event + latency) = 14 ∧
    (outputAt (sourceCircuit (pulseConfig latency) pulseType)
      (pulseInput event) (event + latency)).1.origin = some event ∧
    (outputAt (sourceCircuit (pulseConfig latency) pulseType)
      (pulseInput event) (event + latency)).2.origin = some event := by
  refine ⟨by simp [pulse_exact], ?_⟩
  exact no_loss (pulseConfig latency) pulseType (pulseInput event) event

theorem pulse_zero_during_fill (latency event time : Nat) (h : time < latency) :
    publicBits (pulseConfig latency) pulseType (pulseInput event) time = 0 := by
  have ht : time ≠ event + latency := by omega
  simp [pulse_exact, ht]

/-- Actual 0- and 1-sample pipeline executions; the extra drain period clears
the last interesting event without an invented valid or enable signal. -/
theorem zero_latency_trace :
    runPrefix (sourceCircuit (pulseConfig 0) pulseType) (pulseInput 0) 3 =
      [⟨6, false, 0, 14⟩, ⟨6, false, 0, 0⟩, ⟨6, false, 0, 0⟩] := by decide

theorem one_latency_trace :
    runPrefix (sourceCircuit (pulseConfig 1) pulseType) (pulseInput 0) 3 =
      [⟨6, false, 0, 0⟩, ⟨6, false, 0, 14⟩, ⟨6, false, 0, 0⟩] := by decide

theorem packed_real_high_imaginary_low :
    (splitWord 3 6 pulseWord).1.val = 1 ∧
    (splitWord 3 6 pulseWord).2.val = 6 ∧
    sourceIntegers 3 6 pulseWord = (1, -2) ∧
    publicBits (pulseConfig 0) pulseType (fun _ => pulseWord) 0 = 14 := by decide

/-- The source reinterprets both slices, so input metadata cannot change the
complete output history when raw words and actual bus width are unchanged. -/
theorem incoming_metadata_ignored (c : Configuration) (width : Nat)
    (signed₁ signed₂ : Bool) (bp₁ bp₂ : Int) (input : Nat → Word width) (time : Nat) :
    outputAt (sourceCircuit c ⟨width, signed₁, bp₁⟩) input time =
      outputAt (sourceCircuit c ⟨width, signed₂, bp₂⟩) input time := by
  rw [output_exact, output_exact]
  rfl

/-- An actual eight-bit bus with three-bit components has two ignored middle
bits. Changing only those bits leaves both physical converted words intact. -/
theorem wider_bus_gap_witness :
    (splitWord 3 8 (⟨38, by decide⟩ : Word 8)).1.val = 1 ∧
    (splitWord 3 8 (⟨38, by decide⟩ : Word 8)).2.val = 6 ∧
    (splitWord 3 8 (⟨62, by decide⟩ : Word 8)).1.val = 1 ∧
    (splitWord 3 8 (⟨62, by decide⟩ : Word 8)).2.val = 6 ∧
    publicBits (pulseConfig 0) ⟨8, false, 0⟩
      (fun _ => (⟨38, by decide⟩ : Word 8)) 0 = 14 ∧
    publicBits (pulseConfig 0) ⟨8, false, 0⟩
      (fun _ => (⟨62, by decide⟩ : Word 8)) 0 = 14 := by decide

/-- On a legal four-bit bus with three-bit components the slices overlap.
The real component is the actual high three bits (111 = -1), not bits 5:3. -/
theorem overlapping_slice_witness :
    (splitWord 3 4 (⟨14, by decide⟩ : Word 4)).1.val = 7 ∧
    (splitWord 3 4 (⟨14, by decide⟩ : Word 4)).2.val = 6 ∧
    sourceIntegers 3 4 (⟨14, by decide⟩ : Word 4) = (-1, -2) ∧
    publicBits (pulseConfig 0) ⟨4, true, -9⟩
      (fun _ => (⟨14, by decide⟩ : Word 4)) 0 = 62 := by decide

def combinationalConfig (nIn nOut : Nat) (bpIn bpOut : Int)
    (q : Quant) (o : Overflow) : Configuration :=
  ⟨nIn, nOut, 0, bpIn, bpOut, q, o⟩

def combinationalBits (c : Configuration) (width : Nat) (input : Word width) : Nat :=
  publicBits c ⟨width, false, 0⟩ (fun _ => input) 0

theorem one_bit_datapath_witness :
    combinationalBits (combinationalConfig 1 1 0 0 .roundEven .saturate) 2
      ⟨2, by decide⟩ = 2 := by decide

theorem scaling_direction_witnesses :
    combinationalBits (combinationalConfig 3 3 0 0 .truncate .wrap) 6 pulseWord = 14 ∧
    combinationalBits (combinationalConfig 3 3 0 1 .truncate .wrap) 6 pulseWord = 20 ∧
    combinationalBits (combinationalConfig 3 3 1 0 .truncate .wrap) 6 pulseWord = 7 := by decide

/-- Simultaneous +1/2 and -1/2 components distinguish all three public
rounding choices at the final packed physical output. -/
theorem packed_halfway_modes :
    combinationalBits (combinationalConfig 3 3 1 0 .truncate .wrap) 6
      ⟨15, by decide⟩ = 7 ∧
    combinationalBits (combinationalConfig 3 3 1 0 .roundAway .wrap) 6
      ⟨15, by decide⟩ = 15 ∧
    combinationalBits (combinationalConfig 3 3 1 0 .roundEven .wrap) 6
      ⟨15, by decide⟩ = 0 := by decide

/-- Input real = +4 and imaginary = -5 overflow opposite ends of a signed
three-bit output range. Saturation and wrapping yield different packed words. -/
theorem packed_overflow_modes :
    combinationalBits (combinationalConfig 4 3 0 0 .truncate .wrap) 8
      ⟨75, by decide⟩ = 35 ∧
    combinationalBits (combinationalConfig 4 3 0 0 .truncate .saturate) 8
      ⟨75, by decide⟩ = 28 := by decide

theorem widening_preserves_signed_components :
    combinationalBits (combinationalConfig 3 4 0 0 .truncate .wrap) 6 pulseWord = 30 := by decide

def intendedInputType (c : Configuration) : InputType :=
  ⟨c.nIn + c.nIn, false, 0⟩

/-- A legal, total, productive witness for every admitted configuration,
including all quantizers, overflow modes, positive widths and integer binary
points. Production is witnessed by both physical payload and event identity. -/
theorem every_configuration_productive (c : Configuration) (hc : Valid c) (event : Nat) :
    generate c (intendedInputType c) = some (sourceCircuit c (intendedInputType c)) ∧
    publicBits c (intendedInputType c)
      (fun _ => zeroWord (c.nIn + c.nIn)) (event + c.latency) = 0 ∧
    (outputAt (sourceCircuit c (intendedInputType c))
      (fun _ => zeroWord (c.nIn + c.nIn)) (event + c.latency)).1.origin = some event ∧
    (outputAt (sourceCircuit c (intendedInputType c))
      (fun _ => zeroWord (c.nIn + c.nIn)) (event + c.latency)).2.origin = some event := by
  refine ⟨(generate_exact _ _).mpr ⟨hc, by simp [intendedInputType]⟩, ?_, ?_⟩
  · unfold publicBits
    dsimp only [intendedInputType]
    rw [output_exact]
    have h : c.latency ≤ event + c.latency := by omega
    rw [ite_eq_left h]
    exact converted_zero_bits _ _ _
  · exact no_loss c (intendedInputType c) (fun _ => zeroWord (c.nIn + c.nIn)) event

def uniformConfig (width latency : Nat) (q : Quant) (o : Overflow) : Configuration :=
  ⟨width, width, latency, 0, 0, q, o⟩

/-- All nine mode pairs admit a productive history at every positive
width and every natural latency in the mathematical model. -/
theorem positive_width_all_modes (width latency : Nat) (hw : 0 < width)
    (q : Quant) (o : Overflow) (event : Nat) :
    Valid (uniformConfig width latency q o) ∧
    publicBits (uniformConfig width latency q o)
      (intendedInputType (uniformConfig width latency q o))
      (fun _ => zeroWord (width + width)) (event + latency) = 0 ∧
    (outputAt (sourceCircuit (uniformConfig width latency q o)
      (intendedInputType (uniformConfig width latency q o)))
      (fun _ => zeroWord (width + width)) (event + latency)).1.origin = some event := by
  have hv : Valid (uniformConfig width latency q o) := ⟨hw, hw⟩
  have hp := every_configuration_productive (uniformConfig width latency q o) hv event
  exact ⟨hv, hp.2.1, hp.2.2.1⟩


theorem error_selection_positive :
    ({ rawMaskDefault with overflow := "Error" }).resolve =
      .ok { maskDefault with overflow := .flagError } ∧
    annotation { maskDefault with overflow := .flagError } = "8_7 ==> 8_7\ntruncate, error\nlatency = 3" ∧
    (converterParameters { maskDefault with overflow := .flagError }).overflow = "Flag as error" ∧
    checkedOutput (combinationalConfig 4 3 0 0 .truncate .flagError)
      ⟨8,false,0⟩ (fun _ => ⟨75,by decide⟩) 0 = none ∧
    checkedOutput (combinationalConfig 4 3 0 0 .truncate .flagError)
      ⟨8,false,0⟩ (fun _ => ⟨0,by decide⟩) 0 = some ⟨6,false,0,0⟩ :=
  ⟨rfl,by decide,rfl,by decide,by decide⟩


theorem numeric_classes (c : ArrayClass) :
    c = .char ∨ c ∈ [.double,.single,.int8,.uint8,.int16,.uint16,.int32,.uint32,.int64,.uint64,.logical] := by
  cases c <;> decide

theorem callback_validated (fs : Fields) (hf : (fs "defaults").evaluated = false)
    (c : Configuration) :
    validateEmpty fs (stateArgs (callback (evaluated c))) = none := by
  have hq : isEmpty (text c.quantization.sourceName) = false := by cases c.quantization <;> decide
  have ho : isEmpty (text c.overflow.sourceName) = false := by cases c.overflow <;> decide
  have hn (z : Int) : isEmpty (number z) = false := rfl
  simp [validateEmpty, validateOne, stateArgs, callback, evaluated, hf, hq, ho, hn]

/-- The unchanged library image redraws once. Even a constant hash suffices
for a subsequent genuine hit on the saved, ordered key. -/
theorem first_draw_then_hit (fs : Fields) (hf : (fs "defaults").evaluated = false)
    (h : Hash) (c : Configuration) (hc : Valid c) :
    let a := callback (evaluated c)
    let next : Cache := ⟨some (storedData h false (rowCell (stateArgs a)) (stateArgs a)),true⟩
    sourceInit "complex_convert" fs h false libraryCache a =
      .drawn c (redraw false a c) (.write next) ∧
    sourceInit "complex_convert" fs h false next a = .cacheHit := by
  have hv := callback_validated fs hf c
  refine ⟨legacy_redraw fs h false c hc hv, ?_⟩
  rw [validated_init _ _ _ _ _ c (typed_roundtrip c hc), (save_roundtrip fs h _ hv).1]

theorem error_both_children (q : Quant) (ni no l : Nat) (bi bo : Int) :
    let c : Configuration := ⟨ni,no,l,bi,bo,q,.flagError⟩
    let params := [("n_bits",toString no),("bin_pt",toString bo),
      ("quantization",q.sourceName),("overflow","Flag as error"),("latency",toString l)]
    let a := callback (evaluated c)
    redraw false a c = [.linkInactive,.set "convert_re" params,.set "convert_im" params,
      .set "c_to_ri" [("n_bits",toString ni)],.set "c_to_ri" [("bin_pt",toString bi)],
      .annotate (annotation c),.save (stateArgs a)] := rfl

theorem typed_entry_failure (fs : Fields) (h : Hash) (lib : Bool) (old : Cache)
    (v : Value) (hv : integer v = none) :
    sourceInit "complex_convert" fs h lib old
      (callback { evaluated maskDefault with ni := v }) = .rejected .nonIntegral := by
  apply rejection_before_cache
  rw [read_callback]
  simp only [validate, evaluated, read_quant, read_overflow, hv]

end Casper.ComplexConvert.Witnesses
