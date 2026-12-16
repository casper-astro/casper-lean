import CasperLean.Blocks.LoOscContract

/-!
# Exact numerical reference policies for the composed `lo_osc` circuit

The source fixes negative sine, positive cosine, and the asymmetric binary
point `n_bits - 1`.  It does not select a vendor rounding or overflow policy.
The explicit policies below are mathematical reference choices: floor or
nearest (ties toward positive infinity), each followed by wrap or saturation.
The finite image is constructed internally from that choice.  No theorem
assumes that an unspecified image already equals an intended sine table.

The all-time output and delivery formulas connect these internally constructed
images to the actual composed counter/ROM interpreter.  Exact residue/clamping
formulas replace an unjustified small global error claim: positive cosine
reaches +1, the excluded positive endpoint in the source-requested format.
The endpoint examples exercise the composed output, not only a coefficient.
-/

namespace Casper.Blocks.LoOscFamily

/-- Source-requested analytic expression, independently tabulated by waveform. -/
def referenceExpression (c : Config) (w : SincosFamily.Waveform) :
    SincosFamily.Expression :=
  ⟨w, (match w with | .sine => true | .cosine => false), c.width⟩

/-- Internally constructed mathematical reference image. These named policies
are not assertions about inherited SysGen ROM defaults. -/
noncomputable def referenceImages (c : Config) (rounding : SincosFamily.Rounding)
    (overflow : SincosFamily.Overflow) : Images c :=
  SincosFamily.referenceImages (childConfig c) rounding overflow

theorem referenceExpression_eq_child (c : Config) (w : SincosFamily.Waveform) :
    referenceExpression c w = SincosFamily.expression (childConfig c) w := by
  cases w <;> rfl

theorem referenceImages_word (c : Config) (rounding : SincosFamily.Rounding)
    (overflow : SincosFamily.Overflow) (w : SincosFamily.Waveform)
    (k : Fin (2 ^ c.width)) :
    referenceImages c rounding overflow w k =
      SincosFamily.referenceWord (referenceExpression c w) c.bitWidth
        ((c.bitWidth : Int) - 1) rounding overflow k.val := by
  cases w <;> rfl

/-- Principal exact arithmetic and timing theorem for every clock, including
startup, every reset history, and all four explicit numerical policy choices. -/
theorem reference_output_formula (c : Config) (rounding : SincosFamily.Rounding)
    (overflow : SincosFamily.Overflow) (reset : Reset)
    (w : SincosFamily.Waveform) (t : Nat) :
    outputAt (generate c (referenceImages c rounding overflow)) (portInputs reset)
      (waveformPort w) t =
      if t < c.latency then some ⟨.data (word c 0), none⟩ else
      some ⟨.data (word c (SincosFamily.referenceWord (referenceExpression c w)
        c.bitWidth ((c.bitWidth : Int) - 1) rounding overflow
        (specAddress c.width c.start c.step reset (t - c.latency)).val).val),
        some (t - c.latency)⟩ := by
  rw [output_waveform]
  simp only [dataSpec, sampleSpec, referenceImages_word]

/-- Every request reads the exact reference word for its independently
specified reset-age phase and arrives at the exact common lookup latency. -/
theorem reference_delivery_formula (c : Config) (rounding : SincosFamily.Rounding)
    (overflow : SincosFamily.Overflow) (reset : Reset)
    (w : SincosFamily.Waveform) (request : Nat) :
    outputAt (generate c (referenceImages c rounding overflow)) (portInputs reset)
      (waveformPort w) (request + c.latency) =
      some ⟨.data (word c (SincosFamily.referenceWord (referenceExpression c w)
        c.bitWidth ((c.bitWidth : Int) - 1) rounding overflow
        (specAddress c.width c.start c.step reset request).val).val), some request⟩ := by
  rw [delivery]
  simp only [sampleSpec, referenceImages_word]

theorem reference_delivery_wrap (c : Config) (rounding : SincosFamily.Rounding)
    (reset : Reset) (w : SincosFamily.Waveform) (request : Nat) :
    outputAt (generate c (referenceImages c rounding .wrap)) (portInputs reset)
      (waveformPort w) (request + c.latency) =
      some ⟨.data (word c
        (SincosFamily.roundedCode rounding
          (SincosFamily.referenceCoefficient (referenceExpression c w)
            (specAddress c.width c.start c.step reset request).val *
            (2 : ℝ) ^ ((c.bitWidth : Int) - 1)) %
          ((2 ^ c.bitWidth : Nat) : Int)).toNat), some request⟩ := by
  rw [reference_delivery_formula]
  simp only [SincosFamily.referenceWord_wrap_formula]

theorem reference_delivery_saturate (c : Config) (rounding : SincosFamily.Rounding)
    (reset : Reset) (w : SincosFamily.Waveform) (request : Nat) :
    outputAt (generate c (referenceImages c rounding .saturate)) (portInputs reset)
      (waveformPort w) (request + c.latency) =
      some ⟨.data (word c
        (SincosFamily.clampSigned c.bitWidth (SincosFamily.roundedCode rounding
          (SincosFamily.referenceCoefficient (referenceExpression c w)
            (specAddress c.width c.start c.step reset request).val *
            (2 : ℝ) ^ ((c.bitWidth : Int) - 1))) %
          ((2 ^ c.bitWidth : Nat) : Int)).toNat), some request⟩ := by
  rw [reference_delivery_formula]
  simp only [SincosFamily.referenceWord_saturate_formula]

theorem reference_negative_sine_exact (c : Config) (address : Nat) :
    SincosFamily.referenceCoefficient (referenceExpression c .sine) address =
      -Real.sin (SincosFamily.phase c.width address) := rfl

theorem reference_positive_cosine_exact (c : Config) (address : Nat) :
    SincosFamily.referenceCoefficient (referenceExpression c .cosine) address =
      Real.cos (SincosFamily.phase c.width address) := rfl

theorem reference_coefficient_bounds (c : Config) (w : SincosFamily.Waveform)
    (address : Nat) :
    -1 ≤ SincosFamily.referenceCoefficient (referenceExpression c w) address ∧
      SincosFamily.referenceCoefficient (referenceExpression c w) address ≤ 1 :=
  SincosFamily.referenceCoefficient_bounds _ _

/-- The negative-sine choice is observable at every existing quarter-cycle
address; this is not a merely decorative output name. -/
theorem reference_negative_sine_quarter (c : Config) (depth : Nat)
    (h : c.width = depth + 2) :
    SincosFamily.referenceCoefficient (referenceExpression c .sine) (2 ^ depth) = -1 := by
  simpa [referenceExpression, h] using
    SincosFamily.referenceCoefficient_sine_quarter true depth

theorem reference_quarter_in_table (c : Config) (depth : Nat)
    (h : c.width = depth + 2) : 2 ^ depth < 2 ^ c.width := by
  rw [h]
  exact SincosFamily.quarter_address_in_table depth

/-- Positive cosine equals the excluded positive endpoint of the requested
signed asymmetric format, for every positive output width. -/
theorem reference_cosine_excluded_endpoint (c : Config) :
    SincosFamily.referenceCoefficient (referenceExpression c .cosine) 0 =
      SincosFamily.signedHeadroom (c.bitWidth : Int) ((c.bitWidth : Int) - 1) := by
  exact SincosFamily.cosine_asymmetric_endpoint c.width (c.bitWidth : Int)

theorem reference_asymmetric_headroom (c : Config) :
    SincosFamily.signedHeadroom (c.bitWidth : Int) ((c.bitWidth : Int) - 1) = 1 := by
  exact SincosFamily.signedHeadroom_asymmetric (c.bitWidth : Int)

theorem reference_floor_bounds (c : Config) (w : SincosFamily.Waveform) (address : Nat) :
    (SincosFamily.roundedCode .floor
      (SincosFamily.scaledCoefficient (referenceExpression c w)
        ((c.bitWidth : Int) - 1) address) : ℝ) ≤
      SincosFamily.scaledCoefficient (referenceExpression c w)
        ((c.bitWidth : Int) - 1) address ∧
    SincosFamily.scaledCoefficient (referenceExpression c w)
        ((c.bitWidth : Int) - 1) address <
      (SincosFamily.roundedCode .floor
        (SincosFamily.scaledCoefficient (referenceExpression c w)
          ((c.bitWidth : Int) - 1) address) : ℝ) + 1 :=
  SincosFamily.roundedCode_floor_bounds _

/-- Before overflow handling, nearest rounding has the exact half-LSB error
interval, with its specified tie direction. No post-wrap small-error claim is
inferred from this pre-overflow result. -/
theorem reference_nearest_bounds (c : Config) (w : SincosFamily.Waveform)
    (address : Nat) :
    -(1 / 2 : ℝ) ≤
      SincosFamily.scaledCoefficient (referenceExpression c w)
          ((c.bitWidth : Int) - 1) address -
        (SincosFamily.roundedCode .nearest
          (SincosFamily.scaledCoefficient (referenceExpression c w)
            ((c.bitWidth : Int) - 1) address) : ℝ) ∧
    SincosFamily.scaledCoefficient (referenceExpression c w)
          ((c.bitWidth : Int) - 1) address -
        (SincosFamily.roundedCode .nearest
          (SincosFamily.scaledCoefficient (referenceExpression c w)
            ((c.bitWidth : Int) - 1) address) : ℝ) < 1 / 2 :=
  SincosFamily.roundedCode_nearest_bounds _

/-- Interpret the actual output word's signedness, width, and binary-point
metadata. The established output-width invariant supplies representability. -/
noncomputable def decodeDataWord (data : SincosFamily.DataWord) : ℝ :=
  let code : Int :=
    if data.signed then
      if data.bits < 2 ^ (data.width - 1) then (data.bits : Int)
      else (data.bits : Int) - ((2 ^ data.width : Nat) : Int)
    else (data.bits : Int)
  (code : ℝ) * SincosFamily.coefficientQuantum data.binaryPoint

noncomputable def decodePublicSample : Option Token → Option ℝ
  | some ⟨.data data, _⟩ => some (decodeDataWord data)
  | _ => none

theorem reference_delivery_decoded (c : Config) (rounding : SincosFamily.Rounding)
    (overflow : SincosFamily.Overflow) (reset : Reset)
    (w : SincosFamily.Waveform) (request : Nat) :
    decodePublicSample (outputAt (generate c (referenceImages c rounding overflow))
      (portInputs reset) (waveformPort w) (request + c.latency)) =
      some (SincosFamily.decodeReferenceWord (referenceExpression c w) c.bitWidth
        ((c.bitWidth : Int) - 1) rounding overflow
        (specAddress c.width c.start c.step reset request).val) := by
  rw [reference_delivery_formula]
  rfl

/-- Productive endpoint configuration at every positive address width and
every latency, including zero; reset history is left arbitrary below. -/
def endpointConfig (depth latency : Nat) : Config where
  bitWidth := 3
  width := depth + 1
  latency := latency
  start := 0
  step := 1
  width_pos := Nat.succ_pos depth
  bitWidth_pos := by decide

theorem endpoint_wrap_output (depth latency : Nat) (reset : Reset) :
    outputAt (generate (endpointConfig depth latency)
      (referenceImages (endpointConfig depth latency) .floor .wrap))
      (portInputs reset) 2 latency =
      some ⟨.data (word (endpointConfig depth latency) 4), some 0⟩ := by
  have h := reference_delivery_formula (endpointConfig depth latency)
    .floor .wrap reset .cosine 0
  simpa [waveformPort, referenceExpression, endpointConfig, specAddress, phaseSpec, age,
    (SincosFamily.cosine_asymmetric_wrap_witness (depth + 1)).1] using h

theorem endpoint_saturate_output (depth latency : Nat) (reset : Reset) :
    outputAt (generate (endpointConfig depth latency)
      (referenceImages (endpointConfig depth latency) .floor .saturate))
      (portInputs reset) 2 latency =
      some ⟨.data (word (endpointConfig depth latency) 3), some 0⟩ := by
  have h := reference_delivery_formula (endpointConfig depth latency)
    .floor .saturate reset .cosine 0
  simpa [waveformPort, referenceExpression, endpointConfig, specAddress, phaseSpec, age,
    (SincosFamily.cosine_asymmetric_saturate_witness (depth + 1)).1] using h

theorem endpoint_wrap_decoded (depth latency : Nat) (reset : Reset) :
    decodePublicSample (outputAt (generate (endpointConfig depth latency)
      (referenceImages (endpointConfig depth latency) .floor .wrap))
      (portInputs reset) 2 latency) = some (-1 : ℝ) := by
  have h := reference_delivery_decoded (endpointConfig depth latency)
    .floor .wrap reset .cosine 0
  simpa [waveformPort, referenceExpression, endpointConfig, specAddress, phaseSpec, age,
    (SincosFamily.cosine_asymmetric_wrap_witness (depth + 1)).2] using h

theorem endpoint_saturate_decoded (depth latency : Nat) (reset : Reset) :
    decodePublicSample (outputAt (generate (endpointConfig depth latency)
      (referenceImages (endpointConfig depth latency) .floor .saturate))
      (portInputs reset) 2 latency) = some ((3 : ℝ) / 4) := by
  have h := reference_delivery_decoded (endpointConfig depth latency)
    .floor .saturate reset .cosine 0
  simpa [waveformPort, referenceExpression, endpointConfig, specAddress, phaseSpec, age,
    (SincosFamily.cosine_asymmetric_saturate_witness (depth + 1)).2] using h

/-- An actual composed-output counterexample to identifying the two overflow
policies. It holds at the first delivered request for every reset history. -/
theorem endpoint_policy_outputs_distinct (depth latency : Nat) (reset : Reset) :
    outputAt (generate (endpointConfig depth latency)
      (referenceImages (endpointConfig depth latency) .floor .wrap))
      (portInputs reset) 2 latency ≠
    outputAt (generate (endpointConfig depth latency)
      (referenceImages (endpointConfig depth latency) .floor .saturate))
      (portInputs reset) 2 latency := by
  intro h
  have hd := congrArg decodePublicSample h
  rw [endpoint_wrap_decoded, endpoint_saturate_decoded] at hd
  norm_num at hd

/-- The manual's two rows describe the expressions before ROM quantization. -/
def documentedPort : SincosFamily.Waveform → Nat × String × Bool
  | .sine => (1,"sin",true)
  | .cosine => (2,"cos",false)

theorem manual_agreement (c : Config) (images : Images c) (address : Nat) :
    documentedPort .sine = (1,"sin",true) ∧ documentedPort .cosine = (2,"cos",false) ∧
    (generate c images).outputNames =
      [(documentedPort .sine).2.1,(documentedPort .cosine).2.1] ∧
    waveformPort .sine = (documentedPort .sine).1 ∧
    waveformPort .cosine = (documentedPort .cosine).1 ∧
    (SincosFamily.expression (childConfig c) .sine).negative = (documentedPort .sine).2.2 ∧
    (SincosFamily.expression (childConfig c) .cosine).negative = (documentedPort .cosine).2.2 ∧
    SincosFamily.referenceCoefficient (SincosFamily.expression (childConfig c) .sine) address =
      -Real.sin (2 * Real.pi * (address : ℝ) / (2 : ℝ) ^ c.width) ∧
    SincosFamily.referenceCoefficient (SincosFamily.expression (childConfig c) .cosine) address =
      Real.cos (2 * Real.pi * (address : ℝ) / (2 : ℝ) ^ c.width) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem documented_delivery (c : Config) (rnd : SincosFamily.Rounding)
    (ov : SincosFamily.Overflow) (reset : Reset) (w : SincosFamily.Waveform) (t : Nat) :
    outputAt (generate c (referenceImages c rnd ov)) (portInputs reset)
      (documentedPort w).1 (t + c.latency) =
      some ⟨.data (word c (SincosFamily.referenceWord ⟨w,(documentedPort w).2.2,c.width⟩
        c.bitWidth ((c.bitWidth : Int) - 1) rnd ov
        (specAddress c.width c.start c.step reset t).val).val), some t⟩ := by
  cases w
  · exact reference_delivery_formula c rnd ov reset .sine t
  · exact reference_delivery_formula c rnd ov reset .cosine t

end Casper.Blocks.LoOscFamily
