import CasperLean.Blocks.DdsContract
import CasperLean.Blocks.LoConstPhase
import CasperLean.Blocks.LoOscNumerics

/-!
# DDS resolved arithmetic and explicit mathematical reference policies

The actual output formulas quantify over all lanes and arbitrary reset
histories. Reference tables are constructed internally from analytic sine and
cosine, not assumed correct. Their selected rounding/overflow policies remain
distinct from unassigned vendor defaults. Exact wrap/clamp formulas are used
because positive cosine reaches the excluded signed positive endpoint.
-/

namespace Casper.Dds

noncomputable def referenceConstants (fractionBits : Nat) (phase : Nat → Real) :
    Nat → Casper.LoConst.Resolved :=
  fun lane => Casper.LoConst.reference fractionBits (phase lane)

/-- Exact signed Q1.n constant execution, with a concrete internally derived
coefficient pair, at every source lane and every clock. -/
theorem constant_reference_contract (p : ConstantParams) (fractionBits : Nat)
    (phase : Nat → Real) (ins : Inputs) (lane t : Nat)
    (hl : lane < p.lanes) (hw : p.nBits = (fractionBits : Int) + 1) :
    outputAt (constantCircuit p (referenceConstants fractionBits phase)) ins
      ⟨lane, .sine⟩ t =
      some (.constant lane t (Casper.LoConst.value
        (Casper.LoConst.reference fractionBits (phase lane)).sin)) ∧
    outputAt (constantCircuit p (referenceConstants fractionBits phase)) ins
      ⟨lane, .cosine⟩ t =
      some (.constant lane t (Casper.LoConst.value
        (Casper.LoConst.reference fractionBits (phase lane)).cos)) ∧
    (Casper.LoConst.value (Casper.LoConst.reference fractionBits (phase lane)).sin).ty =
      Casper.LoConst.referenceTy fractionBits ∧
    (Casper.LoConst.value (Casper.LoConst.reference fractionBits (phase lane)).cos).ty =
      Casper.LoConst.referenceTy fractionBits ∧
    (Casper.LoConst.value (Casper.LoConst.reference fractionBits (phase lane)).sin).val =
      Casper.LoConst.referenceCode fractionBits (-Real.sin (phase lane)) ∧
    (Casper.LoConst.value (Casper.LoConst.reference fractionBits (phase lane)).cos).val =
      Casper.LoConst.referenceCode fractionBits (Real.cos (phase lane)) := by
  have hn : p.nBits ≠ 0 := by omega
  have hc := Casper.LoConst.reference_contract fractionBits (phase lane) (p.phase lane)
    #[] t t (Nat.le_refl t)
  exact ⟨by simp [constant_output, referenceConstants, constantValue, hl, hn],
    by simp [constant_output, referenceConstants, constantValue, hl, hn],
    hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2⟩

/-- Quantified half-LSB bound when nearest rounding stays within range.
No small-error conclusion is claimed across a wrap or saturation event. -/
theorem constant_reference_error (fractionBits : Nat) (x : Real)
    (hl : -(2 : Int) ^ fractionBits ≤ Casper.LoConst.referenceRaw fractionBits x)
    (hu : Casper.LoConst.referenceRaw fractionBits x ≤ (2 : Int) ^ fractionBits - 1) :
    |(Casper.LoConst.referenceCode fractionBits x : Real) / 2 ^ fractionBits - x| ≤
      1 / 2 / 2 ^ fractionBits :=
  Casper.LoConst.reference_error fractionBits x hl hu

noncomputable def referenceOscImages (p : OscParams)
    (rounding : Casper.Blocks.SincosFamily.Rounding)
    (overflow : Casper.Blocks.SincosFamily.Overflow) : OscImages p :=
  fun lane => Casper.Blocks.LoOscFamily.referenceImages (oscChild p lane) rounding overflow

theorem oscillator_reference_output (p : OscParams)
    (rounding : Casper.Blocks.SincosFamily.Rounding)
    (overflow : Casper.Blocks.SincosFamily.Overflow) (reset : Reset)
    (port : Port) (t : Nat) (hl : port.lane < p.lanes) :
    outputAt (oscillatorCircuit p (referenceOscImages p rounding overflow))
      (portInputs reset) port t =
      if t < p.latency then some (.oscillator port.lane
        ⟨.data (Casper.Blocks.LoOscFamily.word (oscChild p port.lane) 0), none⟩)
      else some (.oscillator port.lane
        ⟨.data (Casper.Blocks.LoOscFamily.word (oscChild p port.lane)
          (Casper.Blocks.SincosFamily.referenceWord
            (Casper.Blocks.LoOscFamily.referenceExpression (oscChild p port.lane) port.waveform)
            p.bitWidth ((p.bitWidth : Int) - 1) rounding overflow
            (Casper.Blocks.LoOscFamily.specAddress p.width (p.start port.lane) p.step
              reset (t - p.latency)).val).val), some (t - p.latency)⟩) := by
  rw [oscillator_output_child _ _ _ _ _ hl]
  have hp : childPort port.waveform = Casper.Blocks.LoOscFamily.waveformPort port.waveform := by
    cases port.waveform <;> rfl
  rw [hp]
  change (Casper.Blocks.LoOscFamily.outputAt
    (Casper.Blocks.LoOscFamily.generate (oscChild p port.lane)
      (Casper.Blocks.LoOscFamily.referenceImages (oscChild p port.lane) rounding overflow))
    (Casper.Blocks.LoOscFamily.portInputs reset)
    (Casper.Blocks.LoOscFamily.waveformPort port.waveform) t).map _ = _
  rw [Casper.Blocks.LoOscFamily.reference_output_formula]
  by_cases ht : t < p.latency <;>
    simp only [oscChild, ht, ite_true, ite_false, Option.map_some]

theorem oscillator_reference_delivery (p : OscParams)
    (rounding : Casper.Blocks.SincosFamily.Rounding)
    (overflow : Casper.Blocks.SincosFamily.Overflow) (reset : Reset)
    (port : Port) (request : Nat) (hl : port.lane < p.lanes) :
    outputAt (oscillatorCircuit p (referenceOscImages p rounding overflow))
      (portInputs reset) port (request + p.latency) =
      some (.oscillator port.lane
        ⟨.data (Casper.Blocks.LoOscFamily.word (oscChild p port.lane)
          (Casper.Blocks.SincosFamily.referenceWord
            (Casper.Blocks.LoOscFamily.referenceExpression (oscChild p port.lane) port.waveform)
            p.bitWidth ((p.bitWidth : Int) - 1) rounding overflow
            (Casper.Blocks.LoOscFamily.specAddress p.width (p.start port.lane) p.step
              reset request).val).val), some request⟩) := by
  rw [oscillator_reference_output p rounding overflow reset port _ hl]
  simp

noncomputable def decodeOscillator : Option Sample → Option Real
  | some (.oscillator _ token) => Casper.Blocks.LoOscFamily.decodePublicSample (some token)
  | _ => none

theorem oscillator_reference_decoded (p : OscParams)
    (rounding : Casper.Blocks.SincosFamily.Rounding)
    (overflow : Casper.Blocks.SincosFamily.Overflow) (reset : Reset)
    (port : Port) (request : Nat) (hl : port.lane < p.lanes) :
    decodeOscillator (outputAt (oscillatorCircuit p (referenceOscImages p rounding overflow))
      (portInputs reset) port (request + p.latency)) =
      some (Casper.Blocks.SincosFamily.decodeReferenceWord
        (Casper.Blocks.LoOscFamily.referenceExpression (oscChild p port.lane) port.waveform)
        p.bitWidth ((p.bitWidth : Int) - 1) rounding overflow
        (Casper.Blocks.LoOscFamily.specAddress p.width (p.start port.lane) p.step
          reset request).val) := by
  rw [oscillator_reference_delivery p rounding overflow reset port request hl]
  rfl

/-- Source negative-sine/positive-cosine convention at every lane and address. -/
theorem oscillator_reference_signs (p : OscParams) (lane address : Nat) :
    Casper.Blocks.SincosFamily.referenceCoefficient
      (Casper.Blocks.LoOscFamily.referenceExpression (oscChild p lane) .sine) address =
      -Real.sin (Casper.Blocks.SincosFamily.phase p.width address) ∧
    Casper.Blocks.SincosFamily.referenceCoefficient
      (Casper.Blocks.LoOscFamily.referenceExpression (oscChild p lane) .cosine) address =
      Real.cos (Casper.Blocks.SincosFamily.phase p.width address) := ⟨rfl, rfl⟩

theorem oscillator_reference_rounding (p : OscParams) (lane : Nat) (w : Waveform)
    (address : Nat) :
    (Casper.Blocks.SincosFamily.roundedCode .floor
      (Casper.Blocks.SincosFamily.scaledCoefficient
        (Casper.Blocks.LoOscFamily.referenceExpression (oscChild p lane) w)
        ((p.bitWidth : Int) - 1) address) : Real) ≤
      Casper.Blocks.SincosFamily.scaledCoefficient
        (Casper.Blocks.LoOscFamily.referenceExpression (oscChild p lane) w)
        ((p.bitWidth : Int) - 1) address ∧
    Casper.Blocks.SincosFamily.scaledCoefficient
      (Casper.Blocks.LoOscFamily.referenceExpression (oscChild p lane) w)
      ((p.bitWidth : Int) - 1) address <
      (Casper.Blocks.SincosFamily.roundedCode .floor
        (Casper.Blocks.SincosFamily.scaledCoefficient
          (Casper.Blocks.LoOscFamily.referenceExpression (oscChild p lane) w)
          ((p.bitWidth : Int) - 1) address) : Real) + 1 :=
  Casper.Blocks.LoOscFamily.reference_floor_bounds (oscChild p lane) w address

/-- Every positive address/output width, lane count and latency has productive
resolved images; no assumption that a useful image already exists is needed. -/
def zeroImages (p : OscParams) : OscImages p :=
  fun _ _ _ => ⟨0, by exact pow_pos (by decide : 0 < (2 : Nat)) p.bitWidth⟩

theorem productive_oscillator_witness (p : OscParams) (reset : Reset)
    (port : Port) (t : Nat) (hl : port.lane < p.lanes) :
    ∃ sample, outputAt (oscillatorCircuit p (zeroImages p)) (portInputs reset) port t =
      some sample := oscillator_always_produces p (zeroImages p) reset port t hl

def usefulConstantParams (lanes fractionBits : Nat) : ConstantParams :=
  ⟨lanes, (fractionBits : Int) + 1, fun _ => "pi/2"⟩

theorem productive_constant_witness (lanes fractionBits : Nat) (ins : Inputs)
    (lane t : Nat) (hl : lane < lanes) :
    outputAt (constantCircuit (usefulConstantParams lanes fractionBits)
      (fun _ => Casper.LoConst.useful fractionBits)) ins ⟨lane, .sine⟩ t =
      some (.constant lane t (Casper.LoConst.value (Casper.LoConst.useful fractionBits).sin)) ∧
    outputAt (constantCircuit (usefulConstantParams lanes fractionBits)
      (fun _ => Casper.LoConst.useful fractionBits)) ins ⟨lane, .cosine⟩ t =
      some (.constant lane t (Casper.LoConst.value (Casper.LoConst.useful fractionBits).cos)) ∧
    (Casper.LoConst.value (Casper.LoConst.useful fractionBits).sin).val = -(2 : Int) ^ fractionBits ∧
    (Casper.LoConst.value (Casper.LoConst.useful fractionBits).cos).val = 0 := by
  have hn : (fractionBits : Int) + 1 ≠ 0 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [constant_output, usefulConstantParams, constantValue, hl, hn]
  · simp [constant_output, usefulConstantParams, constantValue, hl, hn]
  · rw [Casper.LoConst.constant_decoded _ (by simp [Casper.LoConst.useful])]
    exact (Casper.LoConst.useful_codes fractionBits).1
  · rw [Casper.LoConst.constant_decoded _ (by simp [Casper.LoConst.useful])]
    exact (Casper.LoConst.useful_codes fractionBits).2

def witnessOscParams (latency : Nat) : OscParams :=
  { lanes := 2, width := 3, bitWidth := 4, latency := latency
    start := fun lane => lane, step := 2
    width_pos := by decide, bitWidth_pos := by decide }

def addressImages (latency : Nat) : OscImages (witnessOscParams latency) :=
  fun _ _ address => ⟨address.val, by
    have h : address.val < 8 := address.isLt
    change address.val < 16
    omega⟩

def distinguishingImages (latency : Nat) : OscImages (witnessOscParams latency) :=
  fun _ waveform address => match waveform with
  | .sine => ⟨address.val, by
      have h : address.val < 8 := address.isLt
      change address.val < 16
      omega⟩
  | .cosine => ⟨address.val + 8, by
      have h : address.val < 8 := address.isLt
      change address.val + 8 < 16
      omega⟩

/-- Distinct child-ROM ranges make a swapped sine/cosine wire observable. -/
theorem waveform_routing_witness (reset : Reset) :
    outputAt (oscillatorCircuit (witnessOscParams 2) (distinguishingImages 2))
      (portInputs reset) ⟨1, .sine⟩ 2 =
      some (.oscillator 1
        ⟨.data (Casper.Blocks.LoOscFamily.word (oscChild (witnessOscParams 2) 1) 1), some 0⟩) ∧
    outputAt (oscillatorCircuit (witnessOscParams 2) (distinguishingImages 2))
      (portInputs reset) ⟨1, .cosine⟩ 2 =
      some (.oscillator 1
        ⟨.data (Casper.Blocks.LoOscFamily.word (oscChild (witnessOscParams 2) 1) 9), some 0⟩) := by
  constructor <;> rw [oscillator_output_spec] <;>
    simp [Casper.Blocks.LoOscFamily.dataSpec, Casper.Blocks.LoOscFamily.sampleSpec,
      Casper.Blocks.LoOscFamily.specAddress, Casper.Blocks.LoOscFamily.phaseSpec,
      Casper.Blocks.LoOscFamily.age, Casper.Blocks.LoOscFamily.modulus,
      witnessOscParams, oscChild, distinguishingImages]

/-- At request one the legal two-lane step reaches the quarter-cycle address.
The actual reference output is negative one, encoded as signed four-bit 8. -/
theorem negative_sine_reference_witness (latency : Nat) :
    outputAt (oscillatorCircuit (witnessOscParams latency)
      (referenceOscImages (witnessOscParams latency) .floor .wrap))
      (portInputs (fun _ => false)) ⟨0, .sine⟩ (1 + latency) =
      some (.oscillator 0
        ⟨.data (Casper.Blocks.LoOscFamily.word
          (oscChild (witnessOscParams latency) 0) 8), some 1⟩) := by
  change outputAt _ _ _ (1 + (witnessOscParams latency).latency) = _
  rw [oscillator_reference_delivery (witnessOscParams latency) .floor .wrap
    (fun _ => false) ⟨0, .sine⟩ 1 (by change 0 < 2; decide)]
  have hphase :
      (Casper.Blocks.LoOscFamily.specAddress 3 0 2 (fun _ => false) 1).val = 2 := by decide
  have hcoeff : Casper.Blocks.SincosFamily.referenceCoefficient
      ⟨.sine, true, 3⟩ 2 = -1 :=
    Casper.Blocks.SincosFamily.referenceCoefficient_sine_quarter true 1
  simp only [witnessOscParams, oscChild,
    Casper.Blocks.LoOscFamily.referenceExpression,
    Casper.Blocks.SincosFamily.referenceWord_wrap_formula]
  norm_num [hphase, hcoeff, Casper.Blocks.SincosFamily.roundedCode]

/-- Equal payload images still retain distinct lane/request identities. -/
theorem equal_payload_identity_witness (reset : Reset) :
    originOf (outputAt
      (oscillatorCircuit (witnessOscParams 1) (zeroImages (witnessOscParams 1)))
      (portInputs reset) ⟨0, .sine⟩ 2) = some (0, 1) ∧
    originOf (outputAt
      (oscillatorCircuit (witnessOscParams 1) (zeroImages (witnessOscParams 1)))
      (portInputs reset) ⟨1, .sine⟩ 2) = some (1, 1) := by
  constructor <;> rw [oscillator_origin _ _ _ _ _ (by decide)] <;> rfl

/-- A synchronous reset on edge zero reloads both lane starts. It does not
replace the already requested phase at clock zero or flush ROM stages. -/
theorem reset_priority_witness :
    outputAt (oscillatorCircuit (witnessOscParams 1) (addressImages 1))
      (portInputs (fun _ => true)) ⟨0, .sine⟩ 2 =
      some (.oscillator 0
        ⟨.data (Casper.Blocks.LoOscFamily.word (oscChild (witnessOscParams 1) 0) 0), some 1⟩) ∧
    outputAt (oscillatorCircuit (witnessOscParams 1) (addressImages 1))
      (portInputs (fun _ => false)) ⟨0, .sine⟩ 2 =
      some (.oscillator 0
        ⟨.data (Casper.Blocks.LoOscFamily.word (oscChild (witnessOscParams 1) 0) 2), some 1⟩) := by
  constructor <;> rw [oscillator_output_spec] <;>
    simp [Casper.Blocks.LoOscFamily.dataSpec, Casper.Blocks.LoOscFamily.sampleSpec,
      Casper.Blocks.LoOscFamily.specAddress, Casper.Blocks.LoOscFamily.phaseSpec,
      Casper.Blocks.LoOscFamily.age, Casper.Blocks.LoOscFamily.modulus,
      witnessOscParams, oscChild, addressImages]

theorem zero_latency_witness (reset : Reset) :
    outputAt (oscillatorCircuit (witnessOscParams 0) (addressImages 0))
      (portInputs reset) ⟨1, .cosine⟩ 0 =
      some (.oscillator 1
        ⟨.data (Casper.Blocks.LoOscFamily.word (oscChild (witnessOscParams 0) 1) 1), some 0⟩) := by
  rw [oscillator_output_spec]
  simp [Casper.Blocks.LoOscFamily.dataSpec, Casper.Blocks.LoOscFamily.sampleSpec,
    Casper.Blocks.LoOscFamily.specAddress, Casper.Blocks.LoOscFamily.phaseSpec,
    Casper.Blocks.LoOscFamily.age, Casper.Blocks.LoOscFamily.modulus,
    witnessOscParams, oscChild, addressImages]

end Casper.Dds
