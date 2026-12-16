/- Uniform generated coefficient values for stock shared and decimated FFT stages. -/
import CasperLean.Blocks.CoeffGenStagePackedDecimationOutput
import CasperLean.Blocks.CoeffGenStageSharedReversionOutput
import CasperLean.Blocks.CoeffGenStageQuarterOutput

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Dispatch follows the original source's storage choices at the stock 18-bit width
and bit limit eight. Every branch keeps its actual RAM and sign pipeline. -/
def coeffGenStageDefaultValue (p : CoeffGenP) (stage : ℕ) (rst en : ℕ → Bool) (t : ℕ) : TV :=
  if stage≤4 then coeffGenStageSharedCanonicalValue p stage true rst en t
  else if stage≤10 then coeffGenStagePackedCanonicalValue p stage false rst en t
  else if stage=11 then coeffGenStageSharedCanonicalValue p stage false rst en t
  else coeffGenStageQuarterCanonicalValue p stage false rst en t

/-- The generated stock stage coefficient output for every stage from three onward. -/
theorem coeffGenStage_default_sem_value (p : CoeffGenP) (stage : ℕ)
    (hs : 3 ≤ stage) (hf : stage ≤ p.FFTSize)
    (hwidth : p.coeffBitWidth=18) (hlimit : p.coeffsBitLimit=8)
    (hshare : p.coeffSharing=true) (hdec : p.coeffDecimation=true)
    (ins : Array CGTableStream) (T : ℕ) (controls : CoeffGenStageControls p ins T) (fuel t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (coeffGen (coeffGenStageParams p stage) none) ins T)[0]?.bind (·[t]?)).getD none =
      some (coeffGenStageDefaultValue p stage controls.rst controls.en t) := by
  by_cases hlo : stage≤4
  · simpa [coeffGenStageDefaultValue,hlo] using
      coeffGenStage_shared_sem_defaults p stage hs hlo hf hwidth hlimit hshare ins T controls fuel t ht
  · by_cases hmid : stage≤10
    · by_cases hshort : stage≤7
      · simpa [coeffGenStageDefaultValue,hlo,hmid] using
          coeffGenStage_packed_sem_defaults p stage (by omega) hshort hf hwidth hlimit hshare ins T controls fuel t ht
      · simpa [coeffGenStageDefaultValue,hlo,hmid] using
          coeffGenStage_packed_long_sem_defaults p stage (by omega) hmid hf hwidth hlimit hshare hdec ins T controls fuel t ht
    · by_cases hend : stage=11
      · subst stage
        simpa [coeffGenStageDefaultValue] using
          coeffGenStage_shared_reversion_sem_defaults p hf hwidth hlimit hshare hdec ins T controls fuel t ht
      · simpa [coeffGenStageDefaultValue,hlo,hmid,hend] using
          coeffGenStage_quarter_sem_defaults p stage (by omega) hf hwidth hlimit hshare hdec ins T controls fuel t ht

/-- All four real source branches have the same initial BRAM/output zero interval. -/
theorem coeffGenStageDefaultValue_startup (p : CoeffGenP) (stage : ℕ)
    (rst en : ℕ → Bool) (t : ℕ) (ht : t<p.bramLatency+1) :
    coeffGenStageDefaultValue p stage rst en t=⟨{w:=2*p.coeffBitWidth},0⟩ := by
  unfold coeffGenStageDefaultValue
  split_ifs
  · exact coeffGenStageSharedCanonicalValue_startup p stage true rst en t ht
  · exact coeffGenStagePackedCanonicalValue_startup p stage false rst en t ht
  · exact coeffGenStageSharedCanonicalValue_startup p stage false rst en t ht
  · exact coeffGenStageQuarterCanonicalValue_startup p stage false rst en t ht

/-- An original generated stock stage is initially zero for the actual RAM fill interval. -/
theorem coeffGenStage_default_sem_startup (p : CoeffGenP) (stage : ℕ)
    (hs : 3 ≤ stage) (hf : stage ≤ p.FFTSize)
    (hwidth : p.coeffBitWidth=18) (hlimit : p.coeffsBitLimit=8)
    (hshare : p.coeffSharing=true) (hdec : p.coeffDecimation=true)
    (ins : Array CGTableStream) (T : ℕ) (controls : CoeffGenStageControls p ins T) (fuel t : ℕ)
    (ht : t≤T) (hstart : t<p.bramLatency+1) :
    ((Netlist.sem fuel (coeffGen (coeffGenStageParams p stage) none) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=2*p.coeffBitWidth},0⟩ := by
  rw [coeffGenStage_default_sem_value p stage hs hf hwidth hlimit hshare hdec ins T controls fuel t ht,
    coeffGenStageDefaultValue_startup p stage controls.rst controls.en t hstart]

/-- Exact settled source lookups. Shared branches keep their saturated sign operations;
packed branches keep the original `genVal` machine results. -/
def coeffGenStageDefaultLookup (p : CoeffGenP) (stage : ℕ) (theta : ℕ) : TV :=
  let shared := coeffGenStageSharedCosinP p stage (if stage≤4 then "distributed RAM" else "BRAM")
  let quarter := coeffGenStageQuarterCosinP p stage "BRAM"
  if stage≤4 ∨ stage=11 then
    ⟨{w:=2*p.coeffBitWidth},cosinRunSharedLookup shared false theta * 2^p.coeffBitWidth +
      cosinRunSharedLookup shared true theta⟩
  else if stage≤10 then
    ⟨{w:=2*p.coeffBitWidth},d2u p.coeffBitWidth (p.coeffBitWidth-1) (genVal "cos" 0 stage theta) * 2^p.coeffBitWidth +
      d2u p.coeffBitWidth (p.coeffBitWidth-1) (genVal "-sin" 0 stage theta)⟩
  else
    ⟨{w:=2*p.coeffBitWidth},cosinRunQuarterSharedLookup quarter false theta * 2^p.coeffBitWidth +
      cosinRunQuarterSharedLookup quarter true theta⟩

/-- Once the actual source pipeline is full, it uses the delayed source address
and the exact lookup for the branch selected by the generated table. -/
theorem coeffGenStageDefaultValue_after (p : CoeffGenP) (stage : ℕ)
    (hs : 3 ≤ stage) (hf : stage ≤ p.FFTSize) (rst en : ℕ → Bool) (t : ℕ)
    (ht : coeffGenStageLatency p stage≤t) :
    coeffGenStageDefaultValue p stage rst en t =
      coeffGenStageDefaultLookup p stage (coeffGenStageAddress p stage rst en (t-coeffGenStageLatency p stage)) := by
  by_cases hlo : stage≤4
  · simpa [coeffGenStageDefaultValue,coeffGenStageDefaultLookup,hlo] using
      coeffGenStageSharedCanonicalValue_after p stage true rst en t ht
  · by_cases hmid : stage≤10
    · have hn11 : stage≠11 := by omega
      simpa [coeffGenStageDefaultValue,coeffGenStageDefaultLookup,hlo,hmid,hn11] using
        coeffGenStagePackedCanonicalValue_after p stage hs hf false rst en t ht
    · by_cases hend : stage=11
      · simpa [coeffGenStageDefaultValue,coeffGenStageDefaultLookup,hlo,hmid,hend] using
          coeffGenStageSharedCanonicalValue_after p stage false rst en t ht
      · simpa [coeffGenStageDefaultValue,coeffGenStageDefaultLookup,hlo,hmid,hend] using
          coeffGenStageQuarterCanonicalValue_after p stage false rst en t ht

/-- Each physical complex coefficient is an unsigned packed pair of fitted words. -/
theorem coeffGenStageDefaultValue_ty (p : CoeffGenP) (stage : ℕ) (rst en : ℕ → Bool) (t : ℕ) :
    (coeffGenStageDefaultValue p stage rst en t).ty = {w:=2*p.coeffBitWidth} := by
  unfold coeffGenStageDefaultValue
  split_ifs <;> rfl

theorem coeffGenStageDefaultValue_bits_lt (p : CoeffGenP) (stage : ℕ) (rst en : ℕ → Bool) (t : ℕ) :
    (coeffGenStageDefaultValue p stage rst en t).bits < 2^(2*p.coeffBitWidth) := by
  have hshared (dist : Bool) :
      (coeffGenStageSharedCanonicalValue p stage dist rst en t).bits < 2^(2*p.coeffBitWidth) := by
    let child := coeffGenStageSharedCosinP p stage (if dist then "distributed RAM" else "BRAM")
    let theta := coeffGenStageAddress p stage rst en
    have hr : cosinRunSharedData child false theta t < 2^p.coeffBitWidth := by
      simpa [child,coeffGenStageSharedCosinP] using cosinRunSharedData_fitted child false theta t
    have hi : cosinRunSharedData child true theta t < 2^p.coeffBitWidth := by
      simpa [child,coeffGenStageSharedCosinP] using cosinRunSharedData_fitted child true theta t
    simpa [coeffGenStageSharedCanonicalValue,child,theta,Casper.ComplexBits.packed] using
      Casper.ComplexBits.packed_lt p.coeffBitWidth _ _ hr hi
  have hpacked : (coeffGenStagePackedCanonicalValue p stage false rst en t).bits < 2^(2*p.coeffBitWidth) := by
    let child := coeffGenStagePackedCosinP p stage "BRAM"
    let theta := coeffGenStageAddress p stage rst en
    have hr : cosinRunPackedHalfData child theta 0 t < 2^p.coeffBitWidth := by
      simpa [child,coeffGenStagePackedCosinP,coeffGenStageSharedCosinP] using cosinRunPackedHalfData_fitted child theta 0 t
    have hi : cosinRunPackedHalfData child theta 1 t < 2^p.coeffBitWidth := by
      simpa [child,coeffGenStagePackedCosinP,coeffGenStageSharedCosinP] using cosinRunPackedHalfData_fitted child theta 1 t
    simpa [coeffGenStagePackedCanonicalValue,child,theta,Casper.ComplexBits.packed] using
      Casper.ComplexBits.packed_lt p.coeffBitWidth _ _ hr hi
  have hquarter : (coeffGenStageQuarterCanonicalValue p stage false rst en t).bits < 2^(2*p.coeffBitWidth) := by
    let child := coeffGenStageQuarterCosinP p stage "BRAM"
    let theta := coeffGenStageAddress p stage rst en
    have hr : cosinRunQuarterSharedData child false theta t < 2^p.coeffBitWidth := by
      simpa [child,coeffGenStageQuarterCosinP] using cosinRunQuarterSharedData_fitted child false theta t
    have hi : cosinRunQuarterSharedData child true theta t < 2^p.coeffBitWidth := by
      simpa [child,coeffGenStageQuarterCosinP] using cosinRunQuarterSharedData_fitted child true theta t
    simpa [coeffGenStageQuarterCanonicalValue,child,theta,Casper.ComplexBits.packed] using
      Casper.ComplexBits.packed_lt p.coeffBitWidth _ _ hr hi
  unfold coeffGenStageDefaultValue
  split_ifs
  · exact hshared true
  · exact hpacked
  · exact hshared false
  · exact hquarter

/-- Settled physical coefficient output of the original generated stock stage. -/
theorem coeffGenStage_default_sem_after (p : CoeffGenP) (stage : ℕ)
    (hs : 3 ≤ stage) (hf : stage ≤ p.FFTSize)
    (hwidth : p.coeffBitWidth=18) (hlimit : p.coeffsBitLimit=8)
    (hshare : p.coeffSharing=true) (hdec : p.coeffDecimation=true)
    (ins : Array CGTableStream) (T : ℕ) (controls : CoeffGenStageControls p ins T) (fuel t : ℕ)
    (ht : t≤T) (hl : coeffGenStageLatency p stage≤t) :
    ((Netlist.sem fuel (coeffGen (coeffGenStageParams p stage) none) ins T)[0]?.bind (·[t]?)).getD none =
      some (coeffGenStageDefaultLookup p stage
        (coeffGenStageAddress p stage controls.rst controls.en (t-coeffGenStageLatency p stage))) := by
  rw [coeffGenStage_default_sem_value p stage hs hf hwidth hlimit hshare hdec ins T controls fuel t ht,
    coeffGenStageDefaultValue_after p stage hs hf controls.rst controls.en t hl]

end Casper.Blocks
