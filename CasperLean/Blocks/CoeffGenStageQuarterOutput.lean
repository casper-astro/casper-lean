/- Generated FFT-stage coefficients from the actual unpacked quarter-cycle source RAM. -/
import CasperLean.Blocks.CoeffGenStageQuarterSource
import CasperLean.Blocks.CoeffGenStageQuarterValues
import CasperLean.Blocks.CoeffGenStageSharedOutput

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Exact source RAM and saturated reflected address, driven by the actual stage counter. -/
def coeffGenStageQuarterCanonicalValue (p : CoeffGenP) (stage : ℕ) (dist : Bool)
    (rst en : ℕ → Bool) (t : ℕ) : TV :=
  let child := coeffGenStageQuarterCosinP p stage (if dist then "distributed RAM" else "BRAM")
  let theta := coeffGenStageAddress p stage rst en
  ⟨{w:=2*p.coeffBitWidth},cosinRunQuarterSharedData child false theta t * 2^p.coeffBitWidth +
    cosinRunQuarterSharedData child true theta t⟩

/-- The original generated stage chooses quarter storage under the stated source volume bounds. -/
theorem coeffGenStage_quarter_sem_reachable (p : CoeffGenP) (stage : ℕ)
    (hs : 3 ≤ stage) (hf : stage ≤ p.FFTSize)
    (hshare : p.coeffSharing=true) (hdec : p.coeffDecimation=true) (hlong : 6 < stage-1)
    (hlarge : (2:ℚ)^p.coeffsBitLimit < (((2^(stage-1):ℕ):ℚ)*p.coeffBitWidth)/2)
    (hbig : (2^9*36 : ℚ) ≤ (((2^(stage-1):ℕ):ℚ)*p.coeffBitWidth)/2)
    (ins : Array CGTableStream) (T : ℕ) (controls : CoeffGenStageControls p ins T) (fuel t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (coeffGen (coeffGenStageParams p stage) none) ins T)[0]?.bind (·[t]?)).getD none =
      some (coeffGenStageQuarterCanonicalValue p stage false controls.rst controls.en t) := by
  obtain ⟨plan,hp,hstore,hpack,hbram⟩ :=
    coeffGenStage_quarter_plan_exists p stage (by omega) hf hshare hdec hlong hlarge hbig
  have h := coeffGenStage_quarter_sem_value p stage hs hf plan hp false
    (by simpa using hbram) hpack hstore ins T controls fuel t ht
  have htheta : coeffGenStageTheta p stage plan controls.rst controls.en =
      coeffGenStageAddress p stage controls.rst controls.en := by
    funext s
    exact coeffGenStage_theta_eq p stage (by omega) hf plan hp controls.rst controls.en s
  simpa [coeffGenStageQuarterValue,coeffGenStageQuarterCanonicalValue,htheta] using h

/-- Settled coefficients retain actual source sine-ROM words, saturating reflection,
and sign inversion, with no idealized trigonometric identity. -/
theorem coeffGenStageQuarterCanonicalValue_after (p : CoeffGenP) (stage : ℕ) (dist : Bool)
    (rst en : ℕ → Bool) (t : ℕ) (ht : coeffGenStageLatency p stage≤t) :
    coeffGenStageQuarterCanonicalValue p stage dist rst en t =
      ⟨{w:=2*p.coeffBitWidth},
        cosinRunQuarterSharedLookup (coeffGenStageQuarterCosinP p stage (if dist then "distributed RAM" else "BRAM")) false
          (coeffGenStageAddress p stage rst en (t-coeffGenStageLatency p stage)) * 2^p.coeffBitWidth +
        cosinRunQuarterSharedLookup (coeffGenStageQuarterCosinP p stage (if dist then "distributed RAM" else "BRAM")) true
          (coeffGenStageAddress p stage rst en (t-coeffGenStageLatency p stage))⟩ := by
  let child := coeffGenStageQuarterCosinP p stage (if dist then "distributed RAM" else "BRAM")
  have hc : cosinLatency child = coeffGenStageLatency p stage := by
    simp [child,coeffGenStageLatency,cosinLatency,coeffGenStageQuarterCosinP,coeffGenStageSharedCosinP]
  have h0 := cosinRunQuarterSharedData_after child false (coeffGenStageAddress p stage rst en) t (by omega)
  have h1 := cosinRunQuarterSharedData_after child true (coeffGenStageAddress p stage rst en) t (by omega)
  rw [hc] at h0 h1
  simp [coeffGenStageQuarterCanonicalValue,child,h0,h1]

/-- Actual quarter RAM startup, before address-pipeline fill begins returning entry zero. -/
theorem coeffGenStageQuarterCanonicalValue_startup (p : CoeffGenP) (stage : ℕ) (dist : Bool)
    (rst en : ℕ → Bool) (t : ℕ) (ht : t<p.bramLatency+1) :
    coeffGenStageQuarterCanonicalValue p stage dist rst en t = ⟨{w:=2*p.coeffBitWidth},0⟩ := by
  let child := coeffGenStageQuarterCosinP p stage (if dist then "distributed RAM" else "BRAM")
  have h0 := cosinRunQuarterSharedData_startup child false (coeffGenStageAddress p stage rst en) t
    (by simpa [child,coeffGenStageQuarterCosinP] using ht)
  have h1 := cosinRunQuarterSharedData_startup child true (coeffGenStageAddress p stage rst en) t
    (by simpa [child,coeffGenStageQuarterCosinP] using ht)
  simp [coeffGenStageQuarterCanonicalValue,child,h0,h1]

/-- Stock 18-bit shared and decimated stage tables use this quarter branch from stage twelve onward. -/
theorem coeffGenStage_quarter_sem_defaults (p : CoeffGenP) (stage : ℕ)
    (hs : 12 ≤ stage) (hf : stage ≤ p.FFTSize)
    (hwidth : p.coeffBitWidth=18) (hlimit : p.coeffsBitLimit=8)
    (hshare : p.coeffSharing=true) (hdec : p.coeffDecimation=true)
    (ins : Array CGTableStream) (T : ℕ) (controls : CoeffGenStageControls p ins T) (fuel t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (coeffGen (coeffGenStageParams p stage) none) ins T)[0]?.bind (·[t]?)).getD none =
      some (coeffGenStageQuarterCanonicalValue p stage false controls.rst controls.en t) := by
  have hlo : 2048 ≤ (2:ℕ)^(stage-1) := by
    have h := Nat.pow_le_pow_right (n:=2) (by omega) (show 11 ≤ stage-1 by omega)
    norm_num at h
    exact h
  have hlo' : (2048:ℚ) ≤ ((2^(stage-1):ℕ):ℚ) := by exact_mod_cast hlo
  have hlarge : (2:ℚ)^p.coeffsBitLimit < (((2^(stage-1):ℕ):ℚ)*p.coeffBitWidth)/2 := by
    push_cast at hlo'
    rw [hwidth,hlimit]
    norm_num
    nlinarith
  have hbig : (2^9*36 : ℚ) ≤ (((2^(stage-1):ℕ):ℚ)*p.coeffBitWidth)/2 := by
    push_cast at hlo'
    rw [hwidth]
    norm_num
    nlinarith
  exact coeffGenStage_quarter_sem_reachable p stage (by omega) hf hshare hdec (by omega)
    hlarge hbig ins T controls fuel t ht

/-- Initial zero period for the generated quarter table. -/
theorem coeffGenStage_quarter_sem_startup (p : CoeffGenP) (stage : ℕ)
    (hs : 3 ≤ stage) (hf : stage ≤ p.FFTSize)
    (hshare : p.coeffSharing=true) (hdec : p.coeffDecimation=true) (hlong : 6 < stage-1)
    (hlarge : (2:ℚ)^p.coeffsBitLimit < (((2^(stage-1):ℕ):ℚ)*p.coeffBitWidth)/2)
    (hbig : (2^9*36 : ℚ) ≤ (((2^(stage-1):ℕ):ℚ)*p.coeffBitWidth)/2)
    (ins : Array CGTableStream) (T : ℕ) (controls : CoeffGenStageControls p ins T) (fuel t : ℕ)
    (ht : t≤T) (hstart : t<p.bramLatency+1) :
    ((Netlist.sem fuel (coeffGen (coeffGenStageParams p stage) none) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=2*p.coeffBitWidth},0⟩ := by
  rw [coeffGenStage_quarter_sem_reachable p stage hs hf hshare hdec hlong hlarge hbig ins T controls fuel t ht,
    coeffGenStageQuarterCanonicalValue_startup p stage false controls.rst controls.en t hstart]

end Casper.Blocks
