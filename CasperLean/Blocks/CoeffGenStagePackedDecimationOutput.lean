/- Actual FFT-stage coefficient values after source decimation and BRAM repacking. -/
import CasperLean.Blocks.CoeffGenStagePackedDecimation
import CasperLean.Blocks.CoeffGenStagePackedOutput

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The generated table takes the actual quarter-store to repacked half-store path. -/
theorem coeffGenStage_packed_long_sem_reachable (p : CoeffGenP) (stage : ℕ)
    (hs : 3 ≤ stage) (hf : stage ≤ p.FFTSize)
    (hshare : p.coeffSharing=true) (hdec : p.coeffDecimation=true)
    (hlong : 6 < stage-1)
    (hlarge : (2:ℚ)^p.coeffsBitLimit < (((2^(stage-1):ℕ):ℚ)*p.coeffBitWidth)/2)
    (hsmallvolume : ((2^(stage-1):ℕ):ℚ)*p.coeffBitWidth ≤ (2^9*36 : ℚ)/2)
    (hcan : p.coeffBitWidth*2 ≤ 36)
    (ins : Array CGTableStream) (T : ℕ) (controls : CoeffGenStageControls p ins T) (fuel t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (coeffGen (coeffGenStageParams p stage) none) ins T)[0]?.bind (·[t]?)).getD none =
      some (coeffGenStagePackedCanonicalValue p stage false controls.rst controls.en t) := by
  obtain ⟨plan,hp,hstore,hpack,hbram⟩ :=
    coeffGenStage_packed_long_plan_exists p stage (by omega) hf hshare hdec hlong hlarge hsmallvolume hcan
  have h := coeffGenStage_packed_sem_value p stage hs hf plan hp false
    (by simpa using hbram) hpack hstore ins T controls fuel t ht
  have htheta : coeffGenStageTheta p stage plan controls.rst controls.en =
      coeffGenStageAddress p stage controls.rst controls.en := by
    funext s
    exact coeffGenStage_theta_eq p stage (by omega) hf plan hp controls.rst controls.en s
  simpa [coeffGenStagePackedValue,coeffGenStagePackedCanonicalValue,htheta] using h

/-- At the stock coefficient width and bit limit, decimating stages eight through ten
repack to the actual packed half-cycle BRAM implementation. -/
theorem coeffGenStage_packed_long_sem_defaults (p : CoeffGenP) (stage : ℕ)
    (hs : 8 ≤ stage) (hu : stage ≤ 10) (hf : stage ≤ p.FFTSize)
    (hwidth : p.coeffBitWidth=18) (hlimit : p.coeffsBitLimit=8)
    (hshare : p.coeffSharing=true) (hdec : p.coeffDecimation=true)
    (ins : Array CGTableStream) (T : ℕ) (controls : CoeffGenStageControls p ins T) (fuel t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (coeffGen (coeffGenStageParams p stage) none) ins T)[0]?.bind (·[t]?)).getD none =
      some (coeffGenStagePackedCanonicalValue p stage false controls.rst controls.en t) := by
  have hlo : 128 ≤ (2:ℕ)^(stage-1) := by
    have h := Nat.pow_le_pow_right (n:=2) (by omega) (show 7 ≤ stage-1 by omega)
    norm_num at h
    exact h
  have hhi : (2:ℕ)^(stage-1) ≤ 512 := by
    have h := Nat.pow_le_pow_right (n:=2) (by omega) (show stage-1≤9 by omega)
    norm_num at h
    exact h
  have hlo' : (128:ℚ) ≤ ((2^(stage-1):ℕ):ℚ) := by exact_mod_cast hlo
  have hhi' : ((2^(stage-1):ℕ):ℚ) ≤ 512 := by exact_mod_cast hhi
  have hlarge : (2:ℚ)^p.coeffsBitLimit < (((2^(stage-1):ℕ):ℚ)*p.coeffBitWidth)/2 := by
    push_cast at hlo'
    rw [hwidth,hlimit]
    norm_num
    nlinarith
  have hsmall : ((2^(stage-1):ℕ):ℚ)*p.coeffBitWidth ≤ (2^9*36 : ℚ)/2 := by
    push_cast at hhi'
    rw [hwidth]
    norm_num
    nlinarith
  have hcan : p.coeffBitWidth*2 ≤ 36 := by rw [hwidth]
  exact coeffGenStage_packed_long_sem_reachable p stage (by omega) hf hshare hdec (by omega)
    hlarge hsmall hcan ins T controls fuel t ht

/-- The packed ROM's initial zero interval also applies after source decimation. -/
theorem coeffGenStage_packed_long_sem_startup (p : CoeffGenP) (stage : ℕ)
    (hs : 3 ≤ stage) (hf : stage ≤ p.FFTSize)
    (hshare : p.coeffSharing=true) (hdec : p.coeffDecimation=true)
    (hlong : 6 < stage-1)
    (hlarge : (2:ℚ)^p.coeffsBitLimit < (((2^(stage-1):ℕ):ℚ)*p.coeffBitWidth)/2)
    (hsmall : ((2^(stage-1):ℕ):ℚ)*p.coeffBitWidth ≤ (2^9*36 : ℚ)/2)
    (hcan : p.coeffBitWidth*2 ≤ 36)
    (ins : Array CGTableStream) (T : ℕ) (controls : CoeffGenStageControls p ins T) (fuel t : ℕ)
    (ht : t≤T) (hstart : t<p.bramLatency+1) :
    ((Netlist.sem fuel (coeffGen (coeffGenStageParams p stage) none) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=2*p.coeffBitWidth},0⟩ := by
  rw [coeffGenStage_packed_long_sem_reachable p stage hs hf hshare hdec hlong hlarge hsmall hcan ins T controls fuel t ht,
    coeffGenStagePackedCanonicalValue_startup p stage false controls.rst controls.en t hstart]

end Casper.Blocks
