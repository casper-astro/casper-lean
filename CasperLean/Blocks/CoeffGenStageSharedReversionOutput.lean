/- Coefficients for the source's quarter-to-half store correction without repacking. -/
import CasperLean.Blocks.CoeffGenStageSharedReversion
import CasperLean.Blocks.CoeffGenStageSharedOutput

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The generated decimated table returns to unpacked half-cycle BRAM for the
source volume interval, and computes the exact original RAM/invert value. -/
theorem coeffGenStage_shared_reversion_sem (p : CoeffGenP) (stage : ℕ)
    (hs : 3 ≤ stage) (hf : stage ≤ p.FFTSize)
    (hshare : p.coeffSharing=true) (hdec : p.coeffDecimation=true) (hlong : 6 < stage-1)
    (hlarge : (2:ℚ)^p.coeffsBitLimit < (((2^(stage-1):ℕ):ℚ)*p.coeffBitWidth)/2)
    (hmid : (2^9*36 : ℚ)/2 < ((2^(stage-1):ℕ):ℚ)*p.coeffBitWidth)
    (hmax : ((2^(stage-1):ℕ):ℚ)*p.coeffBitWidth ≤ (2^9*36 : ℚ))
    (ins : Array CGTableStream) (T : ℕ) (controls : CoeffGenStageControls p ins T) (fuel t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (coeffGen (coeffGenStageParams p stage) none) ins T)[0]?.bind (·[t]?)).getD none =
      some (coeffGenStageSharedCanonicalValue p stage false controls.rst controls.en t) := by
  obtain ⟨plan,hp,hstore,hpack,hbram⟩ :=
    coeffGenStage_shared_reversion_plan_exists p stage (by omega) hf hshare hdec hlong hlarge hmid hmax
  have h := coeffGenStage_shared_sem_value p stage hs hf plan hp false
    (by simpa using hbram) hpack hstore ins T controls fuel t ht
  have htheta : coeffGenStageTheta p stage plan controls.rst controls.en =
      coeffGenStageAddress p stage controls.rst controls.en := by
    funext s
    exact coeffGenStage_theta_eq p stage (by omega) hf plan hp controls.rst controls.en s
  simpa [coeffGenStageSharedValue,coeffGenStageSharedCanonicalValue,htheta] using h

/-- With stock 18-bit coefficients and bit limit eight, stage eleven is this
unpacked BRAM case, provided sharing and decimation are enabled. -/
theorem coeffGenStage_shared_reversion_sem_defaults (p : CoeffGenP) (hf : 11 ≤ p.FFTSize)
    (hwidth : p.coeffBitWidth=18) (hlimit : p.coeffsBitLimit=8)
    (hshare : p.coeffSharing=true) (hdec : p.coeffDecimation=true)
    (ins : Array CGTableStream) (T : ℕ) (controls : CoeffGenStageControls p ins T) (fuel t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (coeffGen (coeffGenStageParams p 11) none) ins T)[0]?.bind (·[t]?)).getD none =
      some (coeffGenStageSharedCanonicalValue p 11 false controls.rst controls.en t) := by
  have hlarge : (2:ℚ)^p.coeffsBitLimit < (((2^(11-1):ℕ):ℚ)*p.coeffBitWidth)/2 := by
    rw [hwidth,hlimit]
    norm_num
  have hmid : (2^9*36 : ℚ)/2 < ((2^(11-1):ℕ):ℚ)*p.coeffBitWidth := by
    rw [hwidth]
    norm_num
  have hmax : ((2^(11-1):ℕ):ℚ)*p.coeffBitWidth ≤ (2^9*36 : ℚ) := by
    rw [hwidth]
    norm_num
  exact coeffGenStage_shared_reversion_sem p 11 (by omega) hf hshare hdec (by omega)
    hlarge hmid hmax ins T controls fuel t ht

/-- The real table is initially zero while its BRAM and output register fill. -/
theorem coeffGenStage_shared_reversion_startup (p : CoeffGenP) (stage : ℕ)
    (hs : 3 ≤ stage) (hf : stage ≤ p.FFTSize)
    (hshare : p.coeffSharing=true) (hdec : p.coeffDecimation=true) (hlong : 6 < stage-1)
    (hlarge : (2:ℚ)^p.coeffsBitLimit < (((2^(stage-1):ℕ):ℚ)*p.coeffBitWidth)/2)
    (hmid : (2^9*36 : ℚ)/2 < ((2^(stage-1):ℕ):ℚ)*p.coeffBitWidth)
    (hmax : ((2^(stage-1):ℕ):ℚ)*p.coeffBitWidth ≤ (2^9*36 : ℚ))
    (ins : Array CGTableStream) (T : ℕ) (controls : CoeffGenStageControls p ins T) (fuel t : ℕ)
    (ht : t≤T) (hstart : t<p.bramLatency+1) :
    ((Netlist.sem fuel (coeffGen (coeffGenStageParams p stage) none) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=2*p.coeffBitWidth},0⟩ := by
  rw [coeffGenStage_shared_reversion_sem p stage hs hf hshare hdec hlong hlarge hmid hmax ins T controls fuel t ht,
    coeffGenStageSharedCanonicalValue_startup p stage false controls.rst controls.en t hstart]

end Casper.Blocks
