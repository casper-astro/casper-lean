/- End-to-end generated FFT-stage coefficient table for reachable packed half-cycle ROM. -/
import CasperLean.Blocks.CoeffGenStagePackedSource
import CasperLean.Blocks.CoeffGenStagePackedValues
import CasperLean.Blocks.CoeffGenStageSharedOutput

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Exact machine-generated packed ROM words after source address and control pipelines. -/
def coeffGenStagePackedCanonicalValue (p : CoeffGenP) (stage : ℕ) (dist : Bool)
    (rst en : ℕ → Bool) (t : ℕ) : TV :=
  let child := coeffGenStagePackedCosinP p stage (if dist then "distributed RAM" else "BRAM")
  let theta := coeffGenStageAddress p stage rst en
  ⟨{w:=2*p.coeffBitWidth},cosinRunPackedHalfData child theta 0 t * 2^p.coeffBitWidth +
    cosinRunPackedHalfData child theta 1 t⟩

/-- Actual generated stage, source-proved to choose the repacked BRAM branch.
No plan or child semantics is assumed. -/
theorem coeffGenStage_packed_sem_reachable (p : CoeffGenP) (stage : ℕ)
    (hs : 3 ≤ stage) (hf : stage ≤ p.FFTSize)
    (hshare : p.coeffSharing=true) (hshort : stage-1 ≤ 6)
    (hlarge : (2:ℚ)^p.coeffsBitLimit < ((2^(stage-1):ℕ):ℚ)*p.coeffBitWidth)
    (hsmallvolume : ((2^(stage-1):ℕ):ℚ)*p.coeffBitWidth ≤ (2^9*36 : ℚ)/2)
    (hcan : p.coeffBitWidth*2 ≤ 36)
    (ins : Array CGTableStream) (T : ℕ) (controls : CoeffGenStageControls p ins T) (fuel t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (coeffGen (coeffGenStageParams p stage) none) ins T)[0]?.bind (·[t]?)).getD none =
      some (coeffGenStagePackedCanonicalValue p stage false controls.rst controls.en t) := by
  obtain ⟨plan,hp,hstore,hpack,hbram⟩ :=
    coeffGenStage_packed_plan_exists p stage (by omega) hf hshare hshort hlarge hsmallvolume hcan
  have h := coeffGenStage_packed_sem_value p stage hs hf plan hp false
    (by simpa using hbram) hpack hstore ins T controls fuel t ht
  have htheta : coeffGenStageTheta p stage plan controls.rst controls.en =
      coeffGenStageAddress p stage controls.rst controls.en := by
    funext s
    exact coeffGenStage_theta_eq p stage (by omega) hf plan hp controls.rst controls.en s
  simpa [coeffGenStagePackedValue,coeffGenStagePackedCanonicalValue,htheta] using h

/-- The source-computed bit-reversed address always fits its declared stage width. -/
theorem coeffGenStageAddress_fits (p : CoeffGenP) (stage : ℕ) (hs : 2 ≤ stage) (hf : stage ≤ p.FFTSize)
    (rst en : ℕ → Bool) (t : ℕ) : coeffGenStageAddress p stage rst en t<2^(stage-1) := by
  obtain ⟨plan,hp,_⟩ := coeffGenStage_plan p stage hs hf
  rw [← coeffGenStage_theta_eq p stage hs hf plan hp rst en t]
  exact coeffGenStage_theta_fits p stage hs hf plan hp rst en t

/-- After the real source latency, fitted addresses select the exact original ROM values. -/
theorem coeffGenStagePackedCanonicalValue_after (p : CoeffGenP) (stage : ℕ) (hs : 3 ≤ stage)
    (hf : stage ≤ p.FFTSize) (dist : Bool) (rst en : ℕ → Bool) (t : ℕ) (ht : coeffGenStageLatency p stage≤t) :
    coeffGenStagePackedCanonicalValue p stage dist rst en t =
      ⟨{w:=2*p.coeffBitWidth},
        d2u p.coeffBitWidth (p.coeffBitWidth-1)
          (genVal "cos" 0 stage (coeffGenStageAddress p stage rst en (t-coeffGenStageLatency p stage))) * 2^p.coeffBitWidth +
        d2u p.coeffBitWidth (p.coeffBitWidth-1)
          (genVal "-sin" 0 stage (coeffGenStageAddress p stage rst en (t-coeffGenStageLatency p stage)))⟩ := by
  let child := coeffGenStagePackedCosinP p stage (if dist then "distributed RAM" else "BRAM")
  have hc : cosinLatency child = coeffGenStageLatency p stage := by
    simp [child,coeffGenStageLatency,cosinLatency,coeffGenStagePackedCosinP,coeffGenStageSharedCosinP]
  have hb : 2≤child.tableBits := by simp [child,coeffGenStagePackedCosinP]; omega
  have hfit : coeffGenStageAddress p stage rst en (t-coeffGenStageLatency p stage)<2^child.tableBits := by
    simpa [child,coeffGenStagePackedCosinP] using coeffGenStageAddress_fits p stage (by omega) hf rst en _
  have h0 := cosinRunPackedHalfData_after child 0 (coeffGenStageAddress p stage rst en) t (by omega)
  have h1 := cosinRunPackedHalfData_after child 1 (coeffGenStageAddress p stage rst en) t (by omega)
  rw [hc] at h0 h1
  rw [cosinRunPackedHalfLookup_fitted child hb 0 _ (by omega) hfit] at h0
  rw [cosinRunPackedHalfLookup_fitted child hb 1 _ (by omega) hfit] at h1
  have hs' : stage-1+1=stage := by omega
  change cosinRunPackedHalfData child (coeffGenStageAddress p stage rst en) 0 t =
    d2u p.coeffBitWidth (p.coeffBitWidth-1)
      (genVal "cos" 0 (stage-1+1) (coeffGenStageAddress p stage rst en (t-coeffGenStageLatency p stage))) at h0
  change cosinRunPackedHalfData child (coeffGenStageAddress p stage rst en) 1 t =
    d2u p.coeffBitWidth (p.coeffBitWidth-1)
      (genVal "-sin" 0 (stage-1+1) (coeffGenStageAddress p stage rst en (t-coeffGenStageLatency p stage))) at h1
  rw [hs'] at h0 h1
  unfold coeffGenStagePackedCanonicalValue
  change (⟨{w:=2*p.coeffBitWidth},
    cosinRunPackedHalfData child (coeffGenStageAddress p stage rst en) 0 t * 2^p.coeffBitWidth +
    cosinRunPackedHalfData child (coeffGenStageAddress p stage rst en) 1 t⟩ : TV) = _
  rw [h0,h1]

/-- Initial zero period of the real packed table; entry zero follows while address stages fill. -/
theorem coeffGenStagePackedCanonicalValue_startup (p : CoeffGenP) (stage : ℕ) (dist : Bool)
    (rst en : ℕ → Bool) (t : ℕ) (ht : t<p.bramLatency+1) :
    coeffGenStagePackedCanonicalValue p stage dist rst en t = ⟨{w:=2*p.coeffBitWidth},0⟩ := by
  let child := coeffGenStagePackedCosinP p stage (if dist then "distributed RAM" else "BRAM")
  have h0 := cosinRunPackedHalfData_startup child 0 (coeffGenStageAddress p stage rst en) t
    (by simpa [child,coeffGenStagePackedCosinP] using ht)
  have h1 := cosinRunPackedHalfData_startup child 1 (coeffGenStageAddress p stage rst en) t
    (by simpa [child,coeffGenStagePackedCosinP] using ht)
  simp [coeffGenStagePackedCanonicalValue,child,h0,h1]


/-- Default 18-bit tables in stages five through seven meet the source repack rules. -/
theorem coeffGenStage_packed_sem_defaults (p : CoeffGenP) (stage : ℕ)
    (hs : 5 ≤ stage) (hu : stage ≤ 7) (hf : stage ≤ p.FFTSize)
    (hwidth : p.coeffBitWidth=18) (hlimit : p.coeffsBitLimit=8) (hshare : p.coeffSharing=true)
    (ins : Array CGTableStream) (T : ℕ) (controls : CoeffGenStageControls p ins T) (fuel t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (coeffGen (coeffGenStageParams p stage) none) ins T)[0]?.bind (·[t]?)).getD none =
      some (coeffGenStagePackedCanonicalValue p stage false controls.rst controls.en t) := by
  have hlo : 16 ≤ (2:ℕ)^(stage-1) := by
    have h := Nat.pow_le_pow_right (n:=2) (by omega) (show 4 ≤ stage-1 by omega)
    norm_num at h
    exact h
  have hhi : (2:ℕ)^(stage-1) ≤ 64 := by
    have h := Nat.pow_le_pow_right (n:=2) (by omega) (show stage-1≤6 by omega)
    norm_num at h
    exact h
  have hlo' : (16:ℚ) ≤ ((2^(stage-1):ℕ):ℚ) := by exact_mod_cast hlo
  have hhi' : ((2^(stage-1):ℕ):ℚ) ≤ 64 := by exact_mod_cast hhi
  have hlarge : (2:ℚ)^p.coeffsBitLimit < ((2^(stage-1):ℕ):ℚ)*p.coeffBitWidth := by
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
  exact coeffGenStage_packed_sem_reachable p stage (by omega) hf hshare (by omega) hlarge hsmall hcan
    ins T controls fuel t ht

/-- Initial zero period for the original reachable packed table. -/
theorem coeffGenStage_packed_sem_startup (p : CoeffGenP) (stage : ℕ)
    (hs : 3 ≤ stage) (hf : stage ≤ p.FFTSize)
    (hshare : p.coeffSharing=true) (hshort : stage-1 ≤ 6)
    (hlarge : (2:ℚ)^p.coeffsBitLimit < ((2^(stage-1):ℕ):ℚ)*p.coeffBitWidth)
    (hsmall : ((2^(stage-1):ℕ):ℚ)*p.coeffBitWidth ≤ (2^9*36 : ℚ)/2)
    (hcan : p.coeffBitWidth*2 ≤ 36)
    (ins : Array CGTableStream) (T : ℕ) (controls : CoeffGenStageControls p ins T) (fuel t : ℕ)
    (ht : t≤T) (hstart : t<p.bramLatency+1) :
    ((Netlist.sem fuel (coeffGen (coeffGenStageParams p stage) none) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=2*p.coeffBitWidth},0⟩ := by
  rw [coeffGenStage_packed_sem_reachable p stage hs hf hshare hshort hlarge hsmall hcan ins T controls fuel t ht,
    coeffGenStagePackedCanonicalValue_startup p stage false controls.rst controls.en t hstart]

end Casper.Blocks
