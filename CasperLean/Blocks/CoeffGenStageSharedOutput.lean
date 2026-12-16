/- End-to-end generated FFT-stage coefficient table for reachable shared half-cycle RAM. -/
import CasperLean.Blocks.CoeffGenStageSharedSource
import CasperLean.Blocks.CoeffGenStageSharedValues
import CasperLean.Core.ComplexBits

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The source's counter, period-holding slice, and bit reversal, independent of the plan witness. -/
def coeffGenStageAddress (p : CoeffGenP) (stage : ℕ) (rst en : ℕ → Bool) (t : ℕ) : ℕ :=
  (cgBitRev (stage-1)
    ((twiddleStageTwoPhase (stage-1+(p.FFTSize-stage)) p.async rst en t /
      2^(p.FFTSize-stage) % 2^(stage-1) : ℕ) : ℤ)).toNat

/-- Any computed stage plan yields exactly that canonical physical address. -/
theorem coeffGenStage_theta_eq (p : CoeffGenP) (stage : ℕ) (hs : 2 ≤ stage) (hf : stage ≤ p.FFTSize)
    (plan : CoeffGenTablePlan) (hp : coeffGenTablePlan (coeffGenStageParams p stage)=.ok plan)
    (rst en : ℕ → Bool) (t : ℕ) :
    coeffGenStageTheta p stage plan rst en t = coeffGenStageAddress p stage rst en t := by
  obtain ⟨ho,hb⟩ := coeffGenStage_plan_indices p stage hs hf plan hp
  simp [coeffGenStageTheta,cgtAddressIndex,cgtTableIndex,coeffGenStageAddress,
    coeffGenStageContext,coeffGenStageParams,ho,hb]

/-- Exact machine-generated RAM words after the source address and sign pipelines. -/
def coeffGenStageSharedCanonicalValue (p : CoeffGenP) (stage : ℕ) (dist : Bool)
    (rst en : ℕ → Bool) (t : ℕ) : TV :=
  let child := coeffGenStageSharedCosinP p stage (if dist then "distributed RAM" else "BRAM")
  let theta := coeffGenStageAddress p stage rst en
  ⟨{w:=2*p.coeffBitWidth},cosinRunSharedData child false theta t * 2^p.coeffBitWidth +
    cosinRunSharedData child true theta t⟩

/-- A reachable, actual generated shared-RAM stage, with no plan or library oracle hypothesis.
The storage inequalities are exactly sufficient for the source to select distributed store-one RAM. -/
theorem coeffGenStage_shared_sem_reachable (p : CoeffGenP) (stage : ℕ)
    (hs : 3 ≤ stage) (hf : stage ≤ p.FFTSize)
    (hshare : p.coeffSharing=true) (hshort : stage-1 ≤ 6)
    (hvol : ((2^(stage-1):ℕ):ℚ)*p.coeffBitWidth ≤ (2:ℚ)^p.coeffsBitLimit)
    (ins : Array CGTableStream) (T : ℕ) (controls : CoeffGenStageControls p ins T) (fuel t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (coeffGen (coeffGenStageParams p stage) none) ins T)[0]?.bind (·[t]?)).getD none =
      some (coeffGenStageSharedCanonicalValue p stage true controls.rst controls.en t) := by
  obtain ⟨plan,hp,hstore,hpack,hbram⟩ := coeffGenStage_shared_plan_exists p stage (by omega) hf hshare hshort hvol
  have h := coeffGenStage_shared_sem_value p stage hs hf plan hp true
    (by simpa using hbram) hpack hstore ins T controls fuel t ht
  have htheta : coeffGenStageTheta p stage plan controls.rst controls.en =
      coeffGenStageAddress p stage controls.rst controls.en := by
    funext s
    exact coeffGenStage_theta_eq p stage (by omega) hf plan hp controls.rst controls.en s
  simpa [coeffGenStageSharedValue,coeffGenStageSharedCanonicalValue,htheta] using h

/-- Original cosin latency, including both source mux stages. -/
def coeffGenStageLatency (p : CoeffGenP) (stage : ℕ) : ℕ :=
  cosinLatency (coeffGenStageSharedCosinP p stage "distributed RAM")

@[simp] theorem coeffGenStageLatency_eq (p : CoeffGenP) (stage : ℕ) :
    coeffGenStageLatency p stage = p.addLatency+p.convLatency+p.bramLatency+2 := by
  simp [coeffGenStageLatency,cosinLatency,coeffGenStageSharedCosinP]
  omega

/-- No false total-latency startup claim: the source begins reading entry zero after RAM fill. -/
theorem coeffGenStageSharedCanonicalValue_startup (p : CoeffGenP) (stage : ℕ) (dist : Bool)
    (rst en : ℕ → Bool) (t : ℕ) (ht : t<p.bramLatency+1) :
    coeffGenStageSharedCanonicalValue p stage dist rst en t = ⟨{w:=2*p.coeffBitWidth},0⟩ := by
  let child := coeffGenStageSharedCosinP p stage (if dist then "distributed RAM" else "BRAM")
  have h0 := cosinRunSharedData_startup child false (coeffGenStageAddress p stage rst en) t
    (by simpa [child,coeffGenStageSharedCosinP] using ht)
  have h1 := cosinRunSharedData_startup child true (coeffGenStageAddress p stage rst en) t
    (by simpa [child,coeffGenStageSharedCosinP] using ht)
  simp [coeffGenStageSharedCanonicalValue,child,h0,h1]

/-- After full latency, the exact shared RAM lookup and saturating sign selection use the
actual earlier source address; no ideal trigonometric identity is assumed. -/
theorem coeffGenStageSharedCanonicalValue_after (p : CoeffGenP) (stage : ℕ) (dist : Bool)
    (rst en : ℕ → Bool) (t : ℕ) (ht : coeffGenStageLatency p stage≤t) :
    coeffGenStageSharedCanonicalValue p stage dist rst en t =
      ⟨{w:=2*p.coeffBitWidth},
        cosinRunSharedLookup (coeffGenStageSharedCosinP p stage (if dist then "distributed RAM" else "BRAM")) false
          (coeffGenStageAddress p stage rst en (t-coeffGenStageLatency p stage)) * 2^p.coeffBitWidth +
        cosinRunSharedLookup (coeffGenStageSharedCosinP p stage (if dist then "distributed RAM" else "BRAM")) true
          (coeffGenStageAddress p stage rst en (t-coeffGenStageLatency p stage))⟩ := by
  let child := coeffGenStageSharedCosinP p stage (if dist then "distributed RAM" else "BRAM")
  have hc : cosinLatency child = coeffGenStageLatency p stage := by
    simp [child,coeffGenStageLatency,cosinLatency,coeffGenStageSharedCosinP]
  have h0 := cosinRunSharedData_after child false (coeffGenStageAddress p stage rst en) t (by omega)
  have h1 := cosinRunSharedData_after child true (coeffGenStageAddress p stage rst en) t (by omega)
  rw [hc] at h0 h1
  simp [coeffGenStageSharedCanonicalValue,child,h0,h1]


/-- Default 18-bit shared tables at stages three and four meet the source RAM threshold. -/
theorem coeffGenStage_shared_sem_defaults (p : CoeffGenP) (stage : ℕ)
    (hs : 3 ≤ stage) (hu : stage ≤ 4) (hf : stage ≤ p.FFTSize)
    (hwidth : p.coeffBitWidth=18) (hlimit : p.coeffsBitLimit=8) (hshare : p.coeffSharing=true)
    (ins : Array CGTableStream) (T : ℕ) (controls : CoeffGenStageControls p ins T) (fuel t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (coeffGen (coeffGenStageParams p stage) none) ins T)[0]?.bind (·[t]?)).getD none =
      some (coeffGenStageSharedCanonicalValue p stage true controls.rst controls.en t) := by
  have hpow : (2:ℕ)^(stage-1) ≤ 8 := by
    have h := Nat.pow_le_pow_right (n:=2) (by omega) (show stage-1≤3 by omega)
    norm_num at h
    exact h
  have hrat : ((2^(stage-1):ℕ):ℚ) ≤ 8 := by exact_mod_cast hpow
  have hvol : ((2^(stage-1):ℕ):ℚ)*p.coeffBitWidth ≤ (2:ℚ)^p.coeffsBitLimit := by
    push_cast at hrat
    rw [hwidth,hlimit]
    norm_num
    nlinarith
  exact coeffGenStage_shared_sem_reachable p stage hs hf hshare (by omega) hvol ins T controls fuel t ht

/-- Initial zero period for the original generated reachable shared table. -/
theorem coeffGenStage_shared_sem_startup (p : CoeffGenP) (stage : ℕ)
    (hs : 3 ≤ stage) (hf : stage ≤ p.FFTSize)
    (hshare : p.coeffSharing=true) (hshort : stage-1 ≤ 6)
    (hvol : ((2^(stage-1):ℕ):ℚ)*p.coeffBitWidth ≤ (2:ℚ)^p.coeffsBitLimit)
    (ins : Array CGTableStream) (T : ℕ) (controls : CoeffGenStageControls p ins T) (fuel t : ℕ)
    (ht : t≤T) (hstart : t<p.bramLatency+1) :
    ((Netlist.sem fuel (coeffGen (coeffGenStageParams p stage) none) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=2*p.coeffBitWidth},0⟩ := by
  rw [coeffGenStage_shared_sem_reachable p stage hs hf hshare hshort hvol ins T controls fuel t ht,
    coeffGenStageSharedCanonicalValue_startup p stage true controls.rst controls.en t hstart]

end Casper.Blocks
