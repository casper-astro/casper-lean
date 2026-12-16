/- Actual static general-twiddle values at the enclosing butterfly child interface. -/
import CasperLean.Blocks.ButterflyGrowthValues
import CasperLean.Blocks.ButterflyTwiddleInputs
import CasperLean.Blocks.TwiddleGeneralOutput

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def butterflyGeneralStaticTwSem (p : ButterflyP) (k : ℤ) (q : BusConvertQuant) (o : Ovf) :
    Array TGStream → ℕ → Array TGStream :=
  fun ins T => twiddleGeneralRunStreams (twiddleGeneralStaticContext (butterflyTwiddleParams p) k q o) ins T

def butterflyGeneralStaticLatency (p : ButterflyP) : ℕ :=
  p.multLatency + butterflyPassAddL p + p.convLatency

def butterflyGeneralStaticA (p : ButterflyP) (a : ℕ → TV) : ℕ → ℕ :=
  delayed (butterflyGeneralStaticLatency p) 0 (fun t => (a t).bits)

def butterflyGeneralStaticB (p : ButterflyP) (k : ℤ) (q : BusConvertQuant) (o : Ovf)
    (b : ℕ → TV) (t : ℕ) : ℕ :=
  (tgStaticOutput (butterflyTwiddleParams p) k q o b t).bits

/-- Singleton coefficients other than the two special cases select the general source child. -/
theorem butterflyGeneralStatic_type (p : ButterflyP) (k : ℤ)
    (hcoeff : p.coeffs=[k]) (hzero : k≠0) (hone : k≠1) :
    p.twiddleType="twiddle_general" := by
  simp [ButterflyP.twiddleType,hcoeff,hzero,hone]

/-- The source's actual static child binding, including its original multiplier and converter. -/
theorem butterflyGeneralStatic_subSem (p : ButterflyP) (k : ℤ)
    (htype : p.twiddleType="twiddle_general") (hcoeff : p.coeffs=[k])
    (hn : 0<p.nInputs) (hf : 0<p.FFTSize) (hw : 0<p.inputBitWidth)
    (hc : 0<p.coeffBitWidth) (hbp : p.binPtIn≤p.inputBitWidth) (hfan : 0<p.maxFanout)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q)
    (ho : p.overflow=twiddleGeneralOverflowString o) :
    subSem (twiddle p.twiddleType (butterflyTwiddleParams p)) =
      .ok (butterflyGeneralStaticTwSem p k q o) := by
  rw [htype]
  change subSem (twiddleGeneral (butterflyTwiddleParams p) none) = _
  exact twiddleGeneralStatic_subSem (butterflyTwiddleParams p) k hn hf hw hc hbp hfan rfl
    hcoeff q o hq ho none

/-- The three physical butterfly inputs meet the same packer conditions after horizon normalization. -/
theorem butterflyGeneralStatic_input_prefix (p : ButterflyP) (ha : p.async=false)
    (ins : Array TGStream) (T : ℕ) (a b s en : ℕ → TV)
    (H : TwiddleGeneralInputPrefix (butterflyTwiddleParams p) ins T a b s en) :
    TwiddleGeneralInputPrefix (butterflyTwiddleParams p) (butterflyTwiddleInputs ins T) T a b s en := by
  refine ⟨H.aWidth,H.bWidth,H.sWidth,H.eWidth,H.aFit,H.bFit,H.sFit,H.eFit,?_,?_,?_,?_⟩
  · intro u hu
    rw [butterflyTwiddleInputs_sample ins T 0 u (by omega) hu]
    exact H.aPresent u hu
  · intro u hu
    rw [butterflyTwiddleInputs_sample ins T 1 u (by omega) hu]
    exact H.bPresent u hu
  · intro u hu
    rw [butterflyTwiddleInputs_sample ins T 2 u (by omega) hu]
    exact H.sPresent u hu
  · intro u hu he
    simp [butterflyTwiddleParams,ha] at he

theorem butterflyGeneralStaticB_ty (p : ButterflyP) (k : ℤ) (q : BusConvertQuant) (o : Ovf)
    (b : ℕ → TV) (t : ℕ) :
    (tgStaticOutput (butterflyTwiddleParams p) k q o b t).ty =
      {w:=2*p.nInputs*(p.inputBitWidth+1)} := by
  have hw : (tgStaticOutput (butterflyTwiddleParams p) k q o b t).ty.w =
      2*p.nInputs*(p.inputBitWidth+1) := by
    unfold tgStaticOutput
    rw [busConvertOutput_width,busConvertUniform_output_widths]
    simp [butterflyTwiddleParams,Nat.mul_comm,Nat.mul_left_comm]
  have hty : (tgStaticOutput (butterflyTwiddleParams p) k q o b t).ty =
      {w:=(tgStaticOutput (butterflyTwiddleParams p) k q o b t).ty.w} := rfl
  rw [hty,hw]

/-- Actual internal A/B prefixes, derived solely from the finite physical input prefix. -/
theorem butterflyGeneralStatic_prefix (p : ButterflyP) (k : ℤ) (ha : p.async=false)
    (htype : p.twiddleType="twiddle_general")
    (hn : 0<p.nInputs) (hw : 0<p.inputBitWidth) (hc : 0<p.coeffBitWidth)
    (hbp : p.binPtIn≤p.inputBitWidth) (hfan : 0<p.maxFanout)
    (q : BusConvertQuant) (o : Ovf) (ins : Array TGStream) (T : ℕ) (a b s en : ℕ → TV)
    (H : TwiddleGeneralInputPrefix (butterflyTwiddleParams p) ins T a b s en) :
    ButterflyTwiddlePrefix p q.code (butterflyGrowthLane p q o).overflowCode
      (butterflyGeneralStaticTwSem p k q o) ins T
      {w:=2*p.nInputs*p.inputBitWidth} {w:=2*p.nInputs*(p.inputBitWidth+1)}
      (butterflyGeneralStaticA p a) (butterflyGeneralStaticB p k q o b) := by
  have HI := butterflyGeneralStatic_input_prefix p ha ins T a b s en H
  refine ⟨rfl,by simp [butterflyArithmeticBWidth,htype],?_,?_⟩
  · intro u hu
    rw [butterflyRunTwiddle_sample p _ _ _ ins T 0 u (by omega)]
    have h := (tgExpand1Static_controls (butterflyTwiddleParams p) k q o hn hw hc hbp hfan
      (butterflyTwiddleInputs ins T) T u a b s en hu HI).1
    simpa [butterflyGeneralStaticTwSem,twiddleGeneralRunStreams,twiddleGeneralStaticContext,
      butterflyTwiddleParams,ha,tgDataWidth,butterflyGeneralStaticA,butterflyGeneralStaticLatency,
      butterflyPassAddL] using h
  · intro u hu
    rw [butterflyRunTwiddle_sample p _ _ _ ins T 1 u (by omega)]
    have h := tgConvertStatic_value (butterflyTwiddleParams p) k q o hn hw hc hbp hfan
      (butterflyTwiddleInputs ins T) T u a b s en hu HI
    have hv : tgStaticOutput (butterflyTwiddleParams p) k q o b u =
        ⟨{w:=2*p.nInputs*(p.inputBitWidth+1)},butterflyGeneralStaticB p k q o b u⟩ := by
      rw [← butterflyGeneralStaticB_ty p k q o b u]
      rfl
    rw [hv] at h
    simpa [butterflyGeneralStaticTwSem,twiddleGeneralRunStreams,twiddleGeneralStaticContext,
      butterflyTwiddleParams,ha] using h

/-- Actual child sync is a Boolean stream delayed by its multiplier, adder and converter. -/
theorem butterflyGeneralStatic_sync_prefix (p : ButterflyP) (k : ℤ) (ha : p.async=false)
    (hn : 0<p.nInputs) (hw : 0<p.inputBitWidth) (hc : 0<p.coeffBitWidth)
    (hbp : p.binPtIn≤p.inputBitWidth) (hfan : 0<p.maxFanout)
    (q : BusConvertQuant) (o : Ovf) (ins : Array TGStream) (T : ℕ) (a b s en : ℕ → TV)
    (H : TwiddleGeneralInputPrefix (butterflyTwiddleParams p) ins T a b s en) :
    ∀ u≤T, ((butterflyRunTwiddle p q.code (butterflyGrowthLane p q o).overflowCode
      (butterflyGeneralStaticTwSem p k q o) ins T)[2]?.bind (·[u]?)).getD none =
        some ⟨{w:=1,bool:=true},delayed (butterflyGeneralStaticLatency p) 0 (fun v => (s v).bits) u⟩ := by
  intro u hu
  have HI := butterflyGeneralStatic_input_prefix p ha ins T a b s en H
  rw [butterflyRunTwiddle_sample p _ _ _ ins T 2 u (by omega)]
  have h := (tgExpand1Static_controls (butterflyTwiddleParams p) k q o hn hw hc hbp hfan
    (butterflyTwiddleInputs ins T) T u a b s en hu HI).2.1
  simpa [butterflyGeneralStaticTwSem,twiddleGeneralRunStreams,twiddleGeneralStaticContext,
    butterflyTwiddleParams,ha,butterflyGeneralStaticLatency,butterflyPassAddL] using h

end Casper.Blocks
