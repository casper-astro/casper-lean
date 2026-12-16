/- Actual stage-two child values at the enclosing butterfly input interface. -/
import CasperLean.Blocks.ButterflyGrowthValues
import CasperLean.Blocks.ButterflyTwiddleInputs
import CasperLean.Blocks.TwiddleStageTwoOutput

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

abbrev butterflyStageTwoTwSem (p : ButterflyP) :
    Array (Array (Option TV)) → ℕ → Array (Array (Option TV)) :=
  fun ins T => twiddleStageTwoRunStreams (butterflyTwiddleParams p) ins T

def butterflyStageTwoLatency (p : ButterflyP) : ℕ :=
  twiddleStageTwoLatency (butterflyTwiddleParams p)

def butterflyStageTwoA (p : ButterflyP) (a : ℕ → ℕ) : ℕ → ℕ :=
  delayed (butterflyStageTwoLatency p) 0 a

def butterflyStageTwoB (p : ButterflyP) (b : ℕ → ℕ)
    (rst : ℕ → Bool) : ℕ → ℕ :=
  fun t => (twiddleStageTwoData (butterflyTwiddleParams p) b rst (fun _ => false) t).bits

def butterflyStageTwoSync (p : ButterflyP) (rst : ℕ → Bool) : ℕ → ℕ :=
  delayed (butterflyStageTwoLatency p) 0 (fun s => if rst s then 1 else 0)

/-- The B operand has the actual stage-two reset phase, packing order, and
saturating negative real branch after the child latency. -/
theorem butterflyStageTwoB_after (p : ButterflyP) (b : ℕ → ℕ)
    (rst : ℕ → Bool)
    (hm : 0<twiddleStageTwoMca (butterflyTwiddleParams p))
    (hl : 2≤p.bramLatency+p.multLatency+butterflyPassAddL p)
    (t : ℕ) (ht : butterflyStageTwoLatency p≤t) :
    butterflyStageTwoB p b rst t =
      (mungeOutput (List.replicate (2*p.nInputs) p.inputBitWidth)
        (complexConjOutputOrder p.nInputs) .unsigned 0
        (if twiddleStageTwoSelect (butterflyTwiddleParams p) rst (fun _ => false)
            (t-twiddleStageTwoMca (butterflyTwiddleParams p))=0 then
          complexConjHalf p.nInputs p.inputBitWidth
            (b (t-butterflyStageTwoLatency p)) 0 * 2^(p.nInputs*p.inputBitWidth) +
          complexConjHalf p.nInputs p.inputBitWidth
            (b (t-butterflyStageTwoLatency p)) 1
         else complexConjHalf p.nInputs p.inputBitWidth
            (b (t-butterflyStageTwoLatency p)) 1 * 2^(p.nInputs*p.inputBitWidth) +
          twiddleStageTwoNegNow (butterflyTwiddleParams p) b
            (t-butterflyStageTwoLatency p))).bits := by
  have h := twiddleStageTwoData_after (butterflyTwiddleParams p) b rst
    (fun _ => false) hm (by simpa [butterflyTwiddleParams,butterflyPassAddL] using hl)
    t (by simpa [butterflyStageTwoLatency] using ht)
  simpa [butterflyStageTwoB,butterflyStageTwoLatency,butterflyTwiddleParams] using
    congrArg TV.bits h

theorem butterflyStageTwo_type (p : ButterflyP)
    (hc : p.coeffs=[0,1]) (hstep : p.stepPeriod=p.FFTSize-2) :
    p.twiddleType="twiddle_stage_2" := by
  simp [ButterflyP.twiddleType,hc,hstep]

theorem butterflyStageTwo_subSem (p : ButterflyP)
    (hc : p.coeffs=[0,1]) (hstep : p.stepPeriod=p.FFTSize-2)
    (hn : 0<p.nInputs)
    (hm : 0<twiddleStageTwoMca (butterflyTwiddleParams p))
    (hl : 2≤p.bramLatency+p.multLatency+butterflyPassAddL p) :
    subSem (twiddle p.twiddleType (butterflyTwiddleParams p)) =
      .ok (butterflyStageTwoTwSem p) := by
  rw [butterflyStageTwo_type p hc hstep]
  exact twiddleStageTwo_subSem (butterflyTwiddleParams p)
    (by simpa [butterflyTwiddleParams] using (Nat.ne_of_gt hn))
    (by rfl) hm (by simpa [butterflyTwiddleParams,butterflyPassAddL] using hl)

/-- A finite physical input prefix for the synchronous stage-two child.
The sync value is its actual reset TV, including width and bit encoding. -/
structure ButterflyStageTwoInputPrefix (p : ButterflyP)
    (ins : Array (Array (Option TV))) (T : ℕ)
    (tyA tyB : Ty) (a b : ℕ → ℕ) (rst : ℕ → Bool) : Prop where
  aWidth : tyA.w=2*p.nInputs*p.inputBitWidth
  bWidth : tyB.w=2*p.nInputs*p.inputBitWidth
  aPresent : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨tyA,a s⟩
  bPresent : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨tyB,b s⟩
  resetPresent : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=
    some (twiddleStageTwoControl (rst s))

theorem butterflyStageTwo_normalized_prefix (p : ButterflyP)
    (ins : Array (Array (Option TV))) (T : ℕ)
    (tyA tyB : Ty) (a b : ℕ → ℕ) (rst : ℕ → Bool)
    (H : ButterflyStageTwoInputPrefix p ins T tyA tyB a b rst) :
    ButterflyStageTwoInputPrefix p (butterflyTwiddleInputs ins T) T tyA tyB a b rst := by
  refine ⟨H.aWidth,H.bWidth,?_,?_,?_⟩
  · intro s hs
    rw [butterflyTwiddleInputs_sample ins T 0 s (by omega) hs]
    exact H.aPresent s hs
  · intro s hs
    rw [butterflyTwiddleInputs_sample ins T 1 s (by omega) hs]
    exact H.bPresent s hs
  · intro s hs
    rw [butterflyTwiddleInputs_sample ins T 2 s (by omega) hs]
    exact H.resetPresent s hs

theorem butterflyStageTwoData_ty (p : ButterflyP) (b : ℕ → ℕ)
    (rst : ℕ → Bool) (t : ℕ) :
    (twiddleStageTwoData (butterflyTwiddleParams p) b rst (fun _ => false) t).ty =
      {w:=2*p.nInputs*p.inputBitWidth} := by
  simp [twiddleStageTwoData,mungeOutput,butterflyTwiddleParams]

/-- The actual stage-two child supplies the two registered data operands.
The B value retains the counter reset phase and saturated negative branch. -/
theorem butterflyStageTwo_prefix (p : ButterflyP)
    (ha : p.async=false) (hc : p.coeffs=[0,1])
    (hstep : p.stepPeriod=p.FFTSize-2)
    (hn : 0<p.nInputs) (hw : 0<p.inputBitWidth)
    (hbp : p.binPtIn≤p.inputBitWidth) (hfft : 2≤p.FFTSize)
    (q o : ℤ) (ins : Array (Array (Option TV))) (T : ℕ)
    (tyA tyB : Ty) (a b : ℕ → ℕ) (rst : ℕ → Bool)
    (H : ButterflyStageTwoInputPrefix p ins T tyA tyB a b rst) :
    ButterflyTwiddlePrefix p q o (butterflyStageTwoTwSem p) ins T
      tyA {w:=2*p.nInputs*p.inputBitWidth}
      (butterflyStageTwoA p a) (butterflyStageTwoB p b rst) := by
  have HI := butterflyStageTwo_normalized_prefix p ins T tyA tyB a b rst H
  have htype := butterflyStageTwo_type p hc hstep
  refine ⟨H.aWidth,?_,?_,?_⟩
  · simp [butterflyArithmeticBWidth,htype]
  · intro s hs
    rw [butterflyRunTwiddle_sample p q o (butterflyStageTwoTwSem p) ins T 0 s (by omega)]
    have h := twiddleStageTwoRunStreams_a_value (butterflyTwiddleParams p)
      (butterflyTwiddleInputs ins T) T tyA a HI.aPresent s hs
    simpa [butterflyStageTwoTwSem,butterflyStageTwoA,butterflyStageTwoLatency]
      using h
  · intro s hs
    rw [butterflyRunTwiddle_sample p q o (butterflyStageTwoTwSem p) ins T 1 s (by omega)]
    have h := twiddleStageTwoRunStreams_data_value (butterflyTwiddleParams p)
      hn hw hbp hfft (butterflyTwiddleInputs ins T) T tyB b
      (by simpa [butterflyTwiddleParams] using H.bWidth)
      HI.bPresent rst (fun _ => false) HI.resetPresent
      (by intro hs; simp [butterflyTwiddleParams,ha] at hs) s hs
    have hv : twiddleStageTwoData (butterflyTwiddleParams p) b rst (fun _ => false) s =
        ⟨{w:=2*p.nInputs*p.inputBitWidth},butterflyStageTwoB p b rst s⟩ := by
      cases he : twiddleStageTwoData (butterflyTwiddleParams p) b rst (fun _ => false) s with
      | mk ty bits =>
        have hty := butterflyStageTwoData_ty p b rst s
        simp only [he] at hty ⊢
        simpa [butterflyStageTwoB,he] using hty
    rw [hv] at h
    simpa [butterflyStageTwoTwSem,butterflyStageTwoB] using h

theorem butterflyStageTwo_sync_prefix (p : ButterflyP)
    (ins : Array (Array (Option TV))) (T : ℕ)
    (tyA tyB : Ty) (a b : ℕ → ℕ) (rst : ℕ → Bool)
    (H : ButterflyStageTwoInputPrefix p ins T tyA tyB a b rst)
    (q o : ℤ) :
    ∀ s≤T, ((butterflyRunTwiddle p q o (butterflyStageTwoTwSem p) ins T)[2]?.bind
      (·[s]?)).getD none = some ⟨{w:=1},butterflyStageTwoSync p rst s⟩ := by
  intro s hs
  rw [butterflyRunTwiddle_sample p q o (butterflyStageTwoTwSem p) ins T 2 s (by omega)]
  have HI := butterflyStageTwo_normalized_prefix p ins T tyA tyB a b rst H
  have h := twiddleStageTwoRunStreams_sync_value (butterflyTwiddleParams p)
    (butterflyTwiddleInputs ins T) T {w:=1}
    (fun u => if rst u then 1 else 0)
    (by intro u hu; simpa [twiddleStageTwoControl] using HI.resetPresent u hu)
    s hs
  simpa [butterflyStageTwoTwSem,butterflyStageTwoSync,butterflyStageTwoLatency]
    using h

end Casper.Blocks
