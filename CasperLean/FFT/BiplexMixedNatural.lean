/- Natural-bin scaled DFT algebra for the mixed-memory source trace. -/
import CasperLean.FFT.BiplexMixedBudget
import CasperLean.FFT.BiplexUnscrambleDecode

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The source permutation algebra carries the exact mixed-trace DFT plus
residual identity to natural-bin order. It is not a physical reorder theorem. -/
theorem biplexMixedUnscrambleFrame_scaled_dft_error (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane s frame bin : ℕ) (out : Bool)
    (ω : ℂ) (hω : HalfNeg (s+1) ω) (gain : ℕ → ℂ) (hb : bin<2^(s+1)) :
    let M := biplexMixedObservedComplex p q o x y shift t0 lane
    biplexUnscrambleFrame s M frame bin out =
      biplexGainProduct gain (s+1)*
        dft (2^(s+1)) ω (fun n => M 0 (2^(s+1)*frame+n) (if out then 1 else 0)) bin+
      biplexScaledResidualTrace (s+1) 1 ω gain (biplexScaledObservedResidual (s+1) ω gain M)
        (2^(s+1)*frame+2^s*(if out then 1 else 0)+reverseBits s (bin%2^s)) (bin/2^s) := by
  exact biplexUnscrambleFrame_scaled_dft_error s ω gain _ frame bin out hω hb

/-- The pure natural-bin mixed trace has a finite budget of actual source
arithmetic terms. Source ROM and converter errors are not assumed small. -/
theorem biplexMixedUnscrambleFrame_forward_source_budget (p : BiplexCoreP) (d : BiplexCoreSyncDomain p)
    (q : BusConvertQuant) (o : Ovf) (x y shift : ℕ → ℕ) (t0 lane s frame bin : ℕ)
    (out : Bool) (hsize : p.FFTSize=s+1) (hlane : lane<p.nInputs)
    (dynamic : ℕ → Bool) (hb : bin<2^(s+1)) :
    let M := biplexMixedObservedComplex p q o x y shift t0 lane
    let ω := biplexForwardRoot (s+1)
    let gain := biplexSourceGain p dynamic
    let ε := fun k => biplexMixedFrameBudget p q o x y shift t0 lane frame k ω gain
    ‖biplexUnscrambleFrame s M frame bin out -
      (1/2 : ℂ)^(biplexSourceShiftCount p dynamic (s+1))*
        dft (2^(s+1)) ω (fun n => M 0 (2^(s+1)*frame+n) (if out then 1 else 0)) bin‖ ≤
          biplexScaledBudget (biplexSourceGainBound p dynamic) ε (s+1) := by
  let M := biplexMixedObservedComplex p q o x y shift t0 lane
  let ω := biplexForwardRoot (s+1)
  let gain := biplexSourceGain p dynamic
  let ε := fun k => biplexMixedFrameBudget p q o x y shift t0 lane frame k ω gain
  have hp : bin/2^s<2 := Nat.div_lt_of_lt_mul (by simpa [pow_succ] using hb)
  have hl : (if out then 1 else 0)<2 := by cases out <;> decide
  have ht := reverseBits_lt s (bin%2^s)
  have hg : ∀ k, 1 ≤ k → k ≤ s+1 → ‖gain k‖≤biplexSourceGainBound p dynamic k := by
    intro k _ _
    rw [show gain=biplexSourceGain p dynamic from rfl,biplexSourceGain_norm]
  have hr : ∀ k t r, 1 ≤ k → k ≤ s+1 → 2^(s+1)*frame ≤ t →
      t < 2^(s+1)*(frame+1) → r<2 →
      ‖biplexScaledObservedResidual (s+1) ω gain M k t r‖≤ε k := by
    intro k t r hk _ h0 h1 hport
    have h0' : 2^p.FFTSize*frame ≤ t := by simpa [hsize] using h0
    have h1' : t < 2^p.FFTSize*(frame+1) := by simpa [hsize] using h1
    have h := biplexMixedFrameBudget_residual p d q o x y shift t0 lane frame k t r ω gain
      hlane hk h0' h1' hport
    simpa only [hsize] using h
  have h := biplexScaledObserved_dft_error_frame_norm s ω gain M frame (if out then 1 else 0)
    (reverseBits s (bin%2^s)) (bin/2^s) (biplexForwardRoot_halfNeg (s+1))
    (le_of_eq (biplexForwardRoot_norm (s+1))) hl ht hp (biplexSourceGainBound p dynamic) ε hg hr
  dsimp only
  rw [biplexUnscrambleFrame_index s M frame bin hb out]
  simpa only [biplexOutputBin_inverse,show gain=biplexSourceGain p dynamic from rfl,
    biplexSourceGain_product] using h

/-- The same pure natural-bin bound with the actual wrapper's packed input
lanes and one-cycle-after-marker source-frame convention. Physical reorder
execution remains a distinct bridge. -/
theorem fbrMixedUnscrambleFrame_forward_source_budget (p : FftBiplexP)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p)) (q : BusConvertQuant) (o : Ovf)
    (v : Bool → ℕ → ℕ → TV) (shift : ℕ → ℕ) (t0 lane s frame bin : ℕ)
    (out : Bool) (hsize : p.FFTSize=s+1) (hlane : lane<(fftBiplexCoreParams p).nInputs)
    (dynamic : ℕ → Bool) (hb : bin<2^(s+1)) :
    let c := fftBiplexCoreParams p
    let M := biplexMixedObservedComplex c q o (fbrPacked p v false) (fbrPacked p v true) shift t0 lane
    let ω := biplexForwardRoot (s+1)
    let gain := biplexSourceGain c dynamic
    let ε := fun k => biplexMixedFrameBudget c q o (fbrPacked p v false) (fbrPacked p v true)
      shift t0 lane frame k ω gain
    ‖biplexUnscrambleFrame s M frame bin out -
      (1/2 : ℂ)^(biplexSourceShiftCount c dynamic (s+1))*
        dft (2^(s+1)) ω
          (fun n => fbrPhysicalComplex p v lane t0 (if out then 1 else 0) (2^(s+1)*frame+n)) bin‖ ≤
            biplexScaledBudget (biplexSourceGainBound c dynamic) ε (s+1) := by
  have hs : (fftBiplexCoreParams p).FFTSize=s+1 := by simpa [fftBiplexCoreParams] using hsize
  simpa only [fbrMixedObserved_zero] using
    biplexMixedUnscrambleFrame_forward_source_budget (fftBiplexCoreParams p) d q o
      (fbrPacked p v false) (fbrPacked p v true) shift t0 lane s frame bin out hs hlane dynamic hb

end Casper.FFT
