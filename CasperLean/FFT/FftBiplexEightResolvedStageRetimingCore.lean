/- Re-time the actual static butterfly after its resolved twiddle pipeline. -/
import CasperLean.FFT.FftBiplexEightResolvedNumericAlgebra
import CasperLean.FFT.FftBiplexEightResolvedStageGraph

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- A settled static butterfly samples its delayed A and its real twiddle
output at the same source cycle. -/
theorem fftBiplexEightResolved_static_sample (a twiddle : ℕ → TV) (t port : ℕ) :
    let L := tgTableLatency fftBiplexEightResolvedTwiddleP
    let bf := fftBiplexEightResolvedButterflyP
    Casper.field [36,36]
      (butterflyStaticShiftData bf .roundInf .saturate
        (delayed L 0 (fun s => (a s).bits)) (fun s => (twiddle s).bits)
        (t+L+butterflyPassAddL bf+bf.convLatency)).bits port =
    Casper.field [36,36]
      (biplexStaticNow bf .roundInf .saturate (a t).bits (twiddle (t+L)).bits).bits port := by
  dsimp only
  rw [biplexStatic_sample, delayed_add]

/-- A resolved table sample at the true twiddle-output clock feeds exactly
the bit-level stage-three recurrence. This is a local timing lemma; the real
coefficient child establishes its premise separately. -/
theorem fftBiplexEightResolved_static_stage3 (a b twiddle : ℕ → TV) (t index port : ℕ)
    (hword : (twiddle (t + tgTableLatency fftBiplexEightResolvedTwiddleP)).bits =
      (biplexTableNow fftBiplexEightResolvedTwiddleP .roundInf .saturate
        (fftBiplexEightResolvedCoefficientWord index) (b t).bits).bits) :
    let L := tgTableLatency fftBiplexEightResolvedTwiddleP
    let bf := fftBiplexEightResolvedButterflyP
    Casper.field [36,36]
      (butterflyStaticShiftData bf .roundInf .saturate
        (delayed L 0 (fun s => (a s).bits)) (fun s => (twiddle s).bits)
        (t+L+butterflyPassAddL bf+bf.convLatency)).bits port =
      fftBiplexEightResolvedStage3 index (a t).bits (b t).bits port := by
  dsimp only
  rw [fftBiplexEightResolved_static_sample a twiddle t port, hword]
  rfl

/-- The real distributed commutator's isolated-reset marker is one cycle
before the first complete source pair. -/
theorem fftBiplexEightResolved_commutator_sync (t0 : ℕ) :
    fsdSync fftBiplexEightResolvedStageP (syncImpulse t0) =
      syncImpulse (fsdFrameStart fftBiplexEightResolvedStageP t0 - 1) := by
  have h := biplexMixedFrame_sync fftBiplexEightResolvedStageP t0
  simpa only [fsnSyncSource, biplexMixedFrameStart,
    show fftStageNUsesBram fftBiplexEightResolvedStageP = false by decide,
    Bool.false_eq_true, ↓reduceIte] using h

/-- The stage's actual A and B word streams at the first complete pair and
later clocks retain the real masks and the B bypass. -/
theorem fftBiplexEightResolved_commutator_pair (t0 index : ℕ) (x y : ℕ → ℕ) :
    let sp := fftBiplexEightResolvedStageP
    let previous := fun i r => if r = 0 then x (t0+1+i) else y (t0+1+i)
    (fsdPackedA sp x y (syncImpulse t0) (fsdFrameStart sp t0+index)).bits =
      biplexLocalPairA sp previous index ∧
    (fsdPackedB sp x y (syncImpulse t0) (fsdFrameStart sp t0+index)).bits =
      biplexLocalPairB sp previous index := by
  have ha := biplexMixedFrame_A fftBiplexEightResolvedStageP t0 index x y
  have hb := biplexMixedFrame_B fftBiplexEightResolvedStageP t0 index x y
  simp only [biplexMixedDataA, biplexMixedDataB, biplexMixedFrameStart,
    show fftStageNUsesBram fftBiplexEightResolvedStageP = false by decide,
    Bool.false_eq_true, ↓reduceIte] at ha hb
  exact ⟨ha, hb⟩

end Casper.FFT
