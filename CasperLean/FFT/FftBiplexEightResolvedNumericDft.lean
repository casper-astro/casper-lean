/- Input-only eight-point DFT error bound for the explicit recorded ROM. -/
import CasperLean.FFT.FftBiplexEightResolvedNumericFrame

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed Finset

/-- Per-stage residual budget for the three actual finite-width operations. -/
noncomputable def fftBiplexEightResolvedStageBudget (stage : ℕ) : ℝ :=
  if stage = 1 then 1 / 131072 else if stage = 2 then 3 / 262144
  else fftBiplexEightResolvedPredecessorBound / 131072 + 3 / 262144

theorem fftBiplexEightResolved_residual (x : Bool → ℕ → ℕ)
    (t0 frame stage index port : ℕ) (hs : 1 ≤ stage) (hstage : stage ≤ 3) (hp : port < 2)
    (hfit : ∀ pol n, n < 8 → x pol (t0 + 1 + 8 * frame + n) < 2 ^ 36)
    (hnorm : FftBiplexEightFrameInputNorm x t0 frame)
    (hi : 8 * frame ≤ index) (hi' : index < 8 * (frame + 1)) :
    ‖biplexScaledObservedResidual 3 (biplexForwardRoot 3) (fun _ => (1 / 2 : ℂ))
      (fftBiplexEightResolvedFrameObserved x t0) stage index port‖ ≤
        fftBiplexEightResolvedStageBudget stage := by
  by_cases h : stage ≤ 2
  · have he : stage = 1 ∨ stage = 2 := by omega
    rcases he with rfl | rfl
    · simpa [fftBiplexEightResolvedStageBudget] using
        fftBiplexEightResolved_early_residual x t0 frame 1 index port (by omega) (by omega)
          hp hfit hnorm hi hi'
    · simpa [fftBiplexEightResolvedStageBudget] using
        fftBiplexEightResolved_early_residual x t0 frame 2 index port (by omega) (by omega)
          hp hfit hnorm hi hi'
  · have h3 : stage = 3 := by omega
    subst stage
    simpa [fftBiplexEightResolvedStageBudget] using
      fftBiplexEightResolved_stage3_residual x t0 frame index port hp hfit hnorm hi hi'

/-- Every path through the three half-scaled butterflies costs at most this
explicit rational absolute error. -/
theorem fftBiplexEightResolved_budget :
    biplexScaledBudget (fun _ => (1 / 2 : ℝ)) fftBiplexEightResolvedStageBudget 3 =
      (1114117 / 34359738368 : ℝ) := by
  norm_num [biplexScaledBudget, fftBiplexEightResolvedStageBudget,
    fftBiplexEightResolvedPredecessorBound]

/-- Fitted input packing decodes exactly to the selected physical word. -/
theorem fftBiplexEightResolved_input_decode (x : Bool → ℕ → ℕ)
    (t0 frame n : ℕ) (odd : Bool) (hn : n < 8)
    (hfit : ∀ pol n, n < 8 → x pol (t0 + 1 + 8 * frame + n) < 2 ^ 36) :
    fftBiplexEightResolvedFrameObserved x t0 0 (8 * frame + n) (if odd then 1 else 0) =
      fftBiplexEightDecode (x odd (t0 + 1 + 8 * frame + n)) := by
  have hword : ∀ pol lane, lane < fftBiplexBusNum fftBiplexEightP →
      (fftBiplexEightValues x pol lane (t0 + 1 + (8 * frame + n))).bits <
        2 ^ (2 * fftBiplexEightP.inputBitWidth) := by
    intro pol lane hlane
    have hlane0 : lane = 0 := by change lane < 1 at hlane; omega
    subst lane
    simpa [fftBiplexEightValues, fftBiplexEightP, Nat.add_assoc] using hfit pol n hn
  unfold fftBiplexEightResolvedFrameObserved
  rw [fftBiplexEightResolvedObserved_before _ _ _ 0 _ _ (by omega)]
  change biplexMixedObservedComplex (fftBiplexCoreParams fftBiplexEightP) .roundInf .saturate
    (fbrPacked fftBiplexEightP (fftBiplexEightValues x) false)
    (fbrPacked fftBiplexEightP (fftBiplexEightValues x) true)
    (fun _ => 0) t0 0 0 (8 * frame + n) (if odd then 1 else 0) = _
  rw [fbrMixedObserved_zero,
    fbrPhysicalComplex_eq_inputWord fftBiplexEightP (by simp [fftBiplexEightP])
      (fftBiplexEightValues x) 0 t0 (if odd then 1 else 0) (8 * frame + n) (by decide) hword]
  cases odd <;>
    simp [fbrInputWordComplex, fftBiplexEightDecode, fftBiplexEightValues, fftBiplexEightP,
      fftBiplexCoreParams, biplexCoreBinPt, fftBiplexBinPt, Nat.add_assoc]

/-- Natural-bin bound for the explicit-ROM local trace, with only fitted
selected-frame physical words and a one-quarter complex input norm. The
physical unscrambler and wrapper are connected separately. -/
theorem fftBiplexEightResolved_frame_forward_dft (x : Bool → ℕ → ℕ)
    (t0 frame : ℕ) (bin : Fin 8) (odd : Bool)
    (hfit : ∀ pol n, n < 8 → x pol (t0 + 1 + 8 * frame + n) < 2 ^ 36)
    (hnorm : FftBiplexEightFrameInputNorm x t0 frame) :
    ‖biplexUnscrambleFrame 2 (fftBiplexEightResolvedFrameObserved x t0) frame bin.val odd -
      (1 / 8 : ℂ) * dft 8 (biplexForwardRoot 3)
        (fun n => fftBiplexEightDecode (x odd (t0 + 1 + 8 * frame + n))) bin.val‖ ≤
          (1114117 / 34359738368 : ℝ) := by
  let M := fftBiplexEightResolvedFrameObserved x t0
  have hport : bin.val / 2^2 < 2 := by have hb := bin.isLt; omega
  have hpol : (if odd then 1 else 0) < 2 := by cases odd <;> decide
  have htime : reverseBits 2 (bin.val % 2^2) < 2^2 := reverseBits_lt 2 _
  have hres : ∀ k i r, 1 ≤ k → k ≤ 2+1 → 2^(2+1)*frame ≤ i →
      i < 2^(2+1)*(frame+1) → r < 2 →
      ‖biplexScaledObservedResidual (2+1) (biplexForwardRoot 3) (fun _ => (1/2 : ℂ))
        M k i r‖ ≤ fftBiplexEightResolvedStageBudget k := by
    intro k i r hk h3 h0 h1 hr
    apply fftBiplexEightResolved_residual x t0 frame k i r hk h3 hr hfit hnorm
    · simpa using h0
    · simpa using h1
  have h := biplexScaledObserved_dft_error_frame_norm 2 (biplexForwardRoot 3)
    (fun _ => (1/2 : ℂ)) M frame (if odd then 1 else 0)
    (reverseBits 2 (bin.val % 2^2)) (bin.val / 2^2)
    (biplexForwardRoot_halfNeg 3) (le_of_eq (biplexForwardRoot_norm 3)) hpol htime hport
    (fun _ => (1/2 : ℝ)) fftBiplexEightResolvedStageBudget
    (by intro k _ _; norm_num) hres
  have hg : biplexGainProduct (fun _ => (1/2 : ℂ)) 3 = (1/8 : ℂ) := by
    norm_num [biplexGainProduct]
  have hdft : dft 8 (biplexForwardRoot 3)
      (fun n => M 0 (8*frame+n) (if odd then 1 else 0)) bin.val =
      dft 8 (biplexForwardRoot 3)
        (fun n => fftBiplexEightDecode (x odd (t0 + 1 + 8*frame+n))) bin.val := by
    unfold dft
    apply Finset.sum_congr rfl
    intro n hn
    have he := fftBiplexEightResolved_input_decode x t0 frame n odd (Finset.mem_range.mp hn) hfit
    change M 0 (8 * frame + n) (if odd then 1 else 0) = _ at he
    exact congrArg (fun z : ℂ => z * (biplexForwardRoot 3) ^ (n * bin.val)) he
  rw [biplexUnscrambleFrame_index 2 M frame bin.val (by exact bin.isLt) odd]
  simp only [Nat.reduceAdd, Nat.reducePow] at h ⊢
  have hout := biplexOutputBin_inverse 2 bin.val
  simp only [Nat.reducePow] at hout
  rw [hout, hg, fftBiplexEightResolved_budget, hdft] at h
  exact h

/-- With one source input lane, the actual bus creator preserves its raw
word exactly, even outside the fitted selected frame. -/
theorem fftBiplexEightResolvedInput_eq (x : Bool → ℕ → ℕ) (odd : Bool) :
    fftBiplexEightResolvedInput x odd = x odd := by
  funext t
  simp [fftBiplexEightResolvedInput, fbrPacked, fftBiplexBusNum, fftBiplexEightP,
    fftBiplexEightValues, Casper.concat]

/-- Natural-bin bound in the exact raw-input trace interface used by the
physical wrapper. The recorded ROM is explicit; no Float-generator identity
or assumed child behavior is part of this statement. -/
theorem fftBiplexEightResolved_local_forward_dft (x : Bool → ℕ → ℕ)
    (t0 frame : ℕ) (bin : Fin 8) (odd : Bool)
    (hfit : ∀ pol n, n < 8 → x pol (t0 + 1 + 8 * frame + n) < 2 ^ 36)
    (hnorm : FftBiplexEightFrameInputNorm x t0 frame) :
    ‖biplexUnscrambleFrame 2 (fftBiplexEightResolvedObserved (x false) (x true) t0)
        frame bin.val odd -
      (1 / 8 : ℂ) * dft 8 (biplexForwardRoot 3)
        (fun n => fftBiplexEightDecode (x odd (t0 + 1 + 8 * frame + n))) bin.val‖ ≤
          (1114117 / 34359738368 : ℝ) := by
  have h := fftBiplexEightResolved_frame_forward_dft x t0 frame bin odd hfit hnorm
  simpa only [fftBiplexEightResolvedFrameObserved, fftBiplexEightResolvedInput_eq] using h

end Casper.FFT
