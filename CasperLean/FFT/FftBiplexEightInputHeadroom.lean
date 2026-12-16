/- Finite-frame physical input norm sufficient for eight-point source headroom. -/
import CasperLean.FFT.FftBiplexEightHeadroomMax
import CasperLean.FFT.BiplexNormHeadroom

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- A finite-frame bound on the actual original 36-bit physical input words. -/
def FftBiplexEightFrameInputNorm (x : Bool → ℕ → ℕ)
    (t0 frame : ℕ) : Prop :=
  ∀ odd n, n < 8 →
    ‖fftBiplexEightDecode (x odd (t0 + 1 + 8 * frame + n))‖ ≤ (1 / 4 : ℝ)

/-- Every eight-point commutator predecessor remains in the same eight-cycle
source frame, at all three actual butterfly depths. -/
theorem fftBiplexEight_swap_same_frame (k index port : ℕ)
    (hk : k < 3) (hp : port < 2) :
    (biplexSwap (2 ^ (3 - (k + 1))) index port).1 / 8 = index / 8 := by
  interval_cases k
  · simpa using biplexSwap_same_multiple 4 index port 1 (by omega) hp
  · simpa using biplexSwap_same_multiple 2 index port 2 (by omega) hp
  · simpa using biplexSwap_same_multiple 1 index port 4 (by omega) hp

theorem fftBiplexEight_swap_frame_bounds (k frame index port : ℕ)
    (hk : k < 3) (hp : port < 2)
    (hi : 8 * frame ≤ index) (hi' : index < 8 * (frame + 1)) :
    8 * frame ≤ (biplexSwap (2 ^ (3 - (k + 1))) index port).1 ∧
      (biplexSwap (2 ^ (3 - (k + 1))) index port).1 < 8 * (frame + 1) := by
  have hsame := fftBiplexEight_swap_same_frame k index port hk hp
  have hq : index / 8 = frame := by omega
  rw [hq] at hsame
  have hrem := Nat.mod_lt (biplexSwap (2 ^ (3 - (k + 1))) index port).1 (by omega : 0 < 8)
  have hdiv := Nat.div_add_mod (biplexSwap (2 ^ (3 - (k + 1))) index port).1 8
  omega

private theorem fftBiplexEight_swap_port_lt (k index port : ℕ) :
    (biplexSwap (2 ^ (3 - (k + 1))) index port).2 < 2 := by
  simpa [biplexSwap] using
    (Nat.mod_lt (index / 2 ^ (3 - (k + 1))) (by omega : 0 < 2))

private theorem fftBiplexEight_predecessor_norm
    (x : Bool → ℕ → ℕ) (t0 frame k index port : ℕ) (R : ℝ)
    (hk : k < 3) (hp : port < 2)
    (hi : 8 * frame ≤ index) (hi' : index < 8 * (frame + 1))
    (hprev : ∀ t r, 8 * frame ≤ t → t < 8 * (frame + 1) → r < 2 →
      ‖biplexMixedObservedComplex (fftBiplexCoreParams fftBiplexEightP)
        .roundInf .saturate
        (fbrPacked fftBiplexEightP (fftBiplexEightValues x) false)
        (fbrPacked fftBiplexEightP (fftBiplexEightValues x) true)
        (fun _ => 0) t0 0 k t r‖ ≤ R) :
    ‖biplexMixedObservedComplex (fftBiplexCoreParams fftBiplexEightP)
      .roundInf .saturate
      (fbrPacked fftBiplexEightP (fftBiplexEightValues x) false)
      (fbrPacked fftBiplexEightP (fftBiplexEightValues x) true)
      (fun _ => 0) t0 0 k
      (biplexSwap (2 ^ (3 - (k + 1))) index port).1
      (biplexSwap (2 ^ (3 - (k + 1))) index port).2‖ ≤ R := by
  obtain ⟨hlo, hhi⟩ := fftBiplexEight_swap_frame_bounds k frame index port hk hp hi hi'
  exact hprev _ _ hlo hhi (fftBiplexEight_swap_port_lt k index port)

/-- At stage zero, the actual packed input trace is the original fitted
physical word. The bound is required only on the selected eight-sample frame. -/
theorem fftBiplexEight_stage0_norm_of_frame_input
    (x : Bool → ℕ → ℕ) (t0 frame : ℕ)
    (hfit : ∀ pol n, n < 8 → x pol (t0 + 1 + 8 * frame + n) < 2 ^ 36)
    (hnorm : FftBiplexEightFrameInputNorm x t0 frame)
    (index port : ℕ) (hi : 8 * frame ≤ index)
    (hi' : index < 8 * (frame + 1)) (hp : port < 2) :
    ‖biplexMixedObservedComplex (fftBiplexCoreParams fftBiplexEightP)
      .roundInf .saturate
      (fbrPacked fftBiplexEightP (fftBiplexEightValues x) false)
      (fbrPacked fftBiplexEightP (fftBiplexEightValues x) true)
      (fun _ => 0) t0 0 0 index port‖ ≤ (1 / 4 : ℝ) := by
  let n := index - 8 * frame
  have hn : n < 8 := by dsimp [n]; omega
  have he : 8 * frame + n = index := by dsimp [n]; omega
  have hword : ∀ odd lane, lane < fftBiplexBusNum fftBiplexEightP →
      (fftBiplexEightValues x odd lane (t0 + 1 + index)).bits <
        2 ^ (2 * fftBiplexEightP.inputBitWidth) := by
    intro odd lane hlane
    have hlane0 : lane = 0 := by
      change lane < 1 at hlane
      omega
    subst lane
    simpa [fftBiplexEightValues, fftBiplexEightP, he, Nat.add_assoc] using
      hfit odd n hn
  rw [fbrMixedObserved_zero,
    fbrPhysicalComplex_eq_inputWord fftBiplexEightP
      (by simp [fftBiplexEightP]) (fftBiplexEightValues x) 0 t0 port index
      (by decide) hword]
  have hport : port = 0 ∨ port = 1 := by omega
  rcases hport with h0 | h1
  · subst port
    simpa [fbrInputWordComplex, fftBiplexEightDecode,
      fftBiplexEightValues, fftBiplexEightP, fftBiplexCoreParams,
      biplexCoreBinPt, fftBiplexBinPt, he, Nat.add_assoc] using
      hnorm false n hn
  · subst port
    simpa [fbrInputWordComplex, fftBiplexEightDecode,
      fftBiplexEightValues, fftBiplexEightP, fftBiplexCoreParams,
      biplexCoreBinPt, fftBiplexBinPt, he, Nat.add_assoc] using
      hnorm true n hn

private theorem fftBiplexEight_source_output_threshold (k shift : ℕ)
    (hk : k < 3) :
    (biplexOutputOperandHeadroom
      (fftStageNButterfly
        (biplexCoreStageParams (fftBiplexCoreParams fftBiplexEightP) (k + 1)))
      shift : ℝ) *
      ((2 : ℚ) ^ (-biplexCoreBinPt (fftBiplexCoreParams fftBiplexEightP)) : ℝ) =
      (262140 / 131072 : ℝ) := by
  interval_cases k <;>
    norm_num [biplexOutputOperandHeadroom, biplexOutputDown,
      fftStageNButterfly, biplexCoreStageParams, biplexCoreStageWidth,
      biplexCoreStageGrowth,
      biplexCoreStageDownshift, fftBiplexCoreParams, fftBiplexEightP,
      biplexCoreBinPt, fftBiplexBinPt]

private theorem fftBiplexEight_source_scale (k t0 index : ℕ) (hk : k < 3) :
    ‖biplexMixedStageScale (fftBiplexCoreParams fftBiplexEightP)
      (fun _ => 0) t0 k index‖ = (1 / 2 : ℝ) := by
  rw [biplexMixedStageScale_hardcoded (fftBiplexCoreParams fftBiplexEightP)
    (by decide) (fun _ => false) (fun _ => 0) t0 k index,
    biplexSourceGain_norm]
  exact fftBiplexEight_gain_bound (k + 1) (by omega) (by omega)

private theorem fftBiplexEight_table_predecessor_threshold :
    let p := fftBiplexEightP
    let c := fftBiplexCoreParams p
    let sp := biplexCoreStageParams c 3
    let tp := butterflyTwiddleParams (fftStageNButterfly sp)
    ((biplexDyadic (tp.binPtIn + tp.coeffBitWidth - 1)
      (((2 : ℤ) ^ tp.inputBitWidth - 2) *
        (2 : ℤ) ^ (tp.coeffBitWidth - 1))) : ℝ) / 2 =
      (131071 / 131072 : ℝ) := by
  norm_num [biplexDyadic, butterflyTwiddleParams, fftStageNButterfly,
    biplexCoreStageParams, biplexCoreStageWidth, biplexCoreStageGrowth,
    fftStageNBinPt, fftBiplexCoreParams, fftBiplexEightP,
    biplexCoreBinPt, fftBiplexBinPt]

private theorem fftBiplexEight_stage_one_headroom
    (x : Bool → ℕ → ℕ) (t0 frame index : ℕ)
    (hfit : ∀ pol n, n < 8 → x pol (t0 + 1 + 8 * frame + n) < 2 ^ 36)
    (hnorm : FftBiplexEightFrameInputNorm x t0 frame)
    (hi : 8 * frame ≤ index) (hi' : index < 8 * (frame + 1)) :
    BiplexMixedStageOperandHeadroom (fftBiplexCoreParams fftBiplexEightP)
      .roundInf .saturate
      (fbrPacked fftBiplexEightP (fftBiplexEightValues x) false)
      (fbrPacked fftBiplexEightP (fftBiplexEightValues x) true)
      (fun _ => 0) t0 0 0 index := by
  let c := fftBiplexCoreParams fftBiplexEightP
  let X := fbrPacked fftBiplexEightP (fftBiplexEightValues x) false
  let Y := fbrPacked fftBiplexEightP (fftBiplexEightValues x) true
  let shift : ℕ → ℕ := fun _ => 0
  have hprev : ∀ t r, 8 * frame ≤ t → t < 8 * (frame + 1) → r < 2 →
      ‖biplexMixedObservedComplex c .roundInf .saturate X Y shift t0 0 0 t r‖ ≤
        (1 / 4 : ℝ) := by
    intro t r h0 h1 hr
    exact fftBiplexEight_stage0_norm_of_frame_input x t0 frame hfit hnorm t r h0 h1 hr
  have hA := fftBiplexEight_predecessor_norm x t0 frame 0 index 0 (1 / 4 : ℝ)
    (by omega) (by omega) hi hi' hprev
  have hBraw := fftBiplexEight_predecessor_norm x t0 frame 0 index 1 (1 / 4 : ℝ)
    (by omega) (by omega) hi hi' hprev
  have hB : ‖biplexMixedStageTwiddled c .roundInf .saturate X Y shift t0 0 0 index‖ ≤
      (1 / 4 : ℝ) := by
    rw [biplexMixedStageTwiddled_pass c .roundInf .saturate X Y shift t0 0 index
      (by decide) (by decide)]
    exact hBraw
  have hsum :
      ‖biplexMixedObservedComplex c .roundInf .saturate X Y shift t0 0 0
        (biplexSwap (2 ^ (c.FFTSize - (0 + 1))) index 0).1
        (biplexSwap (2 ^ (c.FFTSize - (0 + 1))) index 0).2‖ +
      ‖biplexMixedStageTwiddled c .roundInf .saturate X Y shift t0 0 0 index‖ ≤
      (biplexOutputOperandHeadroom (fftStageNButterfly (biplexCoreStageParams c (0 + 1)))
        (biplexMixedStageControl c shift t0 0 index) : ℝ) *
        ((2 : ℚ) ^ (-biplexCoreBinPt c) : ℝ) := by
    have ht := fftBiplexEight_source_output_threshold 0
      (biplexMixedStageControl c shift t0 0 index) (by omega)
    change _ = (262140 / 131072 : ℝ) at ht
    rw [ht]
    change ‖biplexMixedObservedComplex c .roundInf .saturate X Y shift t0 0 0
      (biplexSwap 4 index 0).1 (biplexSwap 4 index 0).2‖ + _ ≤ _
    linarith
  constructor
  · exact biplexMixedOutputHeadroom_of_norms c .roundInf .saturate X Y shift
      t0 0 0 index (by decide) (by decide) hsum
  · intro h
    omega

private theorem fftBiplexEight_stage_one_norm
    (x : Bool → ℕ → ℕ) (t0 frame index port : ℕ)
    (hfit : ∀ pol n, n < 8 → x pol (t0 + 1 + 8 * frame + n) < 2 ^ 36)
    (hnorm : FftBiplexEightFrameInputNorm x t0 frame)
    (hi : 8 * frame ≤ index) (hi' : index < 8 * (frame + 1))
    (hp : port < 2) :
    ‖biplexMixedObservedComplex (fftBiplexCoreParams fftBiplexEightP)
      .roundInf .saturate
      (fbrPacked fftBiplexEightP (fftBiplexEightValues x) false)
      (fbrPacked fftBiplexEightP (fftBiplexEightValues x) true)
      (fun _ => 0) t0 0 1 index port‖ ≤
        (1 / 4 + 1 / 131072 : ℝ) := by
  let c := fftBiplexCoreParams fftBiplexEightP
  let X := fbrPacked fftBiplexEightP (fftBiplexEightValues x) false
  let Y := fbrPacked fftBiplexEightP (fftBiplexEightValues x) true
  let shift : ℕ → ℕ := fun _ => 0
  have hhead := fftBiplexEight_stage_one_headroom x t0 frame index hfit hnorm hi hi'
  have hstep := biplexMixedObservedComplex_norm_step c fftBiplexEight_core_domain
    .roundInf .saturate X Y shift t0 0 0 index port (by decide) (by decide)
    (by decide) hp hhead
  have hA := fftBiplexEight_predecessor_norm x t0 frame 0 index 0 (1 / 4 : ℝ)
    (by omega) (by omega) hi hi'
    (fun t r h0 h1 hr =>
      fftBiplexEight_stage0_norm_of_frame_input x t0 frame hfit hnorm t r h0 h1 hr)
  have hBraw := fftBiplexEight_predecessor_norm x t0 frame 0 index 1 (1 / 4 : ℝ)
    (by omega) (by omega) hi hi'
    (fun t r h0 h1 hr =>
      fftBiplexEight_stage0_norm_of_frame_input x t0 frame hfit hnorm t r h0 h1 hr)
  have hB : ‖biplexMixedStageTwiddled c .roundInf .saturate X Y shift t0 0 0 index‖ ≤
      (1 / 4 : ℝ) := by
    rw [biplexMixedStageTwiddled_pass c .roundInf .saturate X Y shift t0 0 index
      (by decide) (by decide)]
    exact hBraw
  have hscale := fftBiplexEight_source_scale 0 t0 index (by omega)
  rw [hscale, fftBiplexEight_numeric_lsb] at hstep
  change ‖biplexMixedObservedComplex c .roundInf .saturate X Y shift t0 0 0
    (biplexSwap (2 ^ (c.FFTSize - (0 + 1))) index 0).1
    (biplexSwap (2 ^ (c.FFTSize - (0 + 1))) index 0).2‖ ≤
      (1 / 4 : ℝ) at hA
  linarith

private theorem fftBiplexEight_stage_two_twiddle_norm
    (x : Bool → ℕ → ℕ) (t0 frame index : ℕ)
    (hfit : ∀ pol n, n < 8 → x pol (t0 + 1 + 8 * frame + n) < 2 ^ 36)
    (hnorm : FftBiplexEightFrameInputNorm x t0 frame)
    (hi : 8 * frame ≤ index) (hi' : index < 8 * (frame + 1)) :
    ‖biplexMixedStageTwiddled (fftBiplexCoreParams fftBiplexEightP)
      .roundInf .saturate
      (fbrPacked fftBiplexEightP (fftBiplexEightValues x) false)
      (fbrPacked fftBiplexEightP (fftBiplexEightValues x) true)
      (fun _ => 0) t0 0 1 index‖ ≤
      (1 / 4 + 2 / 131072 : ℝ) := by
  let c := fftBiplexCoreParams fftBiplexEightP
  let X := fbrPacked fftBiplexEightP (fftBiplexEightValues x) false
  let Y := fbrPacked fftBiplexEightP (fftBiplexEightValues x) true
  let shift : ℕ → ℕ := fun _ => 0
  have hBraw := fftBiplexEight_predecessor_norm x t0 frame 1 index 1
    (1 / 4 + 1 / 131072 : ℝ) (by omega) (by omega) hi hi'
    (fun t r h0 h1 hr => fftBiplexEight_stage_one_norm x t0 frame t r hfit hnorm
      h0 h1 hr)
  have herr := biplexMixedStageTwoError_bound c .roundInf .saturate X Y shift
    t0 0 index (by decide) (by decide)
  have hrot := biplexMixedStageTwiddled_two c .roundInf .saturate X Y shift
    t0 0 index (by decide) (by decide) (by decide) (by decide)
  have hcoeff : ‖biplexTwoCoefficient (biplexStageTwoSelect c index)‖ = 1 := by
    simp only [biplexTwoCoefficient]
    split_ifs <;> simp
  rw [hrot]
  rw [biplexCore_stage_binpt c 2 fftBiplexEight_core_domain.binpt_nonneg] at herr
  rw [fftBiplexEight_numeric_lsb] at herr
  have htriangle := norm_add_le
    (biplexTwoCoefficient (biplexStageTwoSelect c index) *
      biplexMixedObservedComplex c .roundInf .saturate X Y shift t0 0 1
        (biplexSwap (2 ^ (c.FFTSize - 2)) index 1).1
        (biplexSwap (2 ^ (c.FFTSize - 2)) index 1).2)
    (biplexMixedStageTwoError c .roundInf .saturate X Y shift t0 0 index)
  rw [norm_mul, hcoeff, one_mul] at htriangle
  change ‖biplexMixedObservedComplex c .roundInf .saturate X Y shift t0 0 1
    (biplexSwap (2 ^ (c.FFTSize - 2)) index 1).1
    (biplexSwap (2 ^ (c.FFTSize - 2)) index 1).2‖ ≤ _ at hBraw
  linarith

private theorem fftBiplexEight_stage_two_headroom
    (x : Bool → ℕ → ℕ) (t0 frame index : ℕ)
    (hfit : ∀ pol n, n < 8 → x pol (t0 + 1 + 8 * frame + n) < 2 ^ 36)
    (hnorm : FftBiplexEightFrameInputNorm x t0 frame)
    (hi : 8 * frame ≤ index) (hi' : index < 8 * (frame + 1)) :
    BiplexMixedStageOperandHeadroom (fftBiplexCoreParams fftBiplexEightP)
      .roundInf .saturate
      (fbrPacked fftBiplexEightP (fftBiplexEightValues x) false)
      (fbrPacked fftBiplexEightP (fftBiplexEightValues x) true)
      (fun _ => 0) t0 0 1 index := by
  let c := fftBiplexCoreParams fftBiplexEightP
  let X := fbrPacked fftBiplexEightP (fftBiplexEightValues x) false
  let Y := fbrPacked fftBiplexEightP (fftBiplexEightValues x) true
  let shift : ℕ → ℕ := fun _ => 0
  have hA := fftBiplexEight_predecessor_norm x t0 frame 1 index 0
    (1 / 4 + 1 / 131072 : ℝ) (by omega) (by omega) hi hi'
    (fun t r h0 h1 hr => fftBiplexEight_stage_one_norm x t0 frame t r hfit hnorm
      h0 h1 hr)
  have hB := fftBiplexEight_stage_two_twiddle_norm x t0 frame index hfit hnorm hi hi'
  have hsum :
      ‖biplexMixedObservedComplex c .roundInf .saturate X Y shift t0 0 1
        (biplexSwap (2 ^ (c.FFTSize - (1 + 1))) index 0).1
        (biplexSwap (2 ^ (c.FFTSize - (1 + 1))) index 0).2‖ +
      ‖biplexMixedStageTwiddled c .roundInf .saturate X Y shift t0 0 1 index‖ ≤
      (biplexOutputOperandHeadroom (fftStageNButterfly (biplexCoreStageParams c (1 + 1)))
        (biplexMixedStageControl c shift t0 1 index) : ℝ) *
        ((2 : ℚ) ^ (-biplexCoreBinPt c) : ℝ) := by
    have ht := fftBiplexEight_source_output_threshold 1
      (biplexMixedStageControl c shift t0 1 index) (by omega)
    change _ = (262140 / 131072 : ℝ) at ht
    rw [ht]
    change ‖biplexMixedObservedComplex c .roundInf .saturate X Y shift t0 0 1
      (biplexSwap 2 index 0).1 (biplexSwap 2 index 0).2‖ + _ ≤ _
    linarith
  constructor
  · exact biplexMixedOutputHeadroom_of_norms c .roundInf .saturate X Y shift
      t0 0 1 index (by decide) (by decide) hsum
  · intro h
    omega

/-- Within a selected fitted physical frame, the actual stage-two decoded
output remains at most one quarter plus five halves of one source LSB. -/
theorem fftBiplexEight_stage_two_norm_of_frame_input
    (x : Bool → ℕ → ℕ) (t0 frame index port : ℕ)
    (hfit : ∀ pol n, n < 8 → x pol (t0 + 1 + 8 * frame + n) < 2 ^ 36)
    (hnorm : FftBiplexEightFrameInputNorm x t0 frame)
    (hi : 8 * frame ≤ index) (hi' : index < 8 * (frame + 1))
    (hp : port < 2) :
    ‖biplexMixedObservedComplex (fftBiplexCoreParams fftBiplexEightP)
      .roundInf .saturate
      (fbrPacked fftBiplexEightP (fftBiplexEightValues x) false)
      (fbrPacked fftBiplexEightP (fftBiplexEightValues x) true)
      (fun _ => 0) t0 0 2 index port‖ ≤
        (1 / 4 + 5 / 262144 : ℝ) := by
  let c := fftBiplexCoreParams fftBiplexEightP
  let X := fbrPacked fftBiplexEightP (fftBiplexEightValues x) false
  let Y := fbrPacked fftBiplexEightP (fftBiplexEightValues x) true
  let shift : ℕ → ℕ := fun _ => 0
  have hhead := fftBiplexEight_stage_two_headroom x t0 frame index hfit hnorm hi hi'
  have hstep := biplexMixedObservedComplex_norm_step c fftBiplexEight_core_domain
    .roundInf .saturate X Y shift t0 0 1 index port (by decide) (by decide)
    (by decide) hp hhead
  have hA := fftBiplexEight_predecessor_norm x t0 frame 1 index 0
    (1 / 4 + 1 / 131072 : ℝ) (by omega) (by omega) hi hi'
    (fun t r h0 h1 hr => fftBiplexEight_stage_one_norm x t0 frame t r hfit hnorm
      h0 h1 hr)
  have hB := fftBiplexEight_stage_two_twiddle_norm x t0 frame index hfit hnorm hi hi'
  have hscale := fftBiplexEight_source_scale 1 t0 index (by omega)
  rw [hscale, fftBiplexEight_numeric_lsb] at hstep
  change ‖biplexMixedObservedComplex c .roundInf .saturate X Y shift t0 0 1
    (biplexSwap (2 ^ (c.FFTSize - (1 + 1))) index 0).1
    (biplexSwap (2 ^ (c.FFTSize - (1 + 1))) index 0).2‖ ≤ _ at hA
  linarith

private theorem fftBiplexEight_stage_three_table_headroom
    (x : Bool → ℕ → ℕ) (t0 frame index : ℕ)
    (hfit : ∀ pol n, n < 8 → x pol (t0 + 1 + 8 * frame + n) < 2 ^ 36)
    (hnorm : FftBiplexEightFrameInputNorm x t0 frame)
    (hi : 8 * frame ≤ index) (hi' : index < 8 * (frame + 1)) :
    BiplexMixedTablePredecessorHeadroom (fftBiplexCoreParams fftBiplexEightP)
      .roundInf .saturate
      (fbrPacked fftBiplexEightP (fftBiplexEightValues x) false)
      (fbrPacked fftBiplexEightP (fftBiplexEightValues x) true)
      (fun _ => 0) t0 0 2 index := by
  let c := fftBiplexCoreParams fftBiplexEightP
  let X := fbrPacked fftBiplexEightP (fftBiplexEightValues x) false
  let Y := fbrPacked fftBiplexEightP (fftBiplexEightValues x) true
  let shift : ℕ → ℕ := fun _ => 0
  have hBraw := fftBiplexEight_predecessor_norm x t0 frame 2 index 1
    (1 / 4 + 5 / 262144 : ℝ) (by omega) (by omega) hi hi'
    (fun t r h0 h1 hr => fftBiplexEight_stage_two_norm_of_frame_input x t0 frame t r hfit hnorm
      h0 h1 hr)
  have ht := fftBiplexEight_table_predecessor_threshold
  change _ = (131071 / 131072 : ℝ) at ht
  dsimp only [BiplexMixedTablePredecessorHeadroom]
  rw [ht]
  change ‖biplexPackedComplex (biplexCoreStageParams c 3).nInputs
    (biplexCoreStageParams c 3).inputBitWidth
    (fftStageNBinPt (biplexCoreStageParams c 3))
    (biplexLocalPairB (biplexCoreStageParams c 3)
      (biplexMixedLocalTrace c .roundInf .saturate X Y shift t0 2) index) 0‖ ≤ _
  rw [biplexMixedComplexPairB c .roundInf .saturate X Y shift t0 0 2 index
    (by decide) (by decide)]
  change ‖biplexMixedObservedComplex c .roundInf .saturate X Y shift t0 0 2
    (biplexSwap (2 ^ (c.FFTSize - (2 + 1))) index 1).1
    (biplexSwap (2 ^ (c.FFTSize - (2 + 1))) index 1).2‖ ≤ _
  exact le_trans hBraw (by norm_num)

private theorem fftBiplexEight_stage_three_twiddle_norm
    (x : Bool → ℕ → ℕ) (t0 frame index : ℕ)
    (hfit : ∀ pol n, n < 8 → x pol (t0 + 1 + 8 * frame + n) < 2 ^ 36)
    (hnorm : FftBiplexEightFrameInputNorm x t0 frame)
    (hi : 8 * frame ≤ index) (hi' : index < 8 * (frame + 1)) :
    ‖biplexMixedStageTwiddled (fftBiplexCoreParams fftBiplexEightP)
      .roundInf .saturate
      (fbrPacked fftBiplexEightP (fftBiplexEightValues x) false)
      (fbrPacked fftBiplexEightP (fftBiplexEightValues x) true)
      (fun _ => 0) t0 0 2 index‖ ≤
      (2 * (1 / 4 + 5 / 262144) + 1 / 131072 : ℝ) := by
  let c := fftBiplexCoreParams fftBiplexEightP
  let X := fbrPacked fftBiplexEightP (fftBiplexEightValues x) false
  let Y := fbrPacked fftBiplexEightP (fftBiplexEightValues x) true
  let shift : ℕ → ℕ := fun _ => 0
  have hBraw := fftBiplexEight_predecessor_norm x t0 frame 2 index 1
    (1 / 4 + 5 / 262144 : ℝ) (by omega) (by omega) hi hi'
    (fun t r h0 h1 hr => fftBiplexEight_stage_two_norm_of_frame_input x t0 frame t r hfit hnorm
      h0 h1 hr)
  have htable := fftBiplexEight_stage_three_table_headroom x t0 frame index
    hfit hnorm hi hi'
  have herr := biplexMixedStageTableError_nearest_of_predecessor_headroom c
    fftBiplexEight_core_domain .roundInf .saturate X Y shift t0 0 2 index
    (by decide) (by decide) (by decide) htable
  have hd := biplexCore_sync_stage_domain c fftBiplexEight_core_domain 3
    (by decide) (by decide)
  have hrot := biplexMixedStageTwiddled_table c .roundInf .saturate X Y shift
    t0 0 2 index hd (by omega) (by decide) (by decide)
  have hc : ‖biplexStageStoredCoefficient c 2 index‖ ≤ 2 :=
    biplexStageStoredCoefficient_coarse c 2 index (by decide)
  rw [hrot]
  rw [fftBiplexEight_numeric_lsb] at herr
  have htriangle := norm_add_le
    (biplexStageStoredCoefficient c 2 index *
      biplexMixedObservedComplex c .roundInf .saturate X Y shift t0 0 2
        (biplexSwap (2 ^ (c.FFTSize - (2 + 1))) index 1).1
        (biplexSwap (2 ^ (c.FFTSize - (2 + 1))) index 1).2)
    (biplexMixedStageTableError c .roundInf .saturate X Y shift t0 0 2 index)
  rw [norm_mul] at htriangle
  change ‖biplexMixedObservedComplex c .roundInf .saturate X Y shift t0 0 2
    (biplexSwap (2 ^ (c.FFTSize - (2 + 1))) index 1).1
    (biplexSwap (2 ^ (c.FFTSize - (2 + 1))) index 1).2‖ ≤ _ at hBraw
  have hmul := mul_le_mul hc hBraw (norm_nonneg _) (by positivity)
  linarith

private theorem fftBiplexEight_stage_three_headroom
    (x : Bool → ℕ → ℕ) (t0 frame index : ℕ)
    (hfit : ∀ pol n, n < 8 → x pol (t0 + 1 + 8 * frame + n) < 2 ^ 36)
    (hnorm : FftBiplexEightFrameInputNorm x t0 frame)
    (hi : 8 * frame ≤ index) (hi' : index < 8 * (frame + 1)) :
    BiplexMixedStageOperandHeadroom (fftBiplexCoreParams fftBiplexEightP)
      .roundInf .saturate
      (fbrPacked fftBiplexEightP (fftBiplexEightValues x) false)
      (fbrPacked fftBiplexEightP (fftBiplexEightValues x) true)
      (fun _ => 0) t0 0 2 index := by
  let c := fftBiplexCoreParams fftBiplexEightP
  let X := fbrPacked fftBiplexEightP (fftBiplexEightValues x) false
  let Y := fbrPacked fftBiplexEightP (fftBiplexEightValues x) true
  let shift : ℕ → ℕ := fun _ => 0
  have hA := fftBiplexEight_predecessor_norm x t0 frame 2 index 0
    (1 / 4 + 5 / 262144 : ℝ) (by omega) (by omega) hi hi'
    (fun t r h0 h1 hr => fftBiplexEight_stage_two_norm_of_frame_input x t0 frame t r hfit hnorm
      h0 h1 hr)
  have hB := fftBiplexEight_stage_three_twiddle_norm x t0 frame index
    hfit hnorm hi hi'
  have hsum :
      ‖biplexMixedObservedComplex c .roundInf .saturate X Y shift t0 0 2
        (biplexSwap (2 ^ (c.FFTSize - (2 + 1))) index 0).1
        (biplexSwap (2 ^ (c.FFTSize - (2 + 1))) index 0).2‖ +
      ‖biplexMixedStageTwiddled c .roundInf .saturate X Y shift t0 0 2 index‖ ≤
      (biplexOutputOperandHeadroom (fftStageNButterfly (biplexCoreStageParams c (2 + 1)))
        (biplexMixedStageControl c shift t0 2 index) : ℝ) *
        ((2 : ℚ) ^ (-biplexCoreBinPt c) : ℝ) := by
    have ht := fftBiplexEight_source_output_threshold 2
      (biplexMixedStageControl c shift t0 2 index) (by omega)
    change _ = (262140 / 131072 : ℝ) at ht
    rw [ht]
    change ‖biplexMixedObservedComplex c .roundInf .saturate X Y shift t0 0 2
      (biplexSwap 1 index 0).1 (biplexSwap 1 index 0).2‖ + _ ≤ _
    linarith
  constructor
  · exact biplexMixedOutputHeadroom_of_norms c .roundInf .saturate X Y shift
      t0 0 2 index (by decide) (by decide) hsum
  · intro _
    exact fftBiplexEight_stage_three_table_headroom x t0 frame index hfit hnorm hi hi'

/-- Every real source converter in the selected eight-sample physical frame
has sufficient operand headroom when the original fitted complex words have
norm at most one quarter. The actual stored-ROM norm bound is used at stage 3. -/
theorem fftBiplexEight_numeric_headroom_of_frame_input_norm
    (x : Bool → ℕ → ℕ) (t0 frame : ℕ)
    (hfit : ∀ pol n, n < 8 → x pol (t0 + 1 + 8 * frame + n) < 2 ^ 36)
    (hnorm : FftBiplexEightFrameInputNorm x t0 frame) :
    FftBiplexEightNumericHeadroom x t0 frame := by
  intro stage hs hstage
  have hstage' : stage = 1 ∨ stage = 2 ∨ stage = 3 := by
    change stage ≤ 3 at hstage
    omega
  rcases hstage' with h1 | h2 | h3
  · subst stage
    constructor
    · decide
    · intro j hj
      change j < 8 at hj
      simpa [fftBiplexCoreParams, fftBiplexEightP] using
        fftBiplexEight_stage_one_headroom x t0 frame (8 * frame + j)
        hfit hnorm (by omega) (by omega)
  · subst stage
    constructor
    · decide
    · intro j hj
      change j < 8 at hj
      simpa [fftBiplexCoreParams, fftBiplexEightP] using
        fftBiplexEight_stage_two_headroom x t0 frame (8 * frame + j)
        hfit hnorm (by omega) (by omega)
  · subst stage
    constructor
    · decide
    · intro j hj
      change j < 8 at hj
      simpa [fftBiplexCoreParams, fftBiplexEightP] using
        fftBiplexEight_stage_three_headroom x t0 frame (8 * frame + j)
        hfit hnorm (by omega) (by omega)

/-- Physical natural-order one-eighth forward DFT accuracy under only a
finite-frame source input norm bound. The ROM term is the actual stored
coefficient/root discrepancy weighted by the observed predecessor B. -/
theorem fftBiplexEight_sem_forward_dft_rom_max_of_frame_input_norm
    (fuel T t0 frame : ℕ) (x : Bool → ℕ → ℕ) (j : Fin 8) (odd : Bool)
    (hfit : ∀ pol n, n < 8 → x pol (t0 + 1 + 8 * frame + n) < 2 ^ 36)
    (ht : fbrOutputFrameStart fftBiplexEightP t0 + frame * 8 + j.val ≤ T)
    (hnorm : FftBiplexEightFrameInputNorm x t0 frame) :
    ∃ output : TV,
      ((Netlist.sem fuel (fftBiplex fftBiplexEightP) (fftBiplexEightInputs x T t0) T)[
        if odd then 2 else 1]?.bind
          (·[fbrOutputFrameStart fftBiplexEightP t0 + frame * 8 + j.val]?)).getD none =
        some output ∧
      output.ty = {w := 36} ∧
      ‖fftBiplexEightDecode output.bits - (1 / 8 : ℂ) *
        dft 8 (biplexForwardRoot 3)
          (fun n => fftBiplexEightDecode (x odd (t0 + 1 + 8 * frame + n))) j.val‖ ≤
        (1 / 2 : ℝ) * fftBiplexEightRomDiscrepancyMax x t0 frame +
          (1 / 32768 : ℝ) := by
  exact fftBiplexEight_sem_forward_dft_rom_max_plus_lsb fuel T t0 frame x j odd
    hfit ht (fftBiplexEight_numeric_headroom_of_frame_input_norm x t0 frame hfit hnorm)

end Casper.FFT
