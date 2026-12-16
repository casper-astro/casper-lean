/- Decode the fitted physical input words behind the source bus creators. -/
import CasperLean.FFT.FftBiplexCorrectness

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed Finset

/-- Signed complex interpretation of one original physical data-port word.
`lane` is the source bus-creator slot, whose physical port is selected by
`fbrBusSource`; the source's normalized input binary point is preserved. -/
def fbrInputWordComplex (p : FftBiplexP) (v : Bool → ℕ → ℕ → TV)
    (lane t0 pol sample : ℕ) : ℂ :=
  let odd := decide (pol ≠ 0)
  biplexPackedComplex 1 p.inputBitWidth (biplexCoreBinPt (fftBiplexCoreParams p))
    (v odd lane (t0 + 1 + sample)).bits 0

/-- Bus slot `stream*nInputs+local` is wired to the original physical even
or odd data port of that stream and local complex lane. -/
theorem fbrBusSource_stream_slot (p : FftBiplexP) (stream laneLocal : ℕ)
    (hlocal : laneLocal < p.nInputs) (odd : Bool) :
    fbrBusSource p (stream * p.nInputs + laneLocal) odd =
      (stream, 2 * laneLocal + if odd then 1 else 0) := by
  have hp : 0 < p.nInputs := by omega
  unfold fbrBusSource
  rw [Nat.add_comm (stream * p.nInputs) laneLocal,
    Nat.add_mul_div_right laneLocal stream hp,
    Nat.add_mul_mod_self_right]
  rw [Nat.div_eq_of_lt hlocal, Nat.mod_eq_of_lt hlocal]
  simp

/-- With fitted words at this clock, decoding a source packed bus lane equals
decoding the corresponding original physical input word. All other bus slots
must fit because the source bus creator concatenates raw bits without masking. -/
theorem fbrPhysicalComplex_eq_inputWord (p : FftBiplexP)
    (hc : p.bitgrowth = true → p.inputBitWidth ≤ p.maxBits)
    (v : Bool → ℕ → ℕ → TV) (lane t0 pol sample : ℕ)
    (hlane : lane < fftBiplexBusNum p)
    (hfit : ∀ odd j, j < fftBiplexBusNum p →
      (v odd j (t0 + 1 + sample)).bits < 2 ^ (2 * p.inputBitWidth)) :
    fbrPhysicalComplex p v lane t0 pol sample =
      fbrInputWordComplex p v lane t0 pol sample := by
  have hc' : (fftBiplexCoreParams p).bitgrowth = true →
      (fftBiplexCoreParams p).inputBitWidth ≤ (fftBiplexCoreParams p).maxBits := by
    simpa [fftBiplexCoreParams] using hc
  have hw := biplexCore_stage_width_one_of_cap (fftBiplexCoreParams p) hc'
  have hdecode (word : ℕ) :
      biplexDecodeComplex (fftBiplexCoreParams p) lane 0 word =
        biplexPackedComplex (fftBiplexBusNum p) p.inputBitWidth
          (biplexCoreBinPt (fftBiplexCoreParams p)) word lane := by
    simp only [biplexDecodeComplex, biplexPackedComplex, biplexComponent,
      biplexRatComplex, Nat.zero_add]
    rw [hw]
    rfl
  by_cases hpol : pol = 0
  · subst pol
    simp only [fbrPhysicalComplex, fbrInputWordComplex, ne_eq,
      not_true_eq_false, decide_false, ite_true]
    rw [hdecode, ← biplexPackedComplex_field (fftBiplexBusNum p)
      p.inputBitWidth (fbrPacked p v false (t0 + 1 + sample)) lane
      (biplexCoreBinPt (fftBiplexCoreParams p)) hlane]
    rw [fbrPacked_field p v false (t0 + 1 + sample) lane hlane (hfit false)]
  · simp only [fbrPhysicalComplex, fbrInputWordComplex, hpol,
      ite_false]
    have hbool : decide (pol ≠ 0) = true := by simp [hpol]
    rw [hbool]
    rw [hdecode, ← biplexPackedComplex_field (fftBiplexBusNum p)
      p.inputBitWidth (fbrPacked p v true (t0 + 1 + sample)) lane
      (biplexCoreBinPt (fftBiplexCoreParams p)) hlane]
    rw [fbrPacked_field p v true (t0 + 1 + sample) lane hlane (hfit true)]

/-- Fitting is required only at the original data-port clocks of this one
finite source frame; no fit is assumed for unrelated samples. -/
def FbrInputFrameFit (p : FftBiplexP) (v : Bool → ℕ → ℕ → TV)
    (t0 frame : ℕ) : Prop :=
  ∀ odd j n, j < fftBiplexBusNum p → n < 2 ^ p.FFTSize →
    (v odd j (t0 + 1 + 2 ^ p.FFTSize * frame + n)).bits <
      2 ^ (2 * p.inputBitWidth)

/-- On a fitted frame, the DFT input is the original physical word at each
source bus slot and clock, with the same normalized binary point. -/
theorem fbrPhysicalComplex_frame_dft_eq_inputWord (p : FftBiplexP)
    (hc : p.bitgrowth = true → p.inputBitWidth ≤ p.maxBits)
    (v : Bool → ℕ → ℕ → TV) (t0 frame lane pol bin : ℕ)
    (hlane : lane < fftBiplexBusNum p) (hfit : FbrInputFrameFit p v t0 frame)
    (ω : ℂ) :
    dft (2 ^ p.FFTSize) ω
        (fun n => fbrPhysicalComplex p v lane t0 pol (2 ^ p.FFTSize * frame + n)) bin =
      dft (2 ^ p.FFTSize) ω
        (fun n => fbrInputWordComplex p v lane t0 pol (2 ^ p.FFTSize * frame + n)) bin := by
  unfold dft
  apply sum_congr rfl
  intro n hn
  have hword := fbrPhysicalComplex_eq_inputWord p hc v lane t0 pol
    (2 ^ p.FFTSize * frame + n) hlane
      (by
        intro odd j hj
        simpa only [Nat.add_assoc] using hfit odd j n hj (mem_range.mp hn))
  simpa using congrArg (fun z : ℂ => z * ω ^ (n * bin)) hword

/-- The actual generated FFT output is a scaled forward DFT of the original
fitted physical input words, plus the unchanged exact source residual. The
additional fit premise covers only the selected finite input frame. -/
theorem fftBiplex_sem_forward_dft_input_words (p : FftBiplexP)
    (dr : FftBiplexRunDomain p) (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (hn : 3 ≤ p.FFTSize) (he : p.syncEnableDefault = true)
    (hc : p.bitgrowth = true → p.inputBitWidth ≤ p.maxBits)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization = twiddleGeneralQuantString q)
    (ho : p.overflow = twiddleGeneralOverflowString o)
    (fuel : ℕ) (ins : Array FbrStream) (T : ℕ) (tyShift : Ty)
    (v : Bool → ℕ → ℕ → TV) (shift : ℕ → ℕ) (t0 frame : ℕ)
    (j : Fin (2 ^ p.FFTSize)) (stream port : ℕ)
    (hs : stream < p.nStreams) (hp : port < 2 * p.nInputs)
    (H : FftBiplexPhysicalPrefix p ins T tyShift v shift (syncImpulse t0))
    (G : BiplexCoreSyncShiftDomain (fftBiplexCoreParams p) tyShift)
    (ht : fbrOutputFrameStart p t0 + frame * 2 ^ p.FFTSize + j.val ≤ T)
    (dynamic : ℕ → Bool) (hfit : FbrInputFrameFit p v t0 frame) :
    let c := fftBiplexCoreParams p
    let lane := (stream * (2 * p.nInputs) + port) / 2
    let out := decide ((stream * (2 * p.nInputs) + port) % 2 ≠ 0)
    let M := biplexMixedObservedComplex c q o (fbrPacked p v false)
      (fbrPacked p v true) shift t0 lane
    let ω := biplexForwardRoot p.FFTSize
    let gain := biplexSourceGain c dynamic
    ∃ output : TV,
      ((Netlist.sem fuel (fftBiplex p) ins T)[1 + stream * (2 * p.nInputs) + port]?.bind
        (·[fbrOutputFrameStart p t0 + frame * 2 ^ p.FFTSize + j.val]?)).getD none =
          some output ∧
      output.ty = {w := 2 * fftBiplexOutputBits p} ∧
      fbrOutputDecode p output.bits =
        (1 / 2 : ℂ) ^ (biplexSourceShiftCount c dynamic p.FFTSize) *
          dft (2 ^ p.FFTSize) ω
            (fun n => fbrInputWordComplex p v lane t0 (if out then 1 else 0)
              (2 ^ p.FFTSize * frame + n)) j.val +
        biplexScaledResidualTrace p.FFTSize 1 ω gain
          (biplexScaledObservedResidual p.FFTSize ω gain M)
          (2 ^ p.FFTSize * frame + 2 ^ (p.FFTSize - 1) *
            (if out then 1 else 0) +
            reverseBits (p.FFTSize - 1) (j.val % 2 ^ (p.FFTSize - 1)))
          (j.val / 2 ^ (p.FFTSize - 1)) := by
  obtain ⟨output, houtput, hty, hdecode⟩ :=
    fftBiplex_sem_forward_dft_error p dr d hn he hc q o hq ho fuel ins T
      tyShift v shift t0 frame j stream port hs hp H G ht dynamic
  refine ⟨output, houtput, hty, ?_⟩
  rw [hdecode]
  have hlane : (stream * (2 * p.nInputs) + port) / 2 < fftBiplexBusNum p :=
    fbrOutputLane_lt p stream port hs hp
  rw [fbrPhysicalComplex_frame_dft_eq_inputWord p hc v t0 frame
    ((stream * (2 * p.nInputs) + port) / 2)
    (if decide ((stream * (2 * p.nInputs) + port) % 2 ≠ 0) then 1 else 0)
    j.val hlane hfit (biplexForwardRoot p.FFTSize)]

/-- The same physical output has the existing finite source budget when its
DFT input is written directly as the fitted original physical words. -/
theorem fftBiplex_sem_forward_dft_input_words_budget (p : FftBiplexP)
    (dr : FftBiplexRunDomain p) (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (hn : 3 ≤ p.FFTSize) (he : p.syncEnableDefault = true)
    (hc : p.bitgrowth = true → p.inputBitWidth ≤ p.maxBits)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization = twiddleGeneralQuantString q)
    (ho : p.overflow = twiddleGeneralOverflowString o)
    (fuel : ℕ) (ins : Array FbrStream) (T : ℕ) (tyShift : Ty)
    (v : Bool → ℕ → ℕ → TV) (shift : ℕ → ℕ) (t0 frame : ℕ)
    (j : Fin (2 ^ p.FFTSize)) (stream port : ℕ)
    (hs : stream < p.nStreams) (hp : port < 2 * p.nInputs)
    (H : FftBiplexPhysicalPrefix p ins T tyShift v shift (syncImpulse t0))
    (G : BiplexCoreSyncShiftDomain (fftBiplexCoreParams p) tyShift)
    (ht : fbrOutputFrameStart p t0 + frame * 2 ^ p.FFTSize + j.val ≤ T)
    (dynamic : ℕ → Bool) (hfit : FbrInputFrameFit p v t0 frame) :
    let c := fftBiplexCoreParams p
    let lane := (stream * (2 * p.nInputs) + port) / 2
    let out := decide ((stream * (2 * p.nInputs) + port) % 2 ≠ 0)
    let ω := biplexForwardRoot p.FFTSize
    let gain := biplexSourceGain c dynamic
    let ε := fun k => biplexMixedFrameBudget c q o (fbrPacked p v false)
      (fbrPacked p v true) shift t0 lane frame k ω gain
    ∃ output : TV,
      ((Netlist.sem fuel (fftBiplex p) ins T)[1 + stream * (2 * p.nInputs) + port]?.bind
        (·[fbrOutputFrameStart p t0 + frame * 2 ^ p.FFTSize + j.val]?)).getD none =
          some output ∧
      output.ty = {w := 2 * fftBiplexOutputBits p} ∧
      ‖fbrOutputDecode p output.bits -
        (1 / 2 : ℂ) ^ (biplexSourceShiftCount c dynamic p.FFTSize) *
          dft (2 ^ p.FFTSize) ω
            (fun n => fbrInputWordComplex p v lane t0 (if out then 1 else 0)
              (2 ^ p.FFTSize * frame + n)) j.val‖ ≤
        biplexScaledBudget (biplexSourceGainBound c dynamic) ε p.FFTSize := by
  obtain ⟨output, houtput, hty, hbound⟩ :=
    fftBiplex_sem_forward_dft_source_budget p dr d hn he hc q o hq ho
      fuel ins T tyShift v shift t0 frame j stream port hs hp H G ht dynamic
  refine ⟨output, houtput, hty, ?_⟩
  rw [← fbrPhysicalComplex_frame_dft_eq_inputWord p hc v t0 frame
    ((stream * (2 * p.nInputs) + port) / 2)
    (if decide ((stream * (2 * p.nInputs) + port) % 2 ≠ 0) then 1 else 0)
    j.val (fbrOutputLane_lt p stream port hs hp) hfit
    (biplexForwardRoot p.FFTSize)]
  exact hbound

end Casper.FFT
