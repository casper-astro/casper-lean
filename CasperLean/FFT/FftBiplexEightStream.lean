/- Synchronous, continuously clocked epochs with one initial alignment pulse. -/
import CasperLean.FFT.FftBiplexEightResolvedCorrectness

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist

/-- Latency from input alignment to bin zero. The source formula includes
opaque Float fanout calculations, so preserve the term in kernel statements. -/
def eightEpochLatency : ℕ := fbrOutputFrameStart fftBiplexEightP 0

/-- Time translation of the scheduled first output. -/
theorem eightEpochStart (t0 : ℕ) : fbrOutputFrameStart fftBiplexEightP t0 = t0 + eightEpochLatency := by
  unfold eightEpochLatency fbrOutputFrameStart bcuOutputFrameStart bcuReorderMarker
  simp only [Nat.add_assoc, Nat.zero_add]

/-- The one-based data port produces the specified raw word on every clock after fill.
No amplitude, fit, or output-valid assumption is needed for the word relation. -/
theorem eightEpoch_word (x : Bool → ℕ → ℕ) (fuel t0 frame : ℕ) (j : Fin 8) (odd : Bool) :
    fftBiplexEightResolvedCircuit.out (fftBiplexEightPortInput x t0)
      fuel (if odd then 3 else 2) (t0 + eightEpochLatency + frame * 8 + j.val) =
      some ⟨{w := 36}, Casper.field [36] (biplexUnscrambleFrame 2
        (fftBiplexEightResolvedLocalTrace (x false) (x true) t0) frame j.val odd) 0⟩ := by
  rw [← eightEpochStart]
  let T := fbrOutputFrameStart fftBiplexEightP t0 + frame * 8 + j.val
  let ins := fftBiplexEightInputs x T t0
  let core := fftBiplexEightResolvedCore
  let word : TV := ⟨{w:=36}, biplexUnscrambleFrame 2
    (fftBiplexEightResolvedLocalTrace (x false) (x true) t0) frame j.val odd⟩
  have hu := fftBiplexEightResolvedOuter_unscramble core ins T t0 frame _ _
    (fftBiplexEightResolved_core_prefix x T t0) j odd (by rfl)
  have hs := fbsSplit_value fftBiplexEightP core ins T T 0 odd (by decide) (by decide)
    (by decide) (by rfl) word rfl hu
  have ho := fftBiplexCoreSource_sem_data fftBiplexEightP core fftBiplexEightResolved_run_domain
    fuel ins T 0 (if odd then 1 else 0) (by decide) (by cases odd <;> decide)
  have ho' : (Netlist.sem fuel (fftBiplexCoreSource fftBiplexEightP core) ins T)[
      if odd then 2 else 1]? = some (fbrAt (fbsSplit fftBiplexEightP core ins T odd) T 0) := by
    cases odd <;> simpa using ho
  unfold fftBiplexEightResolvedCircuit
  rw [fftBiplexEightResolvedOuter_out_eq_sem _ fftBiplexEightResolved_run_domain]
  have hi : (if odd then 3 else 2) - 1 = (if odd then 2 else 1) := by cases odd <;> rfl
  rw [hi]
  change (((Netlist.sem fuel (fftBiplexCoreSource fftBiplexEightP core) ins T)[
    if odd then 2 else 1]?.bind (·[T]?)).getD none) = _
  rw [ho']
  exact hs

/-- The inverse clock map is unique. Adjacent frames have no idle output slot. -/
theorem eightEpoch_slot (k f : ℕ) (j : Fin 8) :
    k = f * 8 + j.val ↔ f = k / 8 ∧ j.val = k % 8 := by omega

/-- Every clock in the post-fill epoch produces the specified lane's DFT bin.
The only numerical requirements concern the one input frame selected by that clock. -/
theorem eightEpoch_dft (x : Bool → ℕ → ℕ) (fuel t0 k : ℕ) (odd : Bool)
    (hfit : ∀ pol n, n < 8 → x pol (t0 + 1 + 8 * (k / 8) + n) < 2^36)
    (hnorm : FftBiplexEightFrameInputNorm x t0 (k / 8)) :
    ∃ out : TV, fftBiplexEightResolvedCircuit.out (fftBiplexEightPortInput x t0)
      fuel (if odd then 3 else 2) (t0 + eightEpochLatency + k) = some out ∧ out.ty = {w := 36} ∧
      ‖fftBiplexEightDecode out.bits - (1/8 : ℂ) * dft 8 (biplexForwardRoot 3)
        (fun n => fftBiplexEightDecode (x odd (t0+1+8*(k/8)+n))) (k%8)‖ ≤
      (1114117/34359738368 : ℝ) := by
  let j : Fin 8 := ⟨k%8, by omega⟩
  have h := fftBiplexEightResolved_out_forward_dft_budget x fuel t0 (k/8) j odd hfit hnorm
  rw [eightEpochStart, show t0+eightEpochLatency+k/8*8+j.val = t0+eightEpochLatency+k by dsimp [j]; omega] at h
  exact h

theorem eightEpoch_sync (x : Bool → ℕ → ℕ) (fuel t0 t : ℕ) :
    fftBiplexEightResolvedCircuit.out (fftBiplexEightPortInput x t0) fuel 1 t =
      some (syncTV (syncImpulse (t0+eightEpochLatency-1) t)) := by
  simpa only [eightEpochStart] using
    fftBiplexEightResolved_out_sync x fuel t0 t

/-- For S accepted samples per lane, with clocks provided for pipeline drain, exactly
the first 8*(S/8) output slots correspond to complete frames. S%8 trailing input
samples form no complete frame. A new epoch must independently meet startup assumptions. -/
theorem eightEpoch_complete (samples k : ℕ) :
    k < 8 * (samples / 8) ↔ 8 * (k / 8 + 1) ≤ samples := by omega

end Casper.FFT
