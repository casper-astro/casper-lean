/- Physical DFT correctness of the concrete eight-point recorded-ROM circuit. -/
import CasperLean.FFT.FftBiplexEightResolved
import CasperLean.FFT.FftBiplexEightResolvedCorePrefix
import CasperLean.FFT.FftBiplexEightResolvedOuterDft

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The actual generated circuit approximates one eighth of the forward DFT
in natural bin order. Only the selected input frame must fit 36-bit words and
have decoded complex norm at most one quarter. All source generation, child
execution, coefficient accuracy, headroom and output wiring are proved. -/
theorem fftBiplexEightResolved_sem_forward_dft_budget
    (x : Bool → ℕ → ℕ) (fuel T t0 frame : ℕ) (j : Fin 8) (odd : Bool)
    (hfit : ∀ pol n, n<8 → x pol (t0+1+8*frame+n)<2^36)
    (hnorm : FftBiplexEightFrameInputNorm x t0 frame)
    (ht : fbrOutputFrameStart fftBiplexEightP t0+frame*8+j.val≤T) :
    ∃ output : TV,
      ((Netlist.sem fuel fftBiplexEightResolved (fftBiplexEightInputs x T t0) T)[
        if odd then 2 else 1]?.bind
          (·[fbrOutputFrameStart fftBiplexEightP t0+frame*8+j.val]?)).getD none=some output ∧
      output.ty={w:=36} ∧
      ‖fftBiplexEightDecode output.bits-(1/8 : ℂ)*dft 8 (biplexForwardRoot 3)
        (fun n => fftBiplexEightDecode (x odd (t0+1+8*frame+n))) j.val‖ ≤
          (1114117/34359738368 : ℝ) := by
  exact fftBiplexEightResolvedOuter_sem_forward_dft fftBiplexEightResolvedCore
    fftBiplexEightResolved_run_domain x fuel T t0 frame j odd
    (fftBiplexEightResolved_core_prefix x T t0) hfit hnorm ht

/-- In particular, every natural-bin complex error is at most five source
LSBs (each LSB is 2⁻¹⁷), with no coefficient or child-behavior premise. -/
theorem fftBiplexEightResolved_sem_forward_dft_five_lsb
    (x : Bool → ℕ → ℕ) (fuel T t0 frame : ℕ) (j : Fin 8) (odd : Bool)
    (hfit : ∀ pol n, n<8 → x pol (t0+1+8*frame+n)<2^36)
    (hnorm : FftBiplexEightFrameInputNorm x t0 frame)
    (ht : fbrOutputFrameStart fftBiplexEightP t0+frame*8+j.val≤T) :
    ∃ output : TV,
      ((Netlist.sem fuel fftBiplexEightResolved (fftBiplexEightInputs x T t0) T)[
        if odd then 2 else 1]?.bind
          (·[fbrOutputFrameStart fftBiplexEightP t0+frame*8+j.val]?)).getD none=some output ∧
      output.ty={w:=36} ∧
      ‖fftBiplexEightDecode output.bits-(1/8 : ℂ)*dft 8 (biplexForwardRoot 3)
        (fun n => fftBiplexEightDecode (x odd (t0+1+8*frame+n))) j.val‖ ≤
          (5/131072 : ℝ) := by
  obtain ⟨output,hs,hw,herror⟩ :=
    fftBiplexEightResolved_sem_forward_dft_budget x fuel T t0 frame j odd hfit hnorm ht
  exact ⟨output,hs,hw,herror.trans (by norm_num)⟩

/-- The same rational bound on the actual one-based data port: even on port
two, odd on port three. This executes the concrete graph using `Netlist.out`. -/
theorem fftBiplexEightResolved_out_forward_dft_budget
    (x : Bool → ℕ → ℕ) (fuel t0 frame : ℕ) (j : Fin 8) (odd : Bool)
    (hfit : ∀ pol n, n<8 → x pol (t0+1+8*frame+n)<2^36)
    (hnorm : FftBiplexEightFrameInputNorm x t0 frame) :
    ∃ output : TV,
      fftBiplexEightResolvedCircuit.out (fftBiplexEightPortInput x t0)
        fuel (if odd then 3 else 2) (fbrOutputFrameStart fftBiplexEightP t0+frame*8+j.val)=
          some output ∧
      output.ty={w:=36} ∧
      ‖fftBiplexEightDecode output.bits-(1/8 : ℂ)*dft 8 (biplexForwardRoot 3)
        (fun n => fftBiplexEightDecode (x odd (t0+1+8*frame+n))) j.val‖ ≤
          (1114117/34359738368 : ℝ) := by
  exact fftBiplexEightResolvedOuter_out_forward_dft fftBiplexEightResolvedCore
    fftBiplexEightResolved_run_domain x fuel t0 frame j odd
    (fftBiplexEightResolved_core_prefix x
      (fbrOutputFrameStart fftBiplexEightP t0+frame*8+j.val) t0) hfit hnorm

/-- Five-LSB correctness of the real physical data output, with only the
selected input-frame fit and norm conditions. -/
theorem fftBiplexEightResolved_out_forward_dft_five_lsb
    (x : Bool → ℕ → ℕ) (fuel t0 frame : ℕ) (j : Fin 8) (odd : Bool)
    (hfit : ∀ pol n, n<8 → x pol (t0+1+8*frame+n)<2^36)
    (hnorm : FftBiplexEightFrameInputNorm x t0 frame) :
    ∃ output : TV,
      fftBiplexEightResolvedCircuit.out (fftBiplexEightPortInput x t0)
        fuel (if odd then 3 else 2) (fbrOutputFrameStart fftBiplexEightP t0+frame*8+j.val)=
          some output ∧
      output.ty={w:=36} ∧
      ‖fftBiplexEightDecode output.bits-(1/8 : ℂ)*dft 8 (biplexForwardRoot 3)
        (fun n => fftBiplexEightDecode (x odd (t0+1+8*frame+n))) j.val‖ ≤
          (5/131072 : ℝ) := by
  obtain ⟨output,hs,hw,herror⟩ :=
    fftBiplexEightResolved_out_forward_dft_budget x fuel t0 frame j odd hfit hnorm
  exact ⟨output,hs,hw,herror.trans (by norm_num)⟩

/-- Exact sync on every observed cycle, including startup, independent of
input fit or magnitude: one cycle before the first natural-bin output. -/
theorem fftBiplexEightResolved_sem_sync
    (x : Bool → ℕ → ℕ) (fuel T t0 t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel fftBiplexEightResolved (fftBiplexEightInputs x T t0) T)[0]?.bind
      (·[t]?)).getD none =
      some (syncTV (syncImpulse (fbrOutputFrameStart fftBiplexEightP t0-1) t)) := by
  exact fftBiplexEightResolvedOuter_sem_sync fftBiplexEightResolvedCore
    fftBiplexEightResolved_run_domain fuel _ T t0 (x false) (x true)
    (fftBiplexEightResolved_core_prefix x T t0) t ht

/-- The generated physical circuit's exact one-based sync port. -/
theorem fftBiplexEightResolved_out_sync
    (x : Bool → ℕ → ℕ) (fuel t0 t : ℕ) :
    fftBiplexEightResolvedCircuit.out (fftBiplexEightPortInput x t0) fuel 1 t =
      some (syncTV (syncImpulse (fbrOutputFrameStart fftBiplexEightP t0-1) t)) := by
  exact fftBiplexEightResolvedOuter_out_sync fftBiplexEightResolvedCore
    fftBiplexEightResolved_run_domain x fuel t0 t
    (fftBiplexEightResolved_core_prefix x t t0)

end Casper.FFT
