/- Compose the recorded-ROM numerical bound with the actual output wiring. -/
import CasperLean.FFT.FftBiplexEightResolvedNumericDft
import CasperLean.FFT.FftBiplexEightResolvedOuterSync

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-- All numerical and outer-circuit obligations are discharged; the only
remaining composition interface is execution of the actual resolved core. -/
theorem fftBiplexEightResolvedOuter_sem_forward_dft
    (core : Except String (Netlist BiplexNode))
    (d : FftBiplexCoreSourceRunDomain fftBiplexEightP core)
    (x : Bool → ℕ → ℕ) (fuel T t0 frame : ℕ) (j : Fin 8) (odd : Bool)
    (H : FftBiplexEightResolvedCorePrefix core
      (fftBiplexEightInputs x T t0) T t0 (x false) (x true))
    (hfit : ∀ pol n, n<8 → x pol (t0+1+8*frame+n)<2^36)
    (hnorm : FftBiplexEightFrameInputNorm x t0 frame)
    (ht : fbrOutputFrameStart fftBiplexEightP t0+frame*8+j.val≤T) :
    ∃ output : TV,
      ((Netlist.sem fuel (fftBiplexCoreSource fftBiplexEightP core)
        (fftBiplexEightInputs x T t0) T)[if odd then 2 else 1]?.bind
          (·[fbrOutputFrameStart fftBiplexEightP t0+frame*8+j.val]?)).getD none=some output ∧
      output.ty={w:=36} ∧
      ‖fftBiplexEightDecode output.bits-(1/8 : ℂ)*dft 8 (biplexForwardRoot 3)
        (fun n => fftBiplexEightDecode (x odd (t0+1+8*frame+n))) j.val‖ ≤
          (1114117/34359738368 : ℝ) := by
  obtain ⟨output,hout,hty,hvalue⟩ := fftBiplexEightResolvedOuter_sem_natural_frame
    core d fuel _ T t0 frame (x false) (x true) H j odd ht
  refine ⟨output,hout,hty,?_⟩
  rw [hvalue]
  exact fftBiplexEightResolved_local_forward_dft x t0 frame j odd hfit hnorm

/-- Exact rational error budget on the real one-based physical output port,
ready for the concrete core's finite-prefix execution proof. -/
theorem fftBiplexEightResolvedOuter_out_forward_dft
    (core : Except String (Netlist BiplexNode))
    (d : FftBiplexCoreSourceRunDomain fftBiplexEightP core)
    (x : Bool → ℕ → ℕ) (fuel t0 frame : ℕ) (j : Fin 8) (odd : Bool)
    (H : FftBiplexEightResolvedCorePrefix core
      (fftBiplexEightInputs x (fbrOutputFrameStart fftBiplexEightP t0+frame*8+j.val) t0)
      (fbrOutputFrameStart fftBiplexEightP t0+frame*8+j.val) t0 (x false) (x true))
    (hfit : ∀ pol n, n<8 → x pol (t0+1+8*frame+n)<2^36)
    (hnorm : FftBiplexEightFrameInputNorm x t0 frame) :
    ∃ output : TV,
      (fftBiplexCoreSourceRaw fftBiplexEightP core).out (fftBiplexEightPortInput x t0)
        fuel (if odd then 3 else 2) (fbrOutputFrameStart fftBiplexEightP t0+frame*8+j.val)=
          some output ∧
      output.ty={w:=36} ∧
      ‖fftBiplexEightDecode output.bits-(1/8 : ℂ)*dft 8 (biplexForwardRoot 3)
        (fun n => fftBiplexEightDecode (x odd (t0+1+8*frame+n))) j.val‖ ≤
          (1114117/34359738368 : ℝ) := by
  rw [fftBiplexEightResolvedOuter_out_eq_sem core d]
  have h := fftBiplexEightResolvedOuter_sem_forward_dft core d x fuel _ t0 frame
    j odd H hfit hnorm (by rfl)
  cases odd <;> simpa using h

end Casper.FFT
