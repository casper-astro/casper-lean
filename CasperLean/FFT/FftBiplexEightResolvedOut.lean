/- Physical port interface for the concrete resolved eight-point FFT. -/
import CasperLean.FFT.FftBiplexEightResolvedOuter
import CasperLean.Blocks.FftBiplexCoreSourceOut

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-- One-based physical inputs: sync, unused shift, even data, odd data. -/
def fftBiplexEightPortInput (x : Bool → ℕ → ℕ) (t0 port t : ℕ) : Option TV :=
  match port with
  | 1 => some (syncTV (syncImpulse t0 t))
  | 2 => some ⟨{w:=3},0⟩
  | 3 => some ⟨{w:=36},x false t⟩
  | 4 => some ⟨{w:=36},x true t⟩
  | _ => none

/-- The actual graph's physical inputs construct exactly the finite prefix
used by the execution theorems, for any core in its original source slot. -/
theorem fftBiplexEightPortInput_prefix
    (core : Except String (Netlist BiplexNode)) (x : Bool → ℕ → ℕ) (T t0 : ℕ) :
    fbsOutInputs fftBiplexEightP core (fftBiplexEightPortInput x t0) T =
      fftBiplexEightInputs x T t0 := by
  change ((List.range 4).toArray.map fun k =>
    (List.range (T+1)).toArray.map fun t => fftBiplexEightPortInput x t0 (k+1) t)=_
  simp only [List.toArray_range]
  simp [show Array.range 4=#[0,1,2,3] by decide,
    fftBiplexEightPortInput, fftBiplexEightInputs]

/-- Cycle-level `out` is the same actual finite-prefix execution used by
`sem`, including the original physical port numbering. -/
theorem fftBiplexEightResolvedOuter_out_eq_sem
    (core : Except String (Netlist BiplexNode))
    (d : FftBiplexCoreSourceRunDomain fftBiplexEightP core)
    (x : Bool → ℕ → ℕ) (fuel t0 port t : ℕ) :
    (fftBiplexCoreSourceRaw fftBiplexEightP core).out
      (fftBiplexEightPortInput x t0) fuel port t =
      ((Netlist.sem fuel (fftBiplexCoreSource fftBiplexEightP core)
        (fftBiplexEightInputs x t t0) t)[port-1]?.bind (·[t]?)).getD none := by
  rw [fftBiplexCoreSource_sem_run fftBiplexEightP core d]
  change (((fftBiplexCoreSourceRaw fftBiplexEightP core).run
    (fbsOutInputs fftBiplexEightP core (fftBiplexEightPortInput x t0) t) t)[port-1]?.bind
      (·[t]?)).getD none=_
  rw [fftBiplexEightPortInput_prefix]

/-- Natural frequency-bin output on physical port two or three, with the
actual resolved core interface still explicit for composition. -/
theorem fftBiplexEightResolvedOuter_out_natural_frame
    (core : Except String (Netlist BiplexNode))
    (d : FftBiplexCoreSourceRunDomain fftBiplexEightP core)
    (x : Bool → ℕ → ℕ) (fuel t0 frame : ℕ) (j : Fin 8) (odd : Bool)
    (H : FftBiplexEightResolvedCorePrefix core
      (fftBiplexEightInputs x (fbrOutputFrameStart fftBiplexEightP t0+frame*8+j.val) t0)
      (fbrOutputFrameStart fftBiplexEightP t0+frame*8+j.val) t0 (x false) (x true)) :
    ∃ output : TV,
      (fftBiplexCoreSourceRaw fftBiplexEightP core).out (fftBiplexEightPortInput x t0)
        fuel (if odd then 3 else 2) (fbrOutputFrameStart fftBiplexEightP t0+frame*8+j.val)=
          some output ∧
      output.ty={w:=36} ∧
      fftBiplexEightDecode output.bits =
        biplexUnscrambleFrame 2 (fftBiplexEightResolvedObserved (x false) (x true) t0)
          frame j.val odd := by
  rw [fftBiplexEightResolvedOuter_out_eq_sem core d]
  have h := fftBiplexEightResolvedOuter_sem_natural_frame core d fuel _ _ t0 frame
    (x false) (x true) H j odd (by rfl)
  cases odd <;> simpa using h

end Casper.FFT
