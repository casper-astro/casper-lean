/- The declared eight-point circuit with its recorded coefficient ROM. -/
import CasperLean.FFT.FftBiplexEightResolvedCore

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Execute the original outer initializer around the source core whose last
stage uses the declared ROM image. This does not assert that the opaque
floating-point coefficient generator produces that image. -/
def fftBiplexEightResolved : Except String (Netlist FftBiplexV) :=
  fftBiplexCoreSource fftBiplexEightP fftBiplexEightResolvedCore

/-- The concrete physical graph returned by the successful initializer. -/
def fftBiplexEightResolvedCircuit : Netlist FftBiplexV :=
  fftBiplexCoreSourceRaw fftBiplexEightP fftBiplexEightResolvedCore

/-- The actual source guards and child initialization all succeed. -/
theorem fftBiplexEightResolved_generate :
    fftBiplexEightResolved=.ok fftBiplexEightResolvedCircuit :=
  fftBiplexCoreSource_generate_raw fftBiplexEightP fftBiplexEightResolvedCore
    fftBiplexEightResolved_run_domain

/-- Source cleanup preserves this physical graph. -/
theorem fftBiplexEightResolvedCircuit_clean :
    fftBiplexEightResolvedCircuit.clean=fftBiplexEightResolvedCircuit :=
  fftBiplexCoreSourceRaw_clean fftBiplexEightP fftBiplexEightResolvedCore

/-- The generated semantics is the concrete graph's actual scheduler, for
arbitrary optional streams and changing types. -/
theorem fftBiplexEightResolved_sem_run (fuel : ℕ) (ins : Array FbrStream) (T : ℕ) :
    Netlist.sem fuel fftBiplexEightResolved ins T=fftBiplexEightResolvedCircuit.run ins T := by
  rw [fftBiplexEightResolved_generate]
  rfl

end Casper.FFT
