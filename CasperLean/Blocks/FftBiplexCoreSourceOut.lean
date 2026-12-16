/- Physical cycle-level `out` results of the generated wrapper. -/
import CasperLean.Blocks.FftBiplexCoreSourceRun

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Input prefix constructed by the original `Netlist.out` implementation. -/
def fbsOutInputs (p : FftBiplexP) (core : Except String (Netlist BiplexNode)) (inp : ℕ → ℕ → Option TV) (T : ℕ) : Array FbrStream :=
  let nin := ((fftBiplexCoreSourceRaw p core).blocks.filterMap fun (_, prim) =>
    match prim with | .inport m => some m | _ => none).foldl max 0
  (List.range nin).toArray.map fun k => (List.range (T+1)).toArray.map fun t => inp (k+1) t

/-- Exact source sync sample using the actual `out` input prefix. -/
theorem fftBiplexCoreSourceRaw_out_sync (p : FftBiplexP) (core : Except String (Netlist BiplexNode)) (inp : ℕ → ℕ → Option TV)
    (fuel t : ℕ) (hb : 0<fftBiplexBusNum p) :
    (fftBiplexCoreSourceRaw p core).out inp fuel 1 t=
      ((fbrAt (fbsUnscrambler p core (fbsOutInputs p core inp t) t) t 2)[t]?).getD none := by
  change (((fftBiplexCoreSourceRaw p core).run (fbsOutInputs p core inp t) t)[0]?.bind (·[t]?)).getD none=_
  rw [fftBiplexCoreSourceRaw_run_sync p core _ t hb]
  rfl

/-- Exact source overflow sample using the actual `out` input prefix. -/
theorem fftBiplexCoreSourceRaw_out_overflow (p : FftBiplexP) (core : Except String (Netlist BiplexNode)) (inp : ℕ → ℕ → Option TV)
    (fuel t : ℕ) (hb : 0<fftBiplexBusNum p) :
    (fftBiplexCoreSourceRaw p core).out inp fuel (2+2*fftBiplexBusNum p) t=
      ((fbrAt (fbsCore p core (fbsOutInputs p core inp t) t) t 3)[t]?).getD none := by
  change (((fftBiplexCoreSourceRaw p core).run (fbsOutInputs p core inp t) t)[(2+2*fftBiplexBusNum p)-1]?.bind (·[t]?)).getD none=_
  rw [show 2+2*fftBiplexBusNum p-1=1+2*fftBiplexBusNum p by omega,
    fftBiplexCoreSourceRaw_run_overflow p core _ t hb]
  rfl

/-- Exact asynchronous valid sample using the actual `out` input prefix. -/
theorem fftBiplexCoreSourceRaw_out_valid (p : FftBiplexP) (core : Except String (Netlist BiplexNode)) (inp : ℕ → ℕ → Option TV)
    (fuel t : ℕ) (hb : 0<fftBiplexBusNum p) (ha : p.async=true) :
    (fftBiplexCoreSourceRaw p core).out inp fuel (3+2*fftBiplexBusNum p) t=
      ((fbrAt (fbsUnscrambler p core (fbsOutInputs p core inp t) t) t 3)[t]?).getD none := by
  change (((fftBiplexCoreSourceRaw p core).run (fbsOutInputs p core inp t) t)[(3+2*fftBiplexBusNum p)-1]?.bind (·[t]?)).getD none=_
  rw [show 3+2*fftBiplexBusNum p-1=2+2*fftBiplexBusNum p by omega,
    fftBiplexCoreSourceRaw_run_valid p core _ t hb ha]
  rfl

/-- Exact stream/lane data sample using the actual `out` input prefix. -/
theorem fftBiplexCoreSourceRaw_out_data (p : FftBiplexP) (core : Except String (Netlist BiplexNode)) (inp : ℕ → ℕ → Option TV)
    (fuel t s n : ℕ) (hs : s<p.nStreams) (hn : n<2*p.nInputs) :
    (fftBiplexCoreSourceRaw p core).out inp fuel (2+s*(2*p.nInputs)+n) t=
      ((fbrAt (fbsSplit p core (fbsOutInputs p core inp t) t ((s*(2*p.nInputs)+n)%2≠0)) t
        ((s*(2*p.nInputs)+n)/2))[t]?).getD none := by
  change (((fftBiplexCoreSourceRaw p core).run (fbsOutInputs p core inp t) t)[(2+s*(2*p.nInputs)+n)-1]?.bind (·[t]?)).getD none=_
  rw [show 2+s*(2*p.nInputs)+n-1=1+s*(2*p.nInputs)+n by omega,
    fftBiplexCoreSourceRaw_run_data p core _ t s n hs hn]
  rfl

end Casper.Blocks
