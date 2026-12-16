/- Physical cycle-level `out` results of the generated wrapper. -/
import CasperLean.Blocks.FftBiplexRunOutput

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Input prefix constructed by the original `Netlist.out` implementation. -/
def fbrOutInputs (p : FftBiplexP) (inp : ℕ → ℕ → Option TV) (T : ℕ) : Array FbrStream :=
  let nin := ((fftBiplexRaw p).blocks.filterMap fun (_, prim) =>
    match prim with | .inport m => some m | _ => none).foldl max 0
  (List.range nin).toArray.map fun k => (List.range (T+1)).toArray.map fun t => inp (k+1) t

/-- Exact source sync sample using the actual `out` input prefix. -/
theorem fftBiplexRaw_out_sync (p : FftBiplexP) (inp : ℕ → ℕ → Option TV)
    (fuel t : ℕ) (hb : 0<fftBiplexBusNum p) :
    (fftBiplexRaw p).out inp fuel 1 t=
      ((fbrAt (fbrUnscrambler p (fbrOutInputs p inp t) t) t 2)[t]?).getD none := by
  change (((fftBiplexRaw p).run (fbrOutInputs p inp t) t)[0]?.bind (·[t]?)).getD none=_
  rw [fftBiplexRaw_run_sync p _ t hb]
  rfl

/-- Exact source overflow sample using the actual `out` input prefix. -/
theorem fftBiplexRaw_out_overflow (p : FftBiplexP) (inp : ℕ → ℕ → Option TV)
    (fuel t : ℕ) (hb : 0<fftBiplexBusNum p) :
    (fftBiplexRaw p).out inp fuel (2+2*fftBiplexBusNum p) t=
      ((fbrAt (fbrCore p (fbrOutInputs p inp t) t) t 3)[t]?).getD none := by
  change (((fftBiplexRaw p).run (fbrOutInputs p inp t) t)[(2+2*fftBiplexBusNum p)-1]?.bind (·[t]?)).getD none=_
  rw [show 2+2*fftBiplexBusNum p-1=1+2*fftBiplexBusNum p by omega,
    fftBiplexRaw_run_overflow p _ t hb]
  rfl

/-- Exact asynchronous valid sample using the actual `out` input prefix. -/
theorem fftBiplexRaw_out_valid (p : FftBiplexP) (inp : ℕ → ℕ → Option TV)
    (fuel t : ℕ) (hb : 0<fftBiplexBusNum p) (ha : p.async=true) :
    (fftBiplexRaw p).out inp fuel (3+2*fftBiplexBusNum p) t=
      ((fbrAt (fbrUnscrambler p (fbrOutInputs p inp t) t) t 3)[t]?).getD none := by
  change (((fftBiplexRaw p).run (fbrOutInputs p inp t) t)[(3+2*fftBiplexBusNum p)-1]?.bind (·[t]?)).getD none=_
  rw [show 3+2*fftBiplexBusNum p-1=2+2*fftBiplexBusNum p by omega,
    fftBiplexRaw_run_valid p _ t hb ha]
  rfl

/-- Exact stream/lane data sample using the actual `out` input prefix. -/
theorem fftBiplexRaw_out_data (p : FftBiplexP) (inp : ℕ → ℕ → Option TV)
    (fuel t s n : ℕ) (hs : s<p.nStreams) (hn : n<2*p.nInputs) :
    (fftBiplexRaw p).out inp fuel (2+s*(2*p.nInputs)+n) t=
      ((fbrAt (fbrSplit p (fbrOutInputs p inp t) t ((s*(2*p.nInputs)+n)%2≠0)) t
        ((s*(2*p.nInputs)+n)/2))[t]?).getD none := by
  change (((fftBiplexRaw p).run (fbrOutInputs p inp t) t)[(2+s*(2*p.nInputs)+n)-1]?.bind (·[t]?)).getD none=_
  rw [show 2+s*(2*p.nInputs)+n-1=1+s*(2*p.nInputs)+n by omega,
    fftBiplexRaw_run_data p _ t s n hs hn]
  rfl

end Casper.Blocks
