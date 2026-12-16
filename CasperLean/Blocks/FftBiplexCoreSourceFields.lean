/- Actual source-wrapper bus-expand fields after the real unscrambler. -/
import CasperLean.Blocks.FftBiplexCoreSourceStreams
import CasperLean.Blocks.FftBiplexOutputFields

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The unchanged equal-field bus-expand child slices an actual source-bound
unscrambler word at the specified lane. Raw packed bits need not be fitted;
the physical child masks each output field to its declared width. -/
theorem fbsSplit_value (p : FftBiplexP) (core : Except String (Netlist BiplexNode))
    (ins : Array FbrStream) (T t lane : ℕ) (odd : Bool)
    (hb : 0<fftBiplexBusNum p) (hw : 0<fftBiplexOutputBits p)
    (hlane : lane<fftBiplexBusNum p) (ht : t≤T) (v : TV)
    (hv : v.ty.w=fftBiplexBusNum p*(2*fftBiplexOutputBits p))
    (hx : ((fbrAt (fbsUnscrambler p core ins T) T (if odd then 1 else 0))[t]?).getD none=some v) :
    ((fbrAt (fbsSplit p core ins T odd) T lane)[t]?).getD none=
      some ⟨{w:=2*fftBiplexOutputBits p},
        Casper.field (List.replicate (fftBiplexBusNum p) (2*fftBiplexOutputBits p)) v.bits lane⟩ := by
  let xs : Array FbrStream := #[fbrAt (fbsUnscrambler p core ins T) T (if odd then 1 else 0)]
  have hinput : (xs[0]?.bind (·[t]?)).getD none=some v := by simpa [xs] using hx
  have h := busExpandEqual_sem_value (fftBiplexBusNum p) (2*fftBiplexOutputBits p) 0 false
    hb (by omega) (by omega) lane 64 T t hlane ht xs v hv hinput
  change ((fbsSplit p core ins T odd)[lane]?.getD (Array.replicate (T+1) none))[t]?.getD none=_
  rw [run_sample_default]
  unfold fbsSplit fftBiplexSplit
  rw [run_lib_sample _ _ _ _ _ _ _ _ _ _ hlane]
  simpa [xs] using h

private theorem fbsData_position_bound (p : FftBiplexP) (stream port : ℕ)
    (hs : stream<p.nStreams) (hp : port<2*p.nInputs) :
    (stream*(2*p.nInputs)+port)/2<fftBiplexBusNum p := by
  have hm := Nat.mul_le_mul_right (2*p.nInputs) (show stream+1≤p.nStreams by omega)
  have hh : stream*(2*p.nInputs)+port<2*fftBiplexBusNum p := by
    simp only [fftBiplexBusNum]
    nlinarith
  omega

/-- The source's physical stream/port order selects parity for the true
unscrambler output and half its linear position for the bus-expand field. -/
theorem fbsSplit_physical_value (p : FftBiplexP) (core : Except String (Netlist BiplexNode))
    (ins : Array FbrStream) (T t stream port : ℕ)
    (hs : stream<p.nStreams) (hp : port<2*p.nInputs) (ht : t≤T)
    (hw : 0<fftBiplexOutputBits p) (v : TV)
    (hv : v.ty.w=fftBiplexBusNum p*(2*fftBiplexOutputBits p))
    (hx : ((fbrAt (fbsUnscrambler p core ins T) T
      (if (stream*(2*p.nInputs)+port)%2≠0 then 1 else 0))[t]?).getD none=some v) :
    ((fbrAt (fbsSplit p core ins T ((stream*(2*p.nInputs)+port)%2≠0)) T
      ((stream*(2*p.nInputs)+port)/2))[t]?).getD none=
      some ⟨{w:=2*fftBiplexOutputBits p},
        Casper.field (List.replicate (fftBiplexBusNum p) (2*fftBiplexOutputBits p))
          v.bits ((stream*(2*p.nInputs)+port)/2)⟩ := by
  have hb : 0<fftBiplexBusNum p := by
    have hni : 0<p.nInputs := by omega
    have hns : 0<p.nStreams := by omega
    exact Nat.mul_pos hni hns
  exact fbsSplit_value p core ins T t _ _ hb hw
    (fbsData_position_bound p stream port hs hp) ht v hv (by simpa using hx)

end Casper.Blocks
