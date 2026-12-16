/- Actual source output splitter fields, with no assumed reorder permutation. -/
import CasperLean.Blocks.FftBiplexCoreFrame
import CasperLean.Blocks.BusExpandEqualRunProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The source output mask agrees with the last core stage's declared width. -/
theorem fbrCore_output_width (p : FftBiplexP) :
    biplexCoreStageWidth (fftBiplexCoreParams p) ((fftBiplexCoreParams p).FFTSize+1)=
      fftBiplexOutputBits p := by
  cases hp : p.bitgrowth <;>
    simp [biplexCoreStageWidth,fftBiplexCoreParams,fftBiplexOutputBits,hp,Nat.min_comm]

/-- Packed output width agrees with the actual equal-field splitter mask. -/
theorem fbrCore_output_packed_width (p : FftBiplexP) :
    fsdPackedWidth (biplexCoreStageParams (fftBiplexCoreParams p) ((fftBiplexCoreParams p).FFTSize+1))=
      fftBiplexBusNum p*(2*fftBiplexOutputBits p) := by
  change 2*(fftBiplexCoreParams p).nInputs*
    biplexCoreStageWidth (fftBiplexCoreParams p) ((fftBiplexCoreParams p).FFTSize+1)=_
  rw [fbrCore_output_width]
  simp only [fftBiplexCoreParams,fftBiplexBusNum]
  ring

/-- The established synchronous core domain implies positive source output fields. -/
theorem fbrOutputBits_pos (p : FftBiplexP) (d : BiplexCoreSyncDomain (fftBiplexCoreParams p)) :
    0<fftBiplexOutputBits p := by
  have h := biplexCore_stage_width_pos (fftBiplexCoreParams p)
    ((fftBiplexCoreParams p).FFTSize+1) (by omega) d.input_width_pos d.cap_pos
  simpa [fbrCore_output_width] using h

/-- A present width-correct unscrambler word is split by the real generated
bus-expand child. The raw word need not fit: each emitted slice masks its field. -/
theorem fbrSplit_value (p : FftBiplexP) (ins : Array FbrStream) (T t q : ℕ)
    (odd : Bool) (hb : 0<fftBiplexBusNum p) (hw : 0<fftBiplexOutputBits p)
    (hq : q<fftBiplexBusNum p) (ht : t≤T) (v : TV)
    (hv : v.ty.w=fftBiplexBusNum p*(2*fftBiplexOutputBits p))
    (hx : ((fbrAt (fbrUnscrambler p ins T) T (if odd then 1 else 0))[t]?).getD none=some v) :
    ((fbrAt (fbrSplit p ins T odd) T q)[t]?).getD none=
      some ⟨{w:=2*fftBiplexOutputBits p},
        Casper.field (List.replicate (fftBiplexBusNum p) (2*fftBiplexOutputBits p)) v.bits q⟩ := by
  let xs : Array FbrStream := #[fbrAt (fbrUnscrambler p ins T) T (if odd then 1 else 0)]
  have hinput : (xs[0]?.bind (·[t]?)).getD none=some v := by simpa [xs] using hx
  have h := busExpandEqual_sem_value (fftBiplexBusNum p) (2*fftBiplexOutputBits p) 0 false
    hb (by omega) (by omega) q 64 T t hq ht xs v hv hinput
  change ((fbrSplit p ins T odd)[q]?.getD (Array.replicate (T+1) none))[t]?.getD none=_
  rw [run_sample_default]
  unfold fbrSplit fftBiplexSplit
  rw [run_lib_sample _ _ _ _ _ _ _ _ _ _ hq]
  simpa [xs] using h

private theorem fbrData_position_bound (p : FftBiplexP) (s n : ℕ)
    (hs : s<p.nStreams) (hn : n<2*p.nInputs) :
    (s*(2*p.nInputs)+n)/2<fftBiplexBusNum p := by
  have hm := Nat.mul_le_mul_right (2*p.nInputs) (show s+1≤p.nStreams by omega)
  have hh : s*(2*p.nInputs)+n<2*fftBiplexBusNum p := by
    simp only [fftBiplexBusNum]
    nlinarith
  omega

/-- Each physical source output port returns its true field of the actual
unscrambler output, conditional only on that current packed word's width. -/
theorem fftBiplex_sem_data_field (p : FftBiplexP) (d : FftBiplexRunDomain p)
    (fuel : ℕ) (ins : Array FbrStream) (T t s n : ℕ)
    (hs : s<p.nStreams) (hn : n<2*p.nInputs) (ht : t≤T) (hw : 0<fftBiplexOutputBits p)
    (v : TV)
    (hv : v.ty.w=fftBiplexBusNum p*(2*fftBiplexOutputBits p))
    (hx : ((fbrAt (fbrUnscrambler p ins T) T (if (s*(2*p.nInputs)+n)%2≠0 then 1 else 0))[t]?).getD none=some v) :
    ((Netlist.sem fuel (fftBiplex p) ins T)[1+s*(2*p.nInputs)+n]?.bind (·[t]?)).getD none=
      some ⟨{w:=2*fftBiplexOutputBits p},
        Casper.field (List.replicate (fftBiplexBusNum p) (2*fftBiplexOutputBits p))
          v.bits ((s*(2*p.nInputs)+n)/2)⟩ := by
  rw [fftBiplex_sem_data p d fuel ins T s n hs hn]
  exact fbrSplit_value p ins T t _ _ (Nat.mul_pos d.inputs_pos d.streams_pos) hw
    (fbrData_position_bound p s n hs hn) ht v hv (by simpa using hx)

end Casper.Blocks
