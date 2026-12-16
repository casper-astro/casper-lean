/- Original eight-point output wiring around an explicitly resolved core.
The interface premises below must be supplied by that actual core's execution. -/
import CasperLean.FFT.FftBiplexEightResolvedNumeric
import CasperLean.Blocks.FftBiplexCoreSourceUnscrambler
import CasperLean.Blocks.FftBiplexCoreSourceFields
import CasperLean.Blocks.FftBiplexCoreSourceRun

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The actual source core marker, preceding its first frame by one cycle. -/
def fftBiplexEightCoreMarker (t0 : ℕ) : ℕ :=
  t0+biplexCoreSyncLatency (fftBiplexCoreParams fftBiplexEightP) 3

/-- A composition interface for a concrete core's actual output streams and
retimed frame. No ideal FFT behavior or numerical bound is assumed. -/
structure FftBiplexEightResolvedCorePrefix (core : Except String (Netlist BiplexNode))
    (ins : Array FbrStream) (T t0 : ℕ) (x y : ℕ → ℕ) where
  a : ℕ → ℕ
  b : ℕ → ℕ
  aPresent : ∀ s≤T, ((fbrAt (fbsCore fftBiplexEightP core ins T) T 1)[s]?).getD none=
    some ⟨{w:=36},a s⟩
  bPresent : ∀ s≤T, ((fbrAt (fbsCore fftBiplexEightP core ins T) T 2)[s]?).getD none=
    some ⟨{w:=36},b s⟩
  syncPresent : ∀ s≤T, ((fbrAt (fbsCore fftBiplexEightP core ins T) T 0)[s]?).getD none=
    some (syncTV (syncImpulse (fftBiplexEightCoreMarker t0) s))
  aFrame : ∀ index, fftBiplexEightCoreMarker t0+1+index≤T →
    a (fftBiplexEightCoreMarker t0+1+index)=
      fftBiplexEightResolvedLocalTrace x y t0 3 index 0
  bFrame : ∀ index, fftBiplexEightCoreMarker t0+1+index≤T →
    b (fftBiplexEightCoreMarker t0+1+index)=
      fftBiplexEightResolvedLocalTrace x y t0 3 index 1

/-- Both real reorder paths and barrel switches select the source frame word
in natural-bin order, for any actual core satisfying the finite-prefix interface. -/
theorem fftBiplexEightResolvedOuter_unscramble
    (core : Except String (Netlist BiplexNode)) (ins : Array FbrStream)
    (T t0 frame : ℕ) (x y : ℕ → ℕ)
    (H : FftBiplexEightResolvedCorePrefix core ins T t0 x y)
    (j : Fin 8) (odd : Bool)
    (ht : fbrOutputFrameStart fftBiplexEightP t0+frame*8+j.val≤T) :
    ((fbrAt (fbsUnscrambler fftBiplexEightP core ins T) T (if odd then 1 else 0))[
      fbrOutputFrameStart fftBiplexEightP t0+frame*8+j.val]?).getD none=
      some ⟨{w:=36},biplexUnscrambleFrame 2
        (fftBiplexEightResolvedLocalTrace x y t0) frame j.val odd⟩ := by
  let marker := fftBiplexEightCoreMarker t0
  let idx := 4*(if odd then 1 else 0)+reverseBits 2 (j.val%4)
  have hidx : idx<8 := by
    have h := biplexOutputBin_lt 2 (j.val%4) (if odd then 1 else 0)
      (by cases odd <;> decide)
    simpa [idx,biplexOutputBin,Nat.mul_comm,Nat.add_comm] using h
  have htime : marker+1+(8*frame+idx)≤T := by
    have hh := ht
    change bcuOutputFrameStart (fftBiplexUnscramblerParams fftBiplexEightP) marker+
      frame*8+j.val≤T at hh
    dsimp [bcuOutputFrameStart,bcuReorderMarker,fftBiplexUnscramblerParams,fftBiplexEightP] at hh
    omega
  have h := fbsUnscrambler_index_history fftBiplexEightP core (by decide) rfl rfl
    ins T marker frame j (syncImpulse marker) H.a H.b
    H.aPresent H.bPresent H.syncPresent (by intro s hs hs'; rfl) odd ht
  dsimp only at h
  have hf : bcuInputFrame (fftBiplexUnscramblerParams fftBiplexEightP) marker frame
      H.a H.b idx (j.val/4)=
      fftBiplexEightResolvedLocalTrace x y t0 3 (8*frame+idx) (j.val/4) := by
    have hp : j.val/4=0 ∨ j.val/4=1 := by omega
    rcases hp with hp | hp
    · simpa [bcuInputFrame,fftBiplexUnscramblerParams,fftBiplexEightP,marker,hp,
        Nat.add_assoc,Nat.mul_comm] using H.aFrame (8*frame+idx) htime
    · simpa [bcuInputFrame,fftBiplexUnscramblerParams,fftBiplexEightP,marker,hp,
        Nat.add_assoc,Nat.mul_comm] using H.bFrame (8*frame+idx) htime
  change ((fbrAt (fbsUnscrambler fftBiplexEightP core ins T) T (if odd then 1 else 0))[
    fbrOutputFrameStart fftBiplexEightP t0+frame*8+j.val]?).getD none=
    some ⟨{w:=36},bcuInputFrame (fftBiplexUnscramblerParams fftBiplexEightP) marker frame
      H.a H.b idx (j.val/4)⟩ at h
  rw [hf] at h
  rw [biplexUnscrambleFrame_index 2 _ frame j.val j.isLt odd]
  simpa only [idx, Nat.reduceAdd, Nat.reducePow, Nat.add_assoc] using h

/-- The original physical splitter decodes to the resolved bit-level frame.
This theorem discharges all outer scheduler, reorder, barrel and port-order
work; the concrete core must still supply `H`. -/
theorem fftBiplexEightResolvedOuter_sem_natural_frame
    (core : Except String (Netlist BiplexNode))
    (d : FftBiplexCoreSourceRunDomain fftBiplexEightP core)
    (fuel : ℕ) (ins : Array FbrStream) (T t0 frame : ℕ) (x y : ℕ → ℕ)
    (H : FftBiplexEightResolvedCorePrefix core ins T t0 x y)
    (j : Fin 8) (odd : Bool)
    (ht : fbrOutputFrameStart fftBiplexEightP t0+frame*8+j.val≤T) :
    ∃ output : TV,
      ((Netlist.sem fuel (fftBiplexCoreSource fftBiplexEightP core) ins T)[
        if odd then 2 else 1]?.bind
          (·[fbrOutputFrameStart fftBiplexEightP t0+frame*8+j.val]?)).getD none=some output ∧
      output.ty={w:=36} ∧
      fftBiplexEightDecode output.bits=
        biplexUnscrambleFrame 2 (fftBiplexEightResolvedObserved x y t0) frame j.val odd := by
  let word : TV := ⟨{w:=36},biplexUnscrambleFrame 2
    (fftBiplexEightResolvedLocalTrace x y t0) frame j.val odd⟩
  let output : TV := ⟨{w:=36},Casper.field [36] word.bits 0⟩
  have hx := fftBiplexEightResolvedOuter_unscramble core ins T t0 frame x y H j odd ht
  refine ⟨output,?_,rfl,?_⟩
  · have hs := fbsSplit_value fftBiplexEightP core ins T _ 0 odd
      (by decide) (by decide) (by decide) ht word rfl hx
    have ho := fftBiplexCoreSource_sem_data fftBiplexEightP core d fuel ins T 0
      (if odd then 1 else 0) (by decide) (by cases odd <;> decide)
    have ho' : (Netlist.sem fuel (fftBiplexCoreSource fftBiplexEightP core) ins T)[
        if odd then 2 else 1]? =
        some (fbrAt (fbsSplit fftBiplexEightP core ins T odd) T 0) := by
      cases odd <;> simpa using ho
    rw [ho']
    change (fbrAt (fbsSplit fftBiplexEightP core ins T odd) T 0)[
      fbrOutputFrameStart fftBiplexEightP t0+frame*8+j.val]?.getD none=some output
    exact hs
  · have hd := fbrOutputDecode_field fftBiplexEightP word.bits 0 (by decide)
    have hu := biplexUnscrambleFrame_decode (fftBiplexCoreParams fftBiplexEightP) 0 2
      frame j.val (fftBiplexEightResolvedLocalTrace x y t0) odd
    change fftBiplexEightDecode (Casper.field [36] word.bits 0)=_
    change fftBiplexEightDecode (Casper.field [36] word.bits 0)=
      biplexDecodeComplex (fftBiplexCoreParams fftBiplexEightP) 0 3 word.bits at hd
    rw [hd]
    exact hu.symm

end Casper.FFT
