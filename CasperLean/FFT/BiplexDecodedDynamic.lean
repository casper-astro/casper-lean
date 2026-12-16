/- Exact dynamic normalization and per-field source selector before output conversion. -/
import CasperLean.FFT.BiplexDecodedOutput

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The widened source normalization integer; this keeps its real truncate/wrap
operations explicit until the source range proof removes them. -/
def biplexNormInteger (p : ButterflyP) (down : Bool) (z : ℤ) : ℤ :=
  biplexDecoded .wrap .truncate (butterflyArithmeticBWidth p+2)
    (p.binPtIn+if down then 1 else 0) (p.binPtIn+1) z

theorem biplexNormNow_decoded (p : ButterflyP) (down : Bool) (a b port i : ℕ)
    (hw : 0<p.inputBitWidth) (hp : port<2) (hi : i<2*p.nInputs) :
    ofBits true (butterflyArithmeticBWidth p+2)
      (field (butterflyDynamicMuxWidths p) (biplexNormNow p down a b).bits (port*(2*p.nInputs)+i))=
      biplexNormInteger p down (biplexArithmeticInteger p a b port i) := by
  have hj : port*(2*p.nInputs)+i<4*p.nInputs := by interval_cases port <;> omega
  have hn : 2*(2*p.nInputs)=4*p.nInputs := by omega
  unfold biplexNormNow butterflyDynamicNormLanes busConvertUniformRealLanes butterflyDynamicMuxWidths
  rw [hn]
  rw [biplexUniform_decoded _ _ _ _ _ _ _ _ _ hj]
  unfold biplexNormInteger
  congr 1
  have hf : field (List.replicate (4*p.nInputs) (butterflyArithmeticBWidth p+1))
      (if down then biplexConcatNow p a b%2^(4*p.nInputs*(butterflyArithmeticBWidth p+1))
        else biplexConcatNow p a b) (port*(2*p.nInputs)+i)=
      field (List.replicate (4*p.nInputs) (butterflyArithmeticBWidth p+1))
        (biplexConcatNow p a b) (port*(2*p.nInputs)+i) := by
    cases down
    · rfl
    · exact biplexField_mask _ _ _ _ hj
  rw [hf,biplexConcatNow_decoded p a b port i hw hp hi]

/-- Every lane's selector is the actual replicated Boolean shift word. -/
theorem biplexDynamicMuxNow_field (p : ButterflyP) (shift a b i : ℕ) (hs : shift<2) (hi : i<4*p.nInputs) :
    field (butterflyDynamicMuxWidths p)
      (biplexMuxNow 2 (butterflyDynamicMuxWidths p)
        ⟨{w:=4*p.nInputs},replicatedBits (4*p.nInputs) 1 shift⟩
        (fun k=>biplexNormNow p (k=1) a b)).bits i=
      field (butterflyDynamicMuxWidths p)
        (biplexNormNow p (shift=1) a b).bits i := by
  have hil : i<(butterflyDynamicMuxWidths p).length := by simpa [butterflyDynamicMuxWidths] using hi
  rw [biplexMuxNow,busMuxOutput_field _ _ _ _ _ _ _ hil]
  simp only [delayed,busMuxLaneBits,busMuxSelection,butterflyDynamicMuxWidths,List.length_replicate]
  have hc : clog2 2=1 := by decide
  rw [hc,replicatedBits_field _ _ _ _ (by simpa using hs) hi]
  rfl

/-- Actual dynamic output integer: the sampled selector chooses normalization
before the real final converter. No data-cycle substitution of shift is used. -/
theorem biplexDynamicNow_decoded (p : ButterflyP) (q : BusConvertQuant) (o : Ovf)
    (shift a b port i : ℕ) (hs : shift<2) (hw : 0<p.inputBitWidth) (hp : port<2) (hi : i<2*p.nInputs) :
    ofBits true p.inputBitWidth (field (List.replicate (4*p.nInputs) p.inputBitWidth)
      (biplexDynamicNow p q o shift a b).bits (port*(2*p.nInputs)+i))=
      biplexDecoded o q.mode p.inputBitWidth (p.binPtIn+1) p.binPtIn
        (biplexNormInteger p (shift=1) (biplexArithmeticInteger p a b port i)) := by
  have hj : port*(2*p.nInputs)+i<4*p.nInputs := by interval_cases port <;> omega
  unfold biplexDynamicNow butterflyDynamicLanes busConvertOfButterflyLanes
  change ofBits true p.inputBitWidth (field (List.replicate (4*p.nInputs) p.inputBitWidth)
    (biplexConvertNow (List.replicate (4*p.nInputs)
      (busConvertUniformLane (butterflyArithmeticBWidth p+2) p.inputBitWidth
        (p.binPtIn+1) p.binPtIn true true q o)) _).bits _)=_
  rw [biplexUniform_decoded _ _ _ _ _ _ _ _ _ hj]
  change biplexDecoded _ _ _ _ _ (ofBits true _ (field (butterflyDynamicMuxWidths p) _ _))=_
  rw [biplexDynamicMuxNow_field p shift a b _ hs hj,biplexNormNow_decoded p _ a b port i hw hp hi]

end Casper.FFT
