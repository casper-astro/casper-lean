/- The decoded source-local temporal recurrence, with physical control sampling. -/
import CasperLean.FFT.BiplexDecodedBounds

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The genuine sliced and fanout-delayed shift is Boolean even during fill. -/
theorem biplexLocalShift_lt (p : FftStageNP) (shift : ℕ → ℕ) (t : ℕ) :
    biplexLocalShift p shift t<2 := by
  unfold biplexLocalShift delayed
  split_ifs
  · exact Nat.mod_lt _ (by omega)
  · omega

/-- Decode one step of the actual retimed machine trace. The preceding pair is
selected by the proved source commutator, and the selector retains its exact
physical frame clock. B still uses the real pass, stage-two or table operation. -/
theorem biplexLocalTrace_step_algebra (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 k index port i : ℕ)
    (hw : 0<(biplexCoreStageParams p (k+1)).inputBitWidth)
    (hp : port<2) (hi : i<2*(biplexCoreStageParams p (k+1)).nInputs) :
    let sp := biplexCoreStageParams p (k+1)
    let bf := fftStageNButterfly sp
    let previous := biplexLocalTrace p q o x y shift t0 k
    let a := biplexLocalPairA sp previous index
    let b := biplexLocalPairB sp previous index
    let Bword := biplexLocalB sp q o index b
    let control := biplexLocalShift sp shift (fsdFrameStart sp (t0+biplexCoreSyncLatency p k)+index)
    biplexComponent (2*sp.nInputs) (biplexLocalComponentWidth sp) (fftStageNBinPt sp)
      (biplexLocalTrace p q o x y shift t0 (k+1) index port) i=
      biplexShiftScale (biplexOutputDown bf control)*
        (if port=0 then
          biplexComponent (2*sp.nInputs) sp.inputBitWidth (fftStageNBinPt sp) a i+
          biplexComponent (2*sp.nInputs) (butterflyArithmeticBWidth bf) (fftStageNBinPt sp) Bword i
         else
          biplexComponent (2*sp.nInputs) sp.inputBitWidth (fftStageNBinPt sp) a i-
          biplexComponent (2*sp.nInputs) (butterflyArithmeticBWidth bf) (fftStageNBinPt sp) Bword i)+
        biplexOutputResidual bf q o control (biplexArithmeticInteger bf a Bword port i) := by
  dsimp only
  exact biplexLocalNow_algebra _ q o index _ _ _ port i (biplexLocalShift_lt _ shift _) hw hp hi

/-- Source table stages of that same trace expose the exact encoded-ROM complex
product, followed by table conversion and output conversion residuals. -/
theorem biplexLocalTrace_table_step (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 k index port lane c : ℕ)
    (d : FftStageNSyncDistTableDomain (biplexCoreStageParams p (k+1)))
    (hp : port<2) (hl : lane<(biplexCoreStageParams p (k+1)).nInputs) (hc : c<2) :
    let sp := biplexCoreStageParams p (k+1)
    let bf := fftStageNButterfly sp
    let tp := butterflyTwiddleParams bf
    let previous := biplexLocalTrace p q o x y shift t0 k
    let a := biplexLocalPairA sp previous index
    let b := biplexLocalPairB sp previous index
    let control := biplexLocalShift sp shift (fsdFrameStart sp (t0+biplexCoreSyncLatency p k)+index)
    let coefficient := (biplexTableFrameCoefficient tp sp.FFTStage index).bits
    let A := biplexComponent (2*sp.nInputs) sp.inputBitWidth (fftStageNBinPt sp) a (2*lane+c)
    let B := biplexTableProductComponent tp coefficient b lane c+
      biplexTableResidual tp q o coefficient b (2*lane+c)
    biplexComponent (2*sp.nInputs) (biplexLocalComponentWidth sp) (fftStageNBinPt sp)
      (biplexLocalTrace p q o x y shift t0 (k+1) index port) (2*lane+c)=
      biplexShiftScale (biplexOutputDown bf control)*(if port=0 then A+B else A-B)+
      biplexOutputResidual bf q o control
        (biplexArithmeticInteger bf a (biplexLocalB sp q o index b) port (2*lane+c)) := by
  dsimp only
  exact biplexLocalNow_table_algebra _ d q o index _ _ _ port lane c
    (biplexLocalShift_lt _ shift _) hp hl hc

end Casper.FFT
