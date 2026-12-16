import CasperLean.FFT.FftBiplexSixteenCorrectness

namespace Casper.Migration.M2025aFFT16
open Casper.Blocks Casper.FFT Casper.HW Casper.HW.Netlist Casper.Fixed

def romStageTwiddle (stage : ℕ) : TwiddleP :=
  butterflyTwiddleParams (fftStageNButterfly
    (biplexCoreStageParams (fftBiplexCoreParams fftBiplexSixteenShiftedP) stage))

def selectedSharedCosin (stage : ℕ) : CosinP :=
  coeffGenStageSharedCosinP (twiddleGeneralCoeffParams (romStageTwiddle stage))
    stage "distributed RAM"

def romAddresses (stage : ℕ) (imag : Bool) : List ℕ :=
  (List.range (2^(stage-1))).map (cosinRunHalfAddress (selectedSharedCosin stage) imag)

def romFlags (stage : ℕ) (imag : Bool) : List ℕ :=
  (List.range (2^(stage-1))).map (cosinRunHalfFlagBit (selectedSharedCosin stage) imag)

theorem stage3_rom_addresses :
    romAddresses 3 false = [0,1,2,3] ∧
    romAddresses 3 true = [2,3,0,1] := by decide

theorem stage3_rom_flags :
    romFlags 3 false = [0,0,0,0] ∧
    romFlags 3 true = [0,0,1,1] := by decide

theorem stage4_rom_addresses :
    romAddresses 4 false = [0,1,2,3,4,5,6,7] ∧
    romAddresses 4 true = [4,5,6,7,0,1,2,3] := by decide

theorem stage4_rom_flags :
    romFlags 4 false = [0,0,0,0,0,0,0,0] ∧
    romFlags 4 true = [0,0,0,0,1,1,1,1] := by decide

#print axioms stage3_rom_addresses
#print axioms stage3_rom_flags
#print axioms stage4_rom_addresses
#print axioms stage4_rom_flags

-- Native observations of the actual existing source ROM generation.
-- These numeric arrays are not kernel theorems about Float computations.
#eval IO.println ("FFT16_STAGE3_SHARED_ROM " ++ toString (cosinRunSharedWords (selectedSharedCosin 3)))
#eval IO.println ("FFT16_STAGE4_SHARED_ROM " ++ toString (cosinRunSharedWords (selectedSharedCosin 4)))
#eval IO.println ("FFT16_STAGE3_ROM_COS_ADDRESS " ++ toString (romAddresses 3 false))
#eval IO.println ("FFT16_STAGE3_ROM_NEGSIN_ADDRESS " ++ toString (romAddresses 3 true))
#eval IO.println ("FFT16_STAGE3_ROM_COS_FLAGS " ++ toString (romFlags 3 false))
#eval IO.println ("FFT16_STAGE3_ROM_NEGSIN_FLAGS " ++ toString (romFlags 3 true))
#eval IO.println ("FFT16_STAGE4_ROM_COS_ADDRESS " ++ toString (romAddresses 4 false))
#eval IO.println ("FFT16_STAGE4_ROM_NEGSIN_ADDRESS " ++ toString (romAddresses 4 true))
#eval IO.println ("FFT16_STAGE4_ROM_COS_FLAGS " ++ toString (romFlags 4 false))
#eval IO.println ("FFT16_STAGE4_ROM_NEGSIN_FLAGS " ++ toString (romFlags 4 true))
end Casper.Migration.M2025aFFT16
