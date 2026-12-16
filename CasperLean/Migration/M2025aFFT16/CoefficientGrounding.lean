import CasperLean.FFT.FftBiplexSixteenCorrectness

namespace Casper.Migration.M2025aFFT16
open Casper.Blocks Casper.FFT Casper.HW Casper.HW.Netlist Casper.Fixed

def selectedCore : BiplexCoreP := fftBiplexCoreParams fftBiplexSixteenShiftedP

def selectedTwiddle (stage : ℕ) : TwiddleP :=
  butterflyTwiddleParams (fftStageNButterfly (biplexCoreStageParams selectedCore stage))

def sourceAddress (stage index : ℕ) : ℕ :=
  reverseBits (stage-1)
    (index / 2 ^ ((selectedTwiddle stage).FFTSize-stage) % 2^(stage-1))

def sourceAddresses (stage : ℕ) : List ℕ :=
  (List.range 8).map (sourceAddress stage)

def sourceLookup (stage theta : ℕ) : ℕ :=
  (coeffGenStageDefaultLookup (twiddleGeneralCoeffParams (selectedTwiddle stage)) stage theta).bits

def sourceFrameWords (stage : ℕ) : List ℕ :=
  (List.range 8).map (fun index =>
    (biplexTableFrameCoefficient (selectedTwiddle stage) stage index).bits)

/-- Kernel equality to the existing selected source lookup definition.
No concrete Float-generated coefficient word is postulated. -/
theorem sourceFrameWords_eq_address_lookup (stage : ℕ) :
    sourceFrameWords stage = (sourceAddresses stage).map (sourceLookup stage) := by
  simp [sourceFrameWords, sourceAddresses, sourceAddress, sourceLookup,
    biplexTableFrameCoefficient, List.map_map]

/-- Complete eight-index source address map for stage three. -/
theorem stage3_addresses :
    sourceAddresses 3 = [0,0,2,2,1,1,3,3] := by decide

/-- Complete eight-index source address map for stage four. -/
theorem stage4_addresses :
    sourceAddresses 4 = [0,4,2,6,1,5,3,7] := by decide

theorem stage3_source_words :
    sourceFrameWords 3 = [0,0,2,2,1,1,3,3].map (sourceLookup 3) := by
  rw [sourceFrameWords_eq_address_lookup, stage3_addresses]

theorem stage4_source_words :
    sourceFrameWords 4 = [0,4,2,6,1,5,3,7].map (sourceLookup 4) := by
  rw [sourceFrameWords_eq_address_lookup, stage4_addresses]

/-- Exact integer components of the frozen deterministic toolflow stimulus. -/
def runtimeReal (lane t : ℕ) : ℤ :=
  ((103*t*t + (17+209*lane)*t + 613*lane) % 4093 : ℕ) - (2046 : ℤ)

def runtimeImag (lane t : ℕ) : ℤ :=
  ((47*t*t + (711-61*lane)*t + 901*lane) % 4091 : ℕ) - (2045 : ℤ)

/-- The chosen IQ stimulus satisfies the theorem's BP17 norm-one-eighth
integer inequality at every clock and each physical lane.
This lemma concerns raw IQ integers; packed complex decoding is a separate
existing packing definition, not silently replaced by a real-valued test. -/
theorem runtimeIQ_squared_radius (lane t : ℕ) :
    (runtimeReal lane t)^2 + (runtimeImag lane t)^2 ≤ (16384 : ℤ)^2 := by
  have hr := Nat.mod_lt (103*t*t + (17+209*lane)*t + 613*lane) (by decide : 0 < 4093)
  have hi := Nat.mod_lt (47*t*t + (711-61*lane)*t + 901*lane) (by decide : 0 < 4091)
  have hrange : -(2046 : ℤ) ≤ runtimeReal lane t ∧ runtimeReal lane t ≤ 2046 := by
    dsimp [runtimeReal]
    omega
  have hirange : -(2045 : ℤ) ≤ runtimeImag lane t ∧ runtimeImag lane t ≤ 2045 := by
    dsimp [runtimeImag]
    omega
  have hrr := mul_nonneg
    (show 0 ≤ runtimeReal lane t + 2046 by omega)
    (show 0 ≤ 2046 - runtimeReal lane t by omega)
  have hii := mul_nonneg
    (show 0 ≤ runtimeImag lane t + 2045 by omega)
    (show 0 ≤ 2045 - runtimeImag lane t by omega)
  nlinarith

def runtimePacked (lane t : ℕ) : ℕ :=
  (runtimeReal lane t % 262144).toNat * 262144 +
    (runtimeImag lane t % 262144).toNat

/-- The same exact mod-packed IQ word fits the physical36-bit gateway. -/
theorem runtimePacked_fit (lane t : ℕ) : runtimePacked lane t < 2^36 := by
  have hr0 := Int.emod_nonneg (runtimeReal lane t) (by decide : (262144 : ℤ) ≠ 0)
  have hr1 := Int.emod_lt_of_pos (runtimeReal lane t) (by decide : (0 : ℤ) < 262144)
  have hi0 := Int.emod_nonneg (runtimeImag lane t) (by decide : (262144 : ℤ) ≠ 0)
  have hi1 := Int.emod_lt_of_pos (runtimeImag lane t) (by decide : (0 : ℤ) < 262144)
  unfold runtimePacked
  norm_num
  omega

#print axioms runtimeIQ_squared_radius
#print axioms runtimePacked_fit

#print axioms sourceFrameWords_eq_address_lookup
#print axioms stage3_addresses
#print axioms stage4_addresses
#print axioms stage3_source_words
#print axioms stage4_source_words

-- Native observations only: these concrete words use the existing source's
-- Float-generated ROM/sign reconstruction. The numeric outputs are NOT a
-- kernel theorem about those words or their root-of-unity error.
#eval IO.println ("FFT16_STAGE3_ADDRESSES " ++ toString (sourceAddresses 3))
#eval IO.println ("FFT16_STAGE4_ADDRESSES " ++ toString (sourceAddresses 4))
#eval IO.println ("FFT16_STAGE3_LOOKUP " ++ toString ((List.range 4).map (sourceLookup 3)))
#eval IO.println ("FFT16_STAGE4_LOOKUP " ++ toString ((List.range 8).map (sourceLookup 4)))
#eval IO.println ("FFT16_STAGE3_WORDS " ++ toString (sourceFrameWords 3))
#eval IO.println ("FFT16_STAGE4_WORDS " ++ toString (sourceFrameWords 4))
#eval IO.println ("FFT16_FIRST_DATA_FROM_T0_ZERO " ++ toString (fbrOutputFrameStart fftBiplexSixteenShiftedP 0))
end Casper.Migration.M2025aFFT16
