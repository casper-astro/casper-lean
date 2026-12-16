/- A concrete, declared ROM image for a resolved eight-point FFT model.
   These four integers were recorded by the Lean numerical probe
   /tmp/fft_eight_shared_ram_numeric_probe.lean (SHA-256
   078ba6445e94443a27d15d357a33148d0ae54432975b741f0d4fbcc6ee66f563).
   The source transcription corresponds to pinned MATLAB revision
   0b8150e7eac330f9a32a30974579a92c6bc01218. This artifact itself is
   an explicit circuit choice; it does not prove the opaque Float source
   generator computes these integers. -/
import CasperLean.Blocks.CosinRunSharedResolvedTiming
import CasperLean.FFT.FftBiplexEightSourceRamCertificate

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Four literal 18-bit words in shared half-cycle RAM address order. -/
def fftBiplexEightResolvedWords : Array ℕ := #[131071,92682,0,169462]

/-- The original stage-three shared-child parameters; the ROM is supplied
    separately, so no Float-generated memory contents are used below. -/
def fftBiplexEightResolvedCosinP : CosinP :=
  coeffGenStageSharedCosinP
    (twiddleGeneralCoeffParams
      (butterflyTwiddleParams
        (fftStageNButterfly
          (biplexCoreStageParams (fftBiplexCoreParams fftBiplexEightP) 3))))
    3 "distributed RAM"

def fftBiplexEightResolvedCosin : Netlist CS :=
  cosinRunSharedResolvedRaw fftBiplexEightResolvedCosinP true
    fftBiplexEightResolvedWords

theorem fftBiplexEightResolvedWords_shape :
    fftBiplexEightResolvedWords.size = 2 ^ fftBiplexEightResolvedCosinP.tableBits ∧
    fftBiplexEightResolvedCosinP.nBits = 18 := by
  decide

/-- Human-readable fixed-point RAM initializer matching the raw two's-complement
    payload, including the negative fourth entry and BP17 scale. -/
theorem fftBiplexEightResolved_initVector :
    cosinRunSharedResolvedInitStr fftBiplexEightResolvedCosinP
      fftBiplexEightResolvedWords = "[131071 92682 0 -92682]/2^17" := by
  decide

theorem fftBiplexEightResolvedWords_fitted (a : ℕ)
    (ha : a < fftBiplexEightResolvedWords.size) :
    fftBiplexEightResolvedWords[a] < 2 ^ fftBiplexEightResolvedCosinP.nBits := by
  have ha4 : a < 4 := by simpa [fftBiplexEightResolvedWords] using ha
  rw [fftBiplexEightResolvedWords_shape.2]
  interval_cases a <;> norm_num [fftBiplexEightResolvedWords]

/-- Physical cosine and negative-sine fields after the actual shared address and saturated
    sign reconstruction. Phase traversal is 0,2,1,3, not raw RAM order. -/
theorem fftBiplexEightResolvedLookup_fields :
    cosinRunSharedResolvedLookup fftBiplexEightResolvedCosinP
      fftBiplexEightResolvedWords false 0 = 131071 ∧
    cosinRunSharedResolvedLookup fftBiplexEightResolvedCosinP
      fftBiplexEightResolvedWords true 0 = 0 ∧
    cosinRunSharedResolvedLookup fftBiplexEightResolvedCosinP
      fftBiplexEightResolvedWords false 2 = 0 ∧
    cosinRunSharedResolvedLookup fftBiplexEightResolvedCosinP
      fftBiplexEightResolvedWords true 2 = 131073 ∧
    cosinRunSharedResolvedLookup fftBiplexEightResolvedCosinP
      fftBiplexEightResolvedWords false 1 = 92682 ∧
    cosinRunSharedResolvedLookup fftBiplexEightResolvedCosinP
      fftBiplexEightResolvedWords true 1 = 169462 ∧
    cosinRunSharedResolvedLookup fftBiplexEightResolvedCosinP
      fftBiplexEightResolvedWords false 3 = 169462 ∧
    cosinRunSharedResolvedLookup fftBiplexEightResolvedCosinP
      fftBiplexEightResolvedWords true 3 = 169462 := by
  decide

end Casper.FFT
