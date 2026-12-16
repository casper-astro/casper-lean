import CasperLean.FFT.FftBiplexEightResolvedCoefficientAccuracy

namespace Casper.Generated
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
open Casper.FFT Casper.Blocks Casper.HW Casper.HW.Netlist

/-- Only the two hexadecimal COE statements emitted by this tool version. -/
private def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat)
  else none

private def trim (cs : List Char) : List Char :=
  ((cs.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

private def hexWord (w : List Char) : Option Nat := do
  let cs := trim w
  guard (!cs.isEmpty)
  cs.foldlM (fun n c => do return 16 * n + (← hexDigit c)) 0

def readCoe (source : String) : Option (Array Nat) := do
  let [radix, image, rest] := source.toList.splitOn ';' | none
  guard ((trim rest).isEmpty)
  guard (trim radix = "memory_initialization_radix = 16".toList)
  let [key, values] := image.splitOn '=' | none
  guard (trim key = "memory_initialization_vector".toList)
  return (← (values.splitOn ',').mapM hexWord).toArray

def eightStage3 := readCoe (include_str "../../assurance/instances/casper_cert_fft8/sysgen/casper_cert_fft8_dist_mem_gen_i0_vivado.coe")
def sixteenStage3 := readCoe (include_str "../../assurance/instances/casper_cert_fft16/sysgen/casper_cert_fft16_dist_mem_gen_i0_vivado.coe")
def sixteenStage4 := readCoe (include_str "../../assurance/instances/casper_cert_fft16/sysgen/casper_cert_fft16_dist_mem_gen_i1_vivado.coe")

theorem eightStage3_eq : eightStage3 = some fftBiplexEightResolvedWords := by decide +kernel
theorem sixteenStage3_eq : sixteenStage3 = some fftBiplexEightResolvedWords := by decide +kernel
theorem sixteenStage4_eq : sixteenStage4 = some #[131071,121095,92682,50159,0,211985,169462,141049] := by decide +kernel

/-- The phase, sign reconstruction, field order and ideal-root error refer to
the image read from the actual eight-point COE text. -/
theorem eight_emitted_root (words : Array Nat) (ok : eightStage3 = some words) (index : Nat) :
    let phase := reverseBits 2 (index % 4)
    let packed := cosinRunSharedResolvedLookup fftBiplexEightResolvedCosinP words false phase * 2^18 +
      cosinRunSharedResolvedLookup fftBiplexEightResolvedCosinP words true phase
    ‖biplexPackedComplex 1 18 17 packed 0 -
      biplexStageRoot (fftBiplexCoreParams fftBiplexEightP) (biplexForwardRoot 3) 2 index‖ ≤
        (2/131072 : ℝ) := by
  rw [eightStage3_eq] at ok
  cases ok
  exact fftBiplexEightResolvedCoefficient_discrepancy index

end Casper.Generated
