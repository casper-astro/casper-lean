import CasperLean.Migration.M2025a.InvertCircuit
import CasperLean.FFT.FftBiplexEightResolvedRom
namespace Casper.Migration.M2025a.InvertCapture
open Casper.FFT Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
def expectedNeg (word : Nat) := (negateValue 18 17 .saturate ⟨{w:=18,arith:=.signed,bp:=17},word⟩).bits
def circuit0 : InvertCircuit :=
  {bits := #[ (.mux .flag (.wordBit 0) (.mux (.or (.not (.or (.neg19Bit 17) (.neg19Bit 18))) (.and (.neg19Bit 17) (.neg19Bit 18))) (.mux (.neg19Bit 18) (.constant true) (.constant false)) (.neg19Bit 0))),
    (.mux .flag (.wordBit 1) (.mux (.or (.not (.or (.neg19Bit 17) (.neg19Bit 18))) (.and (.neg19Bit 17) (.neg19Bit 18))) (.mux (.neg19Bit 18) (.constant true) (.constant false)) (.neg19Bit 1))),
    (.mux .flag (.wordBit 2) (.mux (.or (.not (.or (.neg19Bit 17) (.neg19Bit 18))) (.and (.neg19Bit 17) (.neg19Bit 18))) (.mux (.neg19Bit 18) (.constant true) (.constant false)) (.neg19Bit 2))),
    (.mux .flag (.wordBit 3) (.mux (.or (.not (.or (.neg19Bit 17) (.neg19Bit 18))) (.and (.neg19Bit 17) (.neg19Bit 18))) (.mux (.neg19Bit 18) (.constant true) (.constant false)) (.neg19Bit 3))),
    (.mux .flag (.wordBit 4) (.mux (.or (.not (.or (.neg19Bit 17) (.neg19Bit 18))) (.and (.neg19Bit 17) (.neg19Bit 18))) (.mux (.neg19Bit 18) (.constant true) (.constant false)) (.neg19Bit 4))),
    (.mux .flag (.wordBit 5) (.mux (.or (.not (.or (.neg19Bit 17) (.neg19Bit 18))) (.and (.neg19Bit 17) (.neg19Bit 18))) (.mux (.neg19Bit 18) (.constant true) (.constant false)) (.neg19Bit 5))),
    (.mux .flag (.wordBit 6) (.mux (.or (.not (.or (.neg19Bit 17) (.neg19Bit 18))) (.and (.neg19Bit 17) (.neg19Bit 18))) (.mux (.neg19Bit 18) (.constant true) (.constant false)) (.neg19Bit 6))),
    (.mux .flag (.wordBit 7) (.mux (.or (.not (.or (.neg19Bit 17) (.neg19Bit 18))) (.and (.neg19Bit 17) (.neg19Bit 18))) (.mux (.neg19Bit 18) (.constant true) (.constant false)) (.neg19Bit 7))),
    (.mux .flag (.wordBit 8) (.mux (.or (.not (.or (.neg19Bit 17) (.neg19Bit 18))) (.and (.neg19Bit 17) (.neg19Bit 18))) (.mux (.neg19Bit 18) (.constant true) (.constant false)) (.neg19Bit 8))),
    (.mux .flag (.wordBit 9) (.mux (.or (.not (.or (.neg19Bit 17) (.neg19Bit 18))) (.and (.neg19Bit 17) (.neg19Bit 18))) (.mux (.neg19Bit 18) (.constant true) (.constant false)) (.neg19Bit 9))),
    (.mux .flag (.wordBit 10) (.mux (.or (.not (.or (.neg19Bit 17) (.neg19Bit 18))) (.and (.neg19Bit 17) (.neg19Bit 18))) (.mux (.neg19Bit 18) (.constant true) (.constant false)) (.neg19Bit 10))),
    (.mux .flag (.wordBit 11) (.mux (.or (.not (.or (.neg19Bit 17) (.neg19Bit 18))) (.and (.neg19Bit 17) (.neg19Bit 18))) (.mux (.neg19Bit 18) (.constant true) (.constant false)) (.neg19Bit 11))),
    (.mux .flag (.wordBit 12) (.mux (.or (.not (.or (.neg19Bit 17) (.neg19Bit 18))) (.and (.neg19Bit 17) (.neg19Bit 18))) (.mux (.neg19Bit 18) (.constant true) (.constant false)) (.neg19Bit 12))),
    (.mux .flag (.wordBit 13) (.mux (.or (.not (.or (.neg19Bit 17) (.neg19Bit 18))) (.and (.neg19Bit 17) (.neg19Bit 18))) (.mux (.neg19Bit 18) (.constant true) (.constant false)) (.neg19Bit 13))),
    (.mux .flag (.wordBit 14) (.mux (.or (.not (.or (.neg19Bit 17) (.neg19Bit 18))) (.and (.neg19Bit 17) (.neg19Bit 18))) (.mux (.neg19Bit 18) (.constant true) (.constant false)) (.neg19Bit 14))),
    (.mux .flag (.wordBit 15) (.mux (.or (.not (.or (.neg19Bit 17) (.neg19Bit 18))) (.and (.neg19Bit 17) (.neg19Bit 18))) (.mux (.neg19Bit 18) (.constant true) (.constant false)) (.neg19Bit 15))),
    (.mux .flag (.wordBit 16) (.mux (.or (.not (.or (.neg19Bit 17) (.neg19Bit 18))) (.and (.neg19Bit 17) (.neg19Bit 18))) (.mux (.neg19Bit 18) (.constant true) (.constant false)) (.neg19Bit 16))),
    (.mux .flag (.wordBit 17) (.mux (.or (.not (.or (.neg19Bit 17) (.neg19Bit 18))) (.and (.neg19Bit 17) (.neg19Bit 18))) (.mux (.neg19Bit 18) (.constant false) (.constant true)) (.neg19Bit 17))) ], kind := 1, init := 0, clock := 0, ce := true}
theorem circuit0_checked : circuit0.check = true := by decide +kernel
theorem circuit0_rom (address : Fin 4) (flag : Bool) :
    invertWord circuit0.bits (fftBiplexEightResolvedWords.getD address.val 0) flag =
      if flag then expectedNeg (fftBiplexEightResolvedWords.getD address.val 0)
      else fftBiplexEightResolvedWords.getD address.val 0 := by
  fin_cases address <;> cases flag <;> decide +kernel
theorem circuit0_minimum_saturates : invertWord circuit0.bits 131072 true = 131071 := by decide +kernel
#print axioms circuit0_rom
#print axioms circuit0_minimum_saturates
def circuit1 : InvertCircuit :=
  {bits := #[ (.mux .flag (.wordBit 0) (.mux (.or (.not (.or (.neg19Bit 17) (.neg19Bit 18))) (.and (.neg19Bit 17) (.neg19Bit 18))) (.mux (.neg19Bit 18) (.constant true) (.constant false)) (.neg19Bit 0))),
    (.mux .flag (.wordBit 1) (.mux (.or (.not (.or (.neg19Bit 17) (.neg19Bit 18))) (.and (.neg19Bit 17) (.neg19Bit 18))) (.mux (.neg19Bit 18) (.constant true) (.constant false)) (.neg19Bit 1))),
    (.mux .flag (.wordBit 2) (.mux (.or (.not (.or (.neg19Bit 17) (.neg19Bit 18))) (.and (.neg19Bit 17) (.neg19Bit 18))) (.mux (.neg19Bit 18) (.constant true) (.constant false)) (.neg19Bit 2))),
    (.mux .flag (.wordBit 3) (.mux (.or (.not (.or (.neg19Bit 17) (.neg19Bit 18))) (.and (.neg19Bit 17) (.neg19Bit 18))) (.mux (.neg19Bit 18) (.constant true) (.constant false)) (.neg19Bit 3))),
    (.mux .flag (.wordBit 4) (.mux (.or (.not (.or (.neg19Bit 17) (.neg19Bit 18))) (.and (.neg19Bit 17) (.neg19Bit 18))) (.mux (.neg19Bit 18) (.constant true) (.constant false)) (.neg19Bit 4))),
    (.mux .flag (.wordBit 5) (.mux (.or (.not (.or (.neg19Bit 17) (.neg19Bit 18))) (.and (.neg19Bit 17) (.neg19Bit 18))) (.mux (.neg19Bit 18) (.constant true) (.constant false)) (.neg19Bit 5))),
    (.mux .flag (.wordBit 6) (.mux (.or (.not (.or (.neg19Bit 17) (.neg19Bit 18))) (.and (.neg19Bit 17) (.neg19Bit 18))) (.mux (.neg19Bit 18) (.constant true) (.constant false)) (.neg19Bit 6))),
    (.mux .flag (.wordBit 7) (.mux (.or (.not (.or (.neg19Bit 17) (.neg19Bit 18))) (.and (.neg19Bit 17) (.neg19Bit 18))) (.mux (.neg19Bit 18) (.constant true) (.constant false)) (.neg19Bit 7))),
    (.mux .flag (.wordBit 8) (.mux (.or (.not (.or (.neg19Bit 17) (.neg19Bit 18))) (.and (.neg19Bit 17) (.neg19Bit 18))) (.mux (.neg19Bit 18) (.constant true) (.constant false)) (.neg19Bit 8))),
    (.mux .flag (.wordBit 9) (.mux (.or (.not (.or (.neg19Bit 17) (.neg19Bit 18))) (.and (.neg19Bit 17) (.neg19Bit 18))) (.mux (.neg19Bit 18) (.constant true) (.constant false)) (.neg19Bit 9))),
    (.mux .flag (.wordBit 10) (.mux (.or (.not (.or (.neg19Bit 17) (.neg19Bit 18))) (.and (.neg19Bit 17) (.neg19Bit 18))) (.mux (.neg19Bit 18) (.constant true) (.constant false)) (.neg19Bit 10))),
    (.mux .flag (.wordBit 11) (.mux (.or (.not (.or (.neg19Bit 17) (.neg19Bit 18))) (.and (.neg19Bit 17) (.neg19Bit 18))) (.mux (.neg19Bit 18) (.constant true) (.constant false)) (.neg19Bit 11))),
    (.mux .flag (.wordBit 12) (.mux (.or (.not (.or (.neg19Bit 17) (.neg19Bit 18))) (.and (.neg19Bit 17) (.neg19Bit 18))) (.mux (.neg19Bit 18) (.constant true) (.constant false)) (.neg19Bit 12))),
    (.mux .flag (.wordBit 13) (.mux (.or (.not (.or (.neg19Bit 17) (.neg19Bit 18))) (.and (.neg19Bit 17) (.neg19Bit 18))) (.mux (.neg19Bit 18) (.constant true) (.constant false)) (.neg19Bit 13))),
    (.mux .flag (.wordBit 14) (.mux (.or (.not (.or (.neg19Bit 17) (.neg19Bit 18))) (.and (.neg19Bit 17) (.neg19Bit 18))) (.mux (.neg19Bit 18) (.constant true) (.constant false)) (.neg19Bit 14))),
    (.mux .flag (.wordBit 15) (.mux (.or (.not (.or (.neg19Bit 17) (.neg19Bit 18))) (.and (.neg19Bit 17) (.neg19Bit 18))) (.mux (.neg19Bit 18) (.constant true) (.constant false)) (.neg19Bit 15))),
    (.mux .flag (.wordBit 16) (.mux (.or (.not (.or (.neg19Bit 17) (.neg19Bit 18))) (.and (.neg19Bit 17) (.neg19Bit 18))) (.mux (.neg19Bit 18) (.constant true) (.constant false)) (.neg19Bit 16))),
    (.mux .flag (.wordBit 17) (.mux (.or (.not (.or (.neg19Bit 17) (.neg19Bit 18))) (.and (.neg19Bit 17) (.neg19Bit 18))) (.mux (.neg19Bit 18) (.constant false) (.constant true)) (.neg19Bit 17))) ], kind := 1, init := 0, clock := 0, ce := true}
theorem circuit1_checked : circuit1.check = true := by decide +kernel
theorem circuit1_rom (address : Fin 4) (flag : Bool) :
    invertWord circuit1.bits (fftBiplexEightResolvedWords.getD address.val 0) flag =
      if flag then expectedNeg (fftBiplexEightResolvedWords.getD address.val 0)
      else fftBiplexEightResolvedWords.getD address.val 0 := by
  fin_cases address <;> cases flag <;> decide +kernel
theorem circuit1_minimum_saturates : invertWord circuit1.bits 131072 true = 131071 := by decide +kernel
#print axioms circuit1_rom
#print axioms circuit1_minimum_saturates
end Casper.Migration.M2025a.InvertCapture
