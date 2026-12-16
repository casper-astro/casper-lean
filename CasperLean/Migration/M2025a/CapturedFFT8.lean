/- Capture-specific represented-cone certificate. HDL frontend remains external. -/
import CasperLean.Migration.M2025a.ReadCone
import CasperLean.Generated.EmittedCoefficients
namespace Casper.Migration.M2025a.Capture
open Casper.Migration.M2025a Casper.Generated Casper.FFT
def actualCoe := readCoe (include_str "../../../assurance/migration/m2025a/fft8/sysgen/casper_m2025a_fft8_dist_mem_gen_i0_vivado.coe")
theorem actualCoe_eq : actualCoe = some fftBiplexEightResolvedWords := by decide +kernel
def bank0 : Array ReadCone := #[
  (.fde 0 0 true (.srl 0 0 true 0 (.read false 0))),
  (.fde 0 0 true (.srl 0 0 true 0 (.read false 1))),
  (.fde 0 0 true (.srl 0 0 true 0 (.read false 2))),
  (.fde 0 0 true (.srl 0 0 true 0 (.read false 3))),
  (.fde 0 0 true (.srl 0 0 true 0 (.read false 4))),
  (.fde 0 0 true (.srl 0 0 true 0 (.read false 5))),
  (.fde 0 0 true (.srl 0 0 true 0 (.read false 6))),
  (.fde 0 0 true (.srl 0 0 true 0 (.read false 7))),
  (.fde 0 0 true (.srl 0 0 true 0 (.read false 8))),
  (.fde 0 0 true (.srl 0 0 true 0 (.read false 9))),
  (.fde 0 0 true (.srl 0 0 true 0 (.read false 10))),
  (.fde 0 0 true (.srl 0 0 true 0 (.read false 11))),
  (.fde 0 0 true (.srl 0 0 true 0 (.read false 12))),
  (.fde 0 0 true (.srl 0 0 true 0 (.read false 13))),
  (.fde 0 0 true (.srl 0 0 true 0 (.read false 14))),
  (.fde 0 0 true (.srl 0 0 true 0 (.read false 15))),
  (.fde 0 0 true (.srl 0 0 true 0 (.read false 16))),
  (.fde 0 0 true (.srl 0 0 true 0 (.read false 17)))]

theorem bank0_accepted (bit : Fin 18) :
    checkRead (bank0.getD bit.val (.read false 999)) false bit.val = true := by
  fin_cases bit <;> decide +kernel
theorem bank0_represented_sound (bit : Fin 18) (words : Array Nat)
    (a b : Nat → Nat) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t = true) (t : Nat) :
    (bank0.getD bit.val (.read false 999)).run words a b rise t =
    some (bitAt ((ReadPath.fde (.srl0 (.read false))).run words a b t) bit.val) := by
  exact ReadCone.decode_sound _ _ _ (checkRead_sound _ _ _ (bank0_accepted bit)) words a b rise clock0 t
#print axioms bank0_represented_sound
def bank1 : Array ReadCone := #[
  (.fde 0 0 true (.srl 0 0 true 0 (.read true 0))),
  (.fde 0 0 true (.srl 0 0 true 0 (.read true 1))),
  (.fde 0 0 true (.srl 0 0 true 0 (.read true 2))),
  (.fde 0 0 true (.srl 0 0 true 0 (.read true 3))),
  (.fde 0 0 true (.srl 0 0 true 0 (.read true 4))),
  (.fde 0 0 true (.srl 0 0 true 0 (.read true 5))),
  (.fde 0 0 true (.srl 0 0 true 0 (.read true 6))),
  (.fde 0 0 true (.srl 0 0 true 0 (.read true 7))),
  (.fde 0 0 true (.srl 0 0 true 0 (.read true 8))),
  (.fde 0 0 true (.srl 0 0 true 0 (.read true 9))),
  (.fde 0 0 true (.srl 0 0 true 0 (.read true 10))),
  (.fde 0 0 true (.srl 0 0 true 0 (.read true 11))),
  (.fde 0 0 true (.srl 0 0 true 0 (.read true 12))),
  (.fde 0 0 true (.srl 0 0 true 0 (.read true 13))),
  (.fde 0 0 true (.srl 0 0 true 0 (.read true 14))),
  (.fde 0 0 true (.srl 0 0 true 0 (.read true 15))),
  (.fde 0 0 true (.srl 0 0 true 0 (.read true 16))),
  (.fde 0 0 true (.srl 0 0 true 0 (.read true 17)))]

theorem bank1_accepted (bit : Fin 18) :
    checkRead (bank1.getD bit.val (.read false 999)) true bit.val = true := by
  fin_cases bit <;> decide +kernel
theorem bank1_represented_sound (bit : Fin 18) (words : Array Nat)
    (a b : Nat → Nat) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t = true) (t : Nat) :
    (bank1.getD bit.val (.read false 999)).run words a b rise t =
    some (bitAt ((ReadPath.fde (.srl0 (.read true))).run words a b t) bit.val) := by
  exact ReadCone.decode_sound _ _ _ (checkRead_sound _ _ _ (bank1_accepted bit)) words a b rise clock0 t
#print axioms bank1_represented_sound
#print axioms actualCoe_eq
end Casper.Migration.M2025a.Capture
