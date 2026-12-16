import CasperLean.Migration.M2025a.ReadCone

namespace Casper.Migration.M2025a

def baselineCone (q : Bool) (bit : Nat) : ReadCone :=
  .fde 0 0 true (.srl 0 0 true 0 (.read q bit))

theorem baselineCone_accepted (q : Bool) (bit : Nat) :
    checkRead (baselineCone q bit) q bit = true := by
  cases q <;> simp [baselineCone, checkRead, ReadCone.decode]

-- These are checker theorems, not merely Python rejection tests.
theorem reject_nonzero_fde_init :
    checkRead (.fde 1 0 true (.srl 0 0 true 0 (.read false 0))) false 0 = false := by decide +kernel

theorem reject_nonzero_srl_init :
    checkRead (.fde 0 0 true (.srl 1 0 true 0 (.read false 0))) false 0 = false := by decide +kernel

theorem reject_disabled_fde :
    checkRead (.fde 0 0 false (.srl 0 0 true 0 (.read false 0))) false 0 = false := by decide +kernel

theorem reject_disabled_srl :
    checkRead (.fde 0 0 true (.srl 0 0 false 0 (.read false 0))) false 0 = false := by decide +kernel

theorem reject_other_clock :
    checkRead (.fde 0 1 true (.srl 0 0 true 0 (.read false 0))) false 0 = false := by decide +kernel

theorem reject_other_tap :
    checkRead (.fde 0 0 true (.srl 0 0 true 1 (.read false 0))) false 0 = false := by decide +kernel

theorem reject_port_swap : checkRead (baselineCone true 0) false 0 = false := by decide +kernel

theorem reject_bit_swap : checkRead (baselineCone false 1) false 0 = false := by decide +kernel

theorem reject_missing_register :
    checkRead (.srl 0 0 true 0 (.read false 0)) false 0 = false := by decide +kernel

theorem reject_extra_register :
    checkRead (.fde 0 0 true (baselineCone false 0)) false 0 = false := by decide +kernel

-- Observable counterexamples show why the rejected changes matter.
theorem nonzero_init_changes_startup :
    (ReadCone.fde 1 0 true (.srl 0 0 true 0 (.read false 0))).run
      #[1] (fun _ => 0) (fun _ => 0) (fun _ _ => true) 0 = some 1 ∧
    (baselineCone false 0).run #[1] (fun _ => 0) (fun _ => 0) (fun _ _ => true) 0 = some 0 := by
  simp [ReadCone.run, baselineCone, bitAt]

theorem port_swap_changes_output :
    (baselineCone true 0).run #[0,1] (fun _ => 0) (fun _ => 1) (fun _ _ => true) 2 = some 1 ∧
    (baselineCone false 0).run #[0,1] (fun _ => 0) (fun _ => 1) (fun _ _ => true) 2 = some 0 := by
  simp [ReadCone.run, baselineCone, bitAt]

#print axioms ReadCone.decode_sound
#print axioms checkedRead_matches_dpram
#print axioms baselineCone_accepted
#print axioms nonzero_init_changes_startup
#print axioms port_swap_changes_output

end Casper.Migration.M2025a
