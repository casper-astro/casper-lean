import CasperLean.Migration.M2025a.Counter2
namespace Casper.Migration.M2025a.CounterCapture
open Casper.Migration.M2025a.Counter2
def physical_lo0 : Casper.Migration.M2025a.PhasePipe := (.reg 0 0 0 true (.reg 1 0 0 true (.reg 0 0 0 true (.comb (.input 0)))))
theorem physical_lo0_matches : physical_lo0 = PhaseCapture.lo0 := by decide +kernel
#print axioms physical_lo0_matches
def physical_hi0 : Casper.Migration.M2025a.PhasePipe := (.reg 0 0 0 true (.reg 1 0 0 true (.reg 0 0 0 true (.comb (.addBit (.constant false) (.constant false) (.constant false) (.input 1) (.constant false) (.constant false) 0)))))
theorem physical_hi0_matches : physical_hi0 = PhaseCapture.hi0 := by decide +kernel
#print axioms physical_hi0_matches
def physical_flag0 : Casper.Migration.M2025a.PhasePipe := (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.addBit (.constant false) (.constant false) (.constant false) (.input 1) (.constant false) (.constant false) 1)))))
theorem physical_flag0_matches : physical_flag0 = PhaseCapture.flag0 := by decide +kernel
#print axioms physical_flag0_matches
def physical_fullflag0 : Casper.Migration.M2025a.PhasePipe := (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.addBit (.constant false) (.constant false) (.constant false) (.input 1) (.constant false) (.constant false) 1)))))))
theorem physical_fullflag0_matches : physical_fullflag0 = PhaseCapture.fullflag0 := by decide +kernel
#print axioms physical_fullflag0_matches
def physical_lo1 : Casper.Migration.M2025a.PhasePipe := (.reg 0 0 0 true (.reg 1 0 0 true (.reg 0 0 0 true (.comb (.input 0)))))
theorem physical_lo1_matches : physical_lo1 = PhaseCapture.lo1 := by decide +kernel
#print axioms physical_lo1_matches
def physical_hi1 : Casper.Migration.M2025a.PhasePipe := (.reg 0 0 0 true (.reg 1 0 0 true (.reg 0 0 0 true (.comb (.addBit (.constant true) (.constant false) (.constant false) (.input 1) (.constant false) (.constant false) 0)))))
theorem physical_hi1_matches : physical_hi1 = PhaseCapture.hi1 := by decide +kernel
#print axioms physical_hi1_matches
def physical_flag1 : Casper.Migration.M2025a.PhasePipe := (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.addBit (.constant true) (.constant false) (.constant false) (.input 1) (.constant false) (.constant false) 1)))))
theorem physical_flag1_matches : physical_flag1 = PhaseCapture.flag1 := by decide +kernel
#print axioms physical_flag1_matches
def physical_fullflag1 : Casper.Migration.M2025a.PhasePipe := (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.addBit (.constant true) (.constant false) (.constant false) (.input 1) (.constant false) (.constant false) 1)))))))
theorem physical_fullflag1_matches : physical_fullflag1 = PhaseCapture.fullflag1 := by decide +kernel
#print axioms physical_fullflag1_matches
def config : Config := {width := 2, init := 0, clock := 0, clockPositive := true, enableSource := 0, enablePositive := true, resetPositive := true, resetValue := 0, resetAnd := true, resetCESource := 0, resetSyncSource := 0, resetMuxA := false, resetMuxB := true, addASigned := false, addBSigned := false, addAWidth := 2, addBWidth := 2, addYWidth := 2, increment := 1, thetaBits := [1, 0]}
theorem checked : config = canonical := by decide +kernel
theorem recurrence (sync ce : Nat → Bool) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (ceHigh : ∀ t, ce t=true) (t : Nat) :
    run config sync ce rise (t+1) = if sync t then 0 else (run config sync ce rise t+1)%4 := by
  rw [checked]; exact Counter2.recurrence sync ce rise clock0 ceHigh t
def generatedTheta (sync ce : Nat → Bool) (rise : Nat → Nat → Bool) (t : Nat) : Fin 4 :=
  ⟨thetaValue config sync ce rise t,by rw [checked,thetaValue_canonical]; exact (theta sync ce rise t).isLt⟩
theorem generatedTheta_eq (sync ce : Nat → Bool) (rise : Nat → Nat → Bool) (t : Nat) :
    generatedTheta sync ce rise t = theta sync ce rise t := by
  apply Fin.ext; simp only [generatedTheta,checked,thetaValue_canonical]
#print axioms recurrence
#print axioms generatedTheta_eq
end Casper.Migration.M2025a.CounterCapture
