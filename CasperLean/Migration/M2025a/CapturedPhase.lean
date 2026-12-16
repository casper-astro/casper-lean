import CasperLean.Migration.M2025a.PhasePipeline
import CasperLean.FFT.FftBiplexEightResolvedRom
import CasperLean.Blocks.CosinRunSharedRam
namespace Casper.Migration.M2025a.PhaseCapture
open Casper.Blocks Casper.FFT Casper.HW Casper.HW.Netlist
def p := fftBiplexEightResolvedCosinP
theorem addressLatency : cosinRunAddressLatency p = 3 := by decide +kernel
def lo0 : PhasePipe := (.reg 0 0 0 true (.reg 1 0 0 true (.reg 0 0 0 true (.comb (.input 0)))))
def lo0Comb : PhaseBit := (.input 0)
theorem lo0_checked : lo0.decode = some (3,lo0Comb) := by decide +kernel
def hi0 : PhasePipe := (.reg 0 0 0 true (.reg 1 0 0 true (.reg 0 0 0 true (.comb (.addBit (.constant false) (.constant false) (.constant false) (.input 1) (.constant false) (.constant false) 0)))))
def hi0Comb : PhaseBit := (.addBit (.constant false) (.constant false) (.constant false) (.input 1) (.constant false) (.constant false) 0)
theorem hi0_checked : hi0.decode = some (3,hi0Comb) := by decide +kernel
def flag0 : PhasePipe := (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.addBit (.constant false) (.constant false) (.constant false) (.input 1) (.constant false) (.constant false) 1)))))
def flag0Comb : PhaseBit := (.addBit (.constant false) (.constant false) (.constant false) (.input 1) (.constant false) (.constant false) 1)
theorem flag0_checked : flag0.decode = some (3,flag0Comb) := by decide +kernel
def addressComb0 (theta : Nat) := lo0Comb.eval theta + 2*hi0Comb.eval theta
theorem addressComb0_source (theta : Fin 4) : addressComb0 theta.val = cosinRunHalfAddress p false theta.val := by
  fin_cases theta <;> decide +kernel
theorem addressComb0_bound (theta : Fin 4) : addressComb0 theta.val < 4 := by
  fin_cases theta <;> decide +kernel
theorem flagComb0_source (theta : Fin 4) : flag0Comb.eval theta.val = cosinRunHalfFlagBit p false theta.val := by
  fin_cases theta <;> decide +kernel
def address0 (theta : Nat → Fin 4) (t : Nat) := phaseDelay 3 (fun s => addressComb0 (theta s).val) t
theorem address0_source (theta : Nat → Fin 4) (t : Nat) :
    address0 theta t = cosinRunSharedAddressTrace p false (fun s => (theta s).val) t := by
  simp only [address0,phaseDelay_eq,cosinRunSharedAddressTrace,addressLatency]
  unfold delayed
  split <;> simp [addressComb0_source]
theorem address0_bound (theta : Nat → Fin 4) (t : Nat) : address0 theta t < 4 := by
  simp only [address0,phaseDelay_eq]
  split <;> simp [addressComb0_bound]
theorem address0_runs (theta : Nat → Fin 4) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t = true) (t : Nat) :
    ∃ lo hi, lo0.run (fun s => (theta s).val) rise t = some lo ∧
      hi0.run (fun s => (theta s).val) rise t = some hi ∧ lo+2*hi = address0 theta t := by
  refine ⟨phaseDelay 3 (fun s => lo0Comb.eval (theta s).val) t,
    phaseDelay 3 (fun s => hi0Comb.eval (theta s).val) t,
    PhasePipe.decode_sound _ _ _ lo0_checked _ _ clock0 t,
    PhasePipe.decode_sound _ _ _ hi0_checked _ _ clock0 t, ?_⟩
  simp only [address0,phaseDelay_eq]
  split <;> simp [addressComb0]
theorem flag0_runs (theta : Nat → Fin 4) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t = true) (t : Nat) :
    flag0.run (fun s => (theta s).val) rise t =
      some (phaseDelay 3 (fun s => cosinRunHalfFlagBit p false (theta s).val) t) := by
  rw [PhasePipe.decode_sound _ _ _ flag0_checked _ _ clock0 t]
  congr 1
  exact phaseDelay_congr _ _ _ (fun s => flagComb0_source (theta s)) _
#print axioms address0_runs
#print axioms flag0_runs
def fullflag0 : PhasePipe := (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.addBit (.constant false) (.constant false) (.constant false) (.input 1) (.constant false) (.constant false) 1)))))))
def fullflag0Comb : PhaseBit := (.addBit (.constant false) (.constant false) (.constant false) (.input 1) (.constant false) (.constant false) 1)
theorem fullflag0_checked : fullflag0.decode = some (5,fullflag0Comb) := by decide +kernel
theorem fullflag0Comb_source (theta : Fin 4) : fullflag0Comb.eval theta.val = cosinRunHalfFlagBit p false theta.val := by
  fin_cases theta <;> decide +kernel
theorem fullflag0_runs (theta : Nat → Fin 4) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t = true) (t : Nat) :
    fullflag0.run (fun s => (theta s).val) rise t =
      some (cosinRunSharedFlagTrace p false (fun s => (theta s).val) t) := by
  rw [PhasePipe.decode_sound _ _ _ fullflag0_checked _ _ clock0 t]
  rw [phaseDelay_congr 5 _ _ (fun s => fullflag0Comb_source (theta s)) t]
  have hr : p.bramLatency = 2 := by decide +kernel
  simp [phaseDelay_eq,cosinRunSharedFlagTrace,addressLatency,hr,delayed]
#print axioms fullflag0_runs
def lo1 : PhasePipe := (.reg 0 0 0 true (.reg 1 0 0 true (.reg 0 0 0 true (.comb (.input 0)))))
def lo1Comb : PhaseBit := (.input 0)
theorem lo1_checked : lo1.decode = some (3,lo1Comb) := by decide +kernel
def hi1 : PhasePipe := (.reg 0 0 0 true (.reg 1 0 0 true (.reg 0 0 0 true (.comb (.addBit (.constant true) (.constant false) (.constant false) (.input 1) (.constant false) (.constant false) 0)))))
def hi1Comb : PhaseBit := (.addBit (.constant true) (.constant false) (.constant false) (.input 1) (.constant false) (.constant false) 0)
theorem hi1_checked : hi1.decode = some (3,hi1Comb) := by decide +kernel
def flag1 : PhasePipe := (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.addBit (.constant true) (.constant false) (.constant false) (.input 1) (.constant false) (.constant false) 1)))))
def flag1Comb : PhaseBit := (.addBit (.constant true) (.constant false) (.constant false) (.input 1) (.constant false) (.constant false) 1)
theorem flag1_checked : flag1.decode = some (3,flag1Comb) := by decide +kernel
def addressComb1 (theta : Nat) := lo1Comb.eval theta + 2*hi1Comb.eval theta
theorem addressComb1_source (theta : Fin 4) : addressComb1 theta.val = cosinRunHalfAddress p true theta.val := by
  fin_cases theta <;> decide +kernel
theorem addressComb1_bound (theta : Fin 4) : addressComb1 theta.val < 4 := by
  fin_cases theta <;> decide +kernel
theorem flagComb1_source (theta : Fin 4) : flag1Comb.eval theta.val = cosinRunHalfFlagBit p true theta.val := by
  fin_cases theta <;> decide +kernel
def address1 (theta : Nat → Fin 4) (t : Nat) := phaseDelay 3 (fun s => addressComb1 (theta s).val) t
theorem address1_source (theta : Nat → Fin 4) (t : Nat) :
    address1 theta t = cosinRunSharedAddressTrace p true (fun s => (theta s).val) t := by
  simp only [address1,phaseDelay_eq,cosinRunSharedAddressTrace,addressLatency]
  unfold delayed
  split <;> simp [addressComb1_source]
theorem address1_bound (theta : Nat → Fin 4) (t : Nat) : address1 theta t < 4 := by
  simp only [address1,phaseDelay_eq]
  split <;> simp [addressComb1_bound]
theorem address1_runs (theta : Nat → Fin 4) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t = true) (t : Nat) :
    ∃ lo hi, lo1.run (fun s => (theta s).val) rise t = some lo ∧
      hi1.run (fun s => (theta s).val) rise t = some hi ∧ lo+2*hi = address1 theta t := by
  refine ⟨phaseDelay 3 (fun s => lo1Comb.eval (theta s).val) t,
    phaseDelay 3 (fun s => hi1Comb.eval (theta s).val) t,
    PhasePipe.decode_sound _ _ _ lo1_checked _ _ clock0 t,
    PhasePipe.decode_sound _ _ _ hi1_checked _ _ clock0 t, ?_⟩
  simp only [address1,phaseDelay_eq]
  split <;> simp [addressComb1]
theorem flag1_runs (theta : Nat → Fin 4) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t = true) (t : Nat) :
    flag1.run (fun s => (theta s).val) rise t =
      some (phaseDelay 3 (fun s => cosinRunHalfFlagBit p true (theta s).val) t) := by
  rw [PhasePipe.decode_sound _ _ _ flag1_checked _ _ clock0 t]
  congr 1
  exact phaseDelay_congr _ _ _ (fun s => flagComb1_source (theta s)) _
#print axioms address1_runs
#print axioms flag1_runs
def fullflag1 : PhasePipe := (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.addBit (.constant true) (.constant false) (.constant false) (.input 1) (.constant false) (.constant false) 1)))))))
def fullflag1Comb : PhaseBit := (.addBit (.constant true) (.constant false) (.constant false) (.input 1) (.constant false) (.constant false) 1)
theorem fullflag1_checked : fullflag1.decode = some (5,fullflag1Comb) := by decide +kernel
theorem fullflag1Comb_source (theta : Fin 4) : fullflag1Comb.eval theta.val = cosinRunHalfFlagBit p true theta.val := by
  fin_cases theta <;> decide +kernel
theorem fullflag1_runs (theta : Nat → Fin 4) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t = true) (t : Nat) :
    fullflag1.run (fun s => (theta s).val) rise t =
      some (cosinRunSharedFlagTrace p true (fun s => (theta s).val) t) := by
  rw [PhasePipe.decode_sound _ _ _ fullflag1_checked _ _ clock0 t]
  rw [phaseDelay_congr 5 _ _ (fun s => fullflag1Comb_source (theta s)) t]
  have hr : p.bramLatency = 2 := by decide +kernel
  simp [phaseDelay_eq,cosinRunSharedFlagTrace,addressLatency,hr,delayed]
#print axioms fullflag1_runs
end Casper.Migration.M2025a.PhaseCapture
