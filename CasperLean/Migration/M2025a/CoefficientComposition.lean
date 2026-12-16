/- Complete selected represented coefficient component: address arithmetic,
address/sign pipelines, literal ROM/read cones, saturated sign reconstruction,
and output register. This is not a proof of the HDL frontend or vendor IP. -/
import CasperLean.Migration.M2025a.ReadComposition
import CasperLean.Migration.M2025a.CapturedInvert

namespace Casper.Migration.M2025a.Coefficient
open Casper.HW Casper.HW.Netlist Casper.FFT Casper.Blocks Casper.Generated
open Casper.Migration.M2025a.PhaseCapture Casper.Migration.M2025a.InvertCapture

private theorem ramLatency : p.bramLatency=2 := by decide +kernel
private theorem negLatency : p.negLatency=0 := by decide +kernel
private theorem muxLatency : p.muxLatency=1 := by decide +kernel
private theorem wordWidth : p.nBits=18 := by decide +kernel
private theorem wordBp : p.binPt=17 := by decide +kernel

def address (q : Bool) (theta : Nat → Fin 4) : Nat → Nat :=
  if q then address1 theta else address0 theta

def word (q : Bool) (theta : Nat → Fin 4) (t : Nat) : Nat :=
  if 2≤t then (Capture.actualCoe.getD #[]).getD (address q theta (t-2)) 0 else 0

def flag (q : Bool) (theta : Nat → Fin 4) (t : Nat) : Nat :=
  phaseDelay 5 (fun s => (if q then fullflag1Comb else fullflag0Comb).eval (theta s).val) t

/-- These definitions execute the represented literal-memory and phase circuit;
source-model equality below is a conclusion, not an input premise. -/
def run (q : Bool) (theta : Nat → Fin 4) (rise : Nat → Nat → Bool) : Nat → Nat :=
  (if q then circuit1 else circuit0).run (word q theta) (fun s => decide (flag q theta s ≠ 0)) rise

theorem word_source (q : Bool) (theta : Nat → Fin 4) (t : Nat) :
    word q theta t = cosinRunSharedResolvedWordTrace p fftBiplexEightResolvedWords q
      (fun s => (theta s).val) t := by
  cases q <;> simp [word,address,Capture.actualCoe_eq,cosinRunSharedResolvedWordTrace,
    ramLatency,delayed,cosinRunSharedResolvedWord,address0_source,address1_source]

theorem flag_source (q : Bool) (theta : Nat → Fin 4) (t : Nat) :
    flag q theta t = cosinRunSharedFlagTrace p q (fun s => (theta s).val) t := by
  cases q
  · rw [flag,ite_eq_right (by decide : false ≠ true)]
    rw [phaseDelay_congr 5 _ _ (fun s => fullflag0Comb_source (theta s)) t]
    simp [phaseDelay_eq,cosinRunSharedFlagTrace,addressLatency,ramLatency,delayed]
  · rw [flag,ite_eq_left rfl]
    rw [phaseDelay_congr 5 _ _ (fun s => fullflag1Comb_source (theta s)) t]
    simp [phaseDelay_eq,cosinRunSharedFlagTrace,addressLatency,ramLatency,delayed]

theorem word_rom_range (q : Bool) (theta : Nat → Fin 4) (t : Nat) :
    ∃ index : Fin 4, word q theta t = fftBiplexEightResolvedWords.getD index.val 0 := by
  by_cases ht : 2≤t
  · have hb : address q theta (t-2)<4 := by
      cases q <;> simp only [address,Bool.false_eq_true,ite_false,ite_true]
      · exact address0_bound theta (t-2)
      · exact address1_bound theta (t-2)
    refine ⟨⟨address q theta (t-2),hb⟩,?_⟩
    simp [word,ht,Capture.actualCoe_eq]
  · refine ⟨⟨2,by decide⟩,?_⟩
    simp [word,ht,fftBiplexEightResolvedWords]

/-- All actual ROM values (including startup zero) are inside the proved
finite domain of the represented saturation circuit. -/
theorem selected_comb (q : Bool) (theta : Nat → Fin 4) (t : Nat) :
    invertWord (if q then circuit1 else circuit0).bits (word q theta t)
      (decide (flag q theta t ≠ 0)) =
    if flag q theta t=0 then word q theta t else expectedNeg (word q theta t) := by
  obtain ⟨index,hi⟩ := word_rom_range q theta t
  rw [hi]
  cases q <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  · rw [circuit0_rom]
    by_cases hf : flag false theta t=0 <;> simp [hf]
  · rw [circuit1_rom]
    by_cases hf : flag true theta t=0 <;> simp [hf]

/-- Complete selected represented phase to cosine and negative sine theorem, every clock including
startup, for arbitrary legal phase histories under the baseline clock contract.
All component equalities are discharged; no expected output/address is assumed. -/
theorem run_source (q : Bool) (theta : Nat → Fin 4)
    (rise : Nat → Nat → Bool) (clock0 : ∀ t, rise 0 t = true) (t : Nat) :
    run q theta rise t = cosinRunSharedResolvedData p fftBiplexEightResolvedWords q
      (fun s => (theta s).val) t := by
  have hc : (if q then circuit1 else circuit0).check=true := by
    cases q with
    | false => exact circuit0_checked
    | true => exact circuit1_checked
  cases t with
  | zero =>
      rw [run,InvertCircuit.startup _ hc]
      simp [cosinRunSharedResolvedData,negLatency,muxLatency,delayed]
  | succ t =>
      rw [run,InvertCircuit.next _ hc _ _ _ clock0 t,selected_comb]
      simp [cosinRunSharedResolvedData,negLatency,muxLatency,delayed,
        cosinRunInvertSelected,cosinRunInvertNegBits,wordWidth,wordBp,
        word_source,flag_source,expectedNeg]

#print axioms word_rom_range
#print axioms selected_comb
#print axioms run_source

end Casper.Migration.M2025a.Coefficient
