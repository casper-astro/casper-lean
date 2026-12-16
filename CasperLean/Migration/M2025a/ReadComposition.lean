/- Composition of the actual captured address and read cones. Memory addresses
   and write controls are constructed from the checked represented phase circuit;
   no expected-address/pin-equality premise is supplied. Extraction and interpreted
   vendor primitive contracts remain the external boundary stated in README. -/
import CasperLean.Migration.M2025a.CapturedPhase
import CasperLean.Migration.M2025a.CapturedFFT8
import CasperLean.Blocks.CosinRunSharedResolvedValues

namespace Casper.Migration.M2025a.Composition
open Casper.HW Casper.HW.Netlist Casper.FFT Casper.Blocks Casper.Generated
open Casper.Migration.M2025a.PhaseCapture

def readInputs (theta : Nat → Fin 4) (T : Nat) : Array (Array (Option TV)) :=
  #[(Array.range (T+1)).map fun t => some ⟨{w:=2},address0 theta t⟩,
    (Array.range (T+1)).map fun _ => some ⟨{w:=18},0⟩,
    (Array.range (T+1)).map fun _ => some ⟨{w:=1},0⟩,
    (Array.range (T+1)).map fun t => some ⟨{w:=2},address1 theta t⟩]

/-- Range follows from the actual checked four-phase expressions. Writes are
literally disabled in the represented memory inputs; no read/write collision
premise is assumed. -/
theorem readInputs_prefix (theta : Nat → Fin 4) (T : Nat) :
    DpramReadOnlyPrefix 4 false (readInputs theta T) T (address0 theta) (address1 theta) := by
  constructor
  · intro t ht
    refine ⟨⟨{w:=2},address0 theta t⟩, ?_, rfl, rfl⟩
    simp [readInputs,dpramReadSample,Array.getD_eq_getD_getElem?,show t<T+1 by omega]
  · intro t ht
    refine ⟨⟨{w:=2},address1 theta t⟩, ?_, rfl, rfl⟩
    simp [readInputs,dpramReadSample,Array.getD_eq_getD_getElem?,show t<T+1 by omega]
  · intro t _; exact address0_bound theta t
  · intro t _; exact address1_bound theta t
  · intro t ht
    refine ⟨⟨{w:=18},0⟩,?_⟩
    simp [readInputs,dpramReadSample,Array.getD_eq_getD_getElem?,show t<T+1 by omega]
  · intro t ht
    refine ⟨⟨{w:=1},0⟩,?_,rfl⟩
    simp [readInputs,dpramReadSample,Array.getD_eq_getD_getElem?,show t<T+1 by omega]
  · intro h; contradiction
  · intro h; contradiction

/-- The first actual captured memory bank composes with the existing executable
RAM primitive, with its prefix/range/write obligations derived above. -/
theorem bank0_ram (theta : Nat → Fin 4) (T : Nat) (bit : Fin 18)
    (rise : Nat → Nat → Bool) (clock0 : ∀ t, rise 0 t = true) (t : Nat) (ht : t≤T) :
    ∃ value : TV,
      ((dpramSem 4 2 {w:=18,arith:=.signed,bp:=17} fftBiplexEightResolvedWords false
        (readInputs theta T) T)[0]?.bind (·[t]?)).getD none = some value ∧
      (Capture.bank0.getD bit.val (.read false 999)).run fftBiplexEightResolvedWords
        (address0 theta) (address1 theta) rise t = some (bitAt value.bits bit.val) := by
  exact checkedRead_matches_dpram _ false bit.val 4 (Capture.bank0_accepted bit) _ _ _ T _ _
    (readInputs_prefix theta T) rise clock0 t ht

theorem bank1_ram (theta : Nat → Fin 4) (T : Nat) (bit : Fin 18)
    (rise : Nat → Nat → Bool) (clock0 : ∀ t, rise 0 t = true) (t : Nat) (ht : t≤T) :
    ∃ value : TV,
      ((dpramSem 4 2 {w:=18,arith:=.signed,bp:=17} fftBiplexEightResolvedWords false
        (readInputs theta T) T)[1]?.bind (·[t]?)).getD none = some value ∧
      (Capture.bank1.getD bit.val (.read false 999)).run fftBiplexEightResolvedWords
        (address0 theta) (address1 theta) rise t = some (bitAt value.bits bit.val) := by
  exact checkedRead_matches_dpram _ true bit.val 4 (Capture.bank1_accepted bit) _ _ _ T _ _
    (readInputs_prefix theta T) rise clock0 t ht

/-- Compose the actual address expression/pipeline and actual read cone with
its literal COE. The result is the existing source model's timed ROM word,
including startup. No expected address is an input assumption. -/
theorem bank0_source_word (theta : Nat → Fin 4) (bit : Fin 18)
    (rise : Nat → Nat → Bool) (clock0 : ∀ t, rise 0 t = true) (t : Nat) :
    (Capture.bank0.getD bit.val (.read false 999)).run
      (Capture.actualCoe.getD #[]) (address0 theta) (address1 theta) rise t =
    some (bitAt (cosinRunSharedResolvedWordTrace p fftBiplexEightResolvedWords false
      (fun s => (theta s).val) t) bit.val) := by
  rw [Capture.actualCoe_eq]
  rw [Capture.bank0_represented_sound _ _ _ _ _ clock0 t]
  congr 1
  have hr : p.bramLatency = 2 := by decide +kernel
  cases t with
  | zero => simp [ReadPath.run,cosinRunSharedResolvedWordTrace,delayed,hr]
  | succ t =>
    cases t with
    | zero => simp [ReadPath.run,cosinRunSharedResolvedWordTrace,delayed,hr]
    | succ t =>
      simp [ReadPath.run,cosinRunSharedResolvedWordTrace,delayed,hr,
        cosinRunSharedResolvedWord,address0_source,show t+1+1-2=t by omega]


theorem bank1_source_word (theta : Nat → Fin 4) (bit : Fin 18)
    (rise : Nat → Nat → Bool) (clock0 : ∀ t, rise 0 t = true) (t : Nat) :
    (Capture.bank1.getD bit.val (.read false 999)).run
      (Capture.actualCoe.getD #[]) (address0 theta) (address1 theta) rise t =
    some (bitAt (cosinRunSharedResolvedWordTrace p fftBiplexEightResolvedWords true
      (fun s => (theta s).val) t) bit.val) := by
  rw [Capture.actualCoe_eq]
  rw [Capture.bank1_represented_sound _ _ _ _ _ clock0 t]
  congr 1
  have hr : p.bramLatency = 2 := by decide +kernel
  cases t with
  | zero => simp [ReadPath.run,cosinRunSharedResolvedWordTrace,delayed,hr]
  | succ t =>
    cases t with
    | zero => simp [ReadPath.run,cosinRunSharedResolvedWordTrace,delayed,hr]
    | succ t =>
      simp [ReadPath.run,cosinRunSharedResolvedWordTrace,delayed,hr,
        cosinRunSharedResolvedWord,address1_source,show t+1+1-2=t by omega]


#print axioms readInputs_prefix
#print axioms bank0_ram
#print axioms bank1_ram
#print axioms bank0_source_word
#print axioms bank1_source_word

end Casper.Migration.M2025a.Composition
