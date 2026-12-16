/- Execute the composed represented component through its actual captured bit
cones. Raw HDL extraction and primitive/vendor meaning remain external. -/
import CasperLean.Migration.M2025a.CoefficientComposition
import CasperLean.Blocks.CosinRunSharedResolvedTiming

namespace Casper.Migration.M2025a.CoefficientNet
open Casper.FFT Casper.Blocks Casper.HW Casper.HW.Netlist
open Casper.Migration.M2025a.PhaseCapture Casper.Migration.M2025a.InvertCapture

/-- Reassemble the two actual represented address-register bit outputs. -/
def address (q : Bool) (theta : Nat → Fin 4) (rise : Nat → Nat → Bool) (t : Nat) : Nat :=
  ((if q then lo1 else lo0).run (fun s => (theta s).val) rise t).getD 0 +
  2*((if q then hi1 else hi0).run (fun s => (theta s).val) rise t).getD 0

theorem address_eq (q : Bool) (theta : Nat → Fin 4) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t = true) (t : Nat) :
    address q theta rise t = Coefficient.address q theta t := by
  cases q
  · obtain ⟨lo,hi,hl,hh,hv⟩ := address0_runs theta rise clock0 t
    simpa [address,Coefficient.address,hl,hh] using hv
  · obtain ⟨lo,hi,hl,hh,hv⟩ := address1_runs theta rise clock0 t
    simpa [address,Coefficient.address,hl,hh] using hv

/-- Execute and reassemble all eighteen actual represented ROM-read bit cones. -/
def word (q : Bool) (theta : Nat → Fin 4) (rise : Nat → Nat → Bool) (t : Nat) : Nat :=
  ((List.range 18).map fun bit =>
    (((if q then Capture.bank1 else Capture.bank0).getD bit (.read false 999)).run
      (Capture.actualCoe.getD #[]) (address false theta rise) (address true theta rise) rise t).getD 0 * 2^bit).sum

private theorem rom_reassemble (index : Fin 4) :
    ((List.range 18).map fun bit => bitAt (fftBiplexEightResolvedWords.getD index.val 0) bit * 2^bit).sum =
      fftBiplexEightResolvedWords.getD index.val 0 := by
  fin_cases index <;> decide +kernel

theorem word_eq (q : Bool) (theta : Nat → Fin 4) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t = true) (t : Nat) :
    word q theta rise t = Coefficient.word q theta t := by
  have ha : address false theta rise = address0 theta := by
    funext s
    simpa [Coefficient.address] using address_eq false theta rise clock0 s
  have hb : address true theta rise = address1 theta := by
    funext s
    simpa [Coefficient.address] using address_eq true theta rise clock0 s
  unfold word
  rw [ha,hb]
  have hbit (bit : Nat) (hbit : bit ∈ List.range 18) :
      (((if q then Capture.bank1 else Capture.bank0).getD bit (.read false 999)).run
        (Capture.actualCoe.getD #[]) (address0 theta) (address1 theta) rise t).getD 0 =
      bitAt (Coefficient.word q theta t) bit := by
    let i : Fin 18 := ⟨bit,List.mem_range.mp hbit⟩
    cases q
    · have h := Composition.bank0_source_word theta i rise clock0 t
      rw [← Coefficient.word_source false theta t] at h
      simpa [i] using congrArg (fun v : Option Nat => v.getD 0) h
    · have h := Composition.bank1_source_word theta i rise clock0 t
      rw [← Coefficient.word_source true theta t] at h
      simpa [i] using congrArg (fun v : Option Nat => v.getD 0) h
  have he : ((List.range 18).map fun bit =>
      (((if q then Capture.bank1 else Capture.bank0).getD bit (.read false 999)).run
        (Capture.actualCoe.getD #[]) (address0 theta) (address1 theta) rise t).getD 0 * 2^bit) =
      ((List.range 18).map fun bit => bitAt (Coefficient.word q theta t) bit * 2^bit) := by
    apply List.map_congr_left
    intro bit hi
    rw [hbit bit hi]
  rw [he]
  obtain ⟨index,hi⟩ := Coefficient.word_rom_range q theta t
  rw [hi]
  exact rom_reassemble index

/-- Execute the actual five-register sign-control path. -/
def flag (q : Bool) (theta : Nat → Fin 4) (rise : Nat → Nat → Bool) (t : Nat) : Nat :=
  ((if q then fullflag1 else fullflag0).run (fun s => (theta s).val) rise t).getD 0

theorem flag_eq (q : Bool) (theta : Nat → Fin 4) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t = true) (t : Nat) :
    flag q theta rise t = Coefficient.flag q theta t := by
  cases q
  · have h := fullflag0_runs theta rise clock0 t
    rw [← Coefficient.flag_source false theta t] at h
    simpa [flag] using congrArg (fun v : Option Nat => v.getD 0) h
  · have h := fullflag1_runs theta rise clock0 t
    rw [← Coefficient.flag_source true theta t] at h
    simpa [flag] using congrArg (fun v : Option Nat => v.getD 0) h

/-- Actual represented address bits feed represented memory/read bits, which
feed represented saturating inversion/mux/output-register semantics. -/
def run (q : Bool) (theta : Nat → Fin 4) (rise : Nat → Nat → Bool) : Nat → Nat :=
  (if q then circuit1 else circuit0).run (word q theta rise)
    (fun s => decide (flag q theta rise s ≠ 0)) rise

/-- Selected represented coefficient-generator correctness on every clock.
The only input-domain premise is the baseline continuous clock; `Fin 4`
expresses the actual two-bit phase port. Every address, coefficient, sign and
output equality is proved from the reified component, not assumed. -/
theorem run_source (q : Bool) (theta : Nat → Fin 4)
    (rise : Nat → Nat → Bool) (clock0 : ∀ t, rise 0 t = true) (t : Nat) :
    run q theta rise t = cosinRunSharedResolvedData p fftBiplexEightResolvedWords q
      (fun s => (theta s).val) t := by
  have hw : word q theta rise = Coefficient.word q theta := by
    funext s
    exact word_eq q theta rise clock0 s
  have hf : flag q theta rise = Coefficient.flag q theta := by
    funext s
    exact flag_eq q theta rise clock0 s
  unfold run
  rw [hw,hf]
  exact Coefficient.run_source q theta rise clock0 t

theorem latency : cosinLatency p = 6 := by decide +kernel

/-- The settled selected coefficient equals the exact ROM/address/sign lookup
six clocks after the phase input, for either output. -/
theorem after (q : Bool) (theta : Nat → Fin 4) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t = true) (t : Nat) (ht : 6≤t) :
    run q theta rise t = cosinRunSharedResolvedLookup p fftBiplexEightResolvedWords q
      (theta (t-6)).val := by
  rw [run_source q theta rise clock0 t]
  have h := cosinRunSharedResolvedData_after p fftBiplexEightResolvedWords q
    (fun s => (theta s).val) t (by simpa only [latency] using ht)
  simpa only [latency] using h

theorem startup (q : Bool) (theta : Nat → Fin 4) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t = true) (t : Nat) (ht : t<3) :
    run q theta rise t = 0 := by
  rw [run_source q theta rise clock0 t]
  exact cosinRunSharedResolvedData_startup p fftBiplexEightResolvedWords q
    (fun s => (theta s).val) t (by change t<3; exact ht)

/-- Between the output-register fill and the first phase-dependent result,
the actual initialized address zero is visible on both outputs. -/
theorem prefill (q : Bool) (theta : Nat → Fin 4) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t = true) (t : Nat) (hlo : 3≤t) (hhi : t<6) :
    run q theta rise t = 131071 := by
  rw [run_source q theta rise clock0 t]
  have h := cosinRunSharedResolvedData_entry_zero p fftBiplexEightResolvedWords q
    (fun s => (theta s).val) t (by change 3≤t; exact hlo) (by simpa only [latency] using hhi)
  simpa [cosinRunSharedResolvedWord,fftBiplexEightResolvedWords] using h

#print axioms address_eq
#print axioms word_eq
#print axioms flag_eq
#print axioms run_source
#print axioms after
#print axioms startup
#print axioms prefill

end Casper.Migration.M2025a.CoefficientNet
