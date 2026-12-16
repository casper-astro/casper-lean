/- Complete selected public interface for the represented coefficient graph.
Every misco bit is traced from the public input through actual captured registers.
HDL extraction and interpreted primitive/vendor semantics remain external. -/
import CasperLean.Migration.M2025a.CoefficientNet
import CasperLean.Migration.M2025a.CapturedMisc
import CasperLean.Blocks.CosinRunSharedResolvedMisc

namespace Casper.Migration.M2025a.CoefficientInterface
open Casper.HW Casper.HW.Netlist Casper.FFT Casper.Blocks
open Casper.Migration.M2025a.PhaseCapture

structure PublicOutput where
  cos : Nat
  negativeSin : Nat
  misc : Fin 73 → Nat

/-- All three actual selected public outputs, with sideband represented as its
ordered73 physical bits. Clock/CE are constrained by the explicit baseline domain. -/
def run (theta : Nat → Fin 4) (misc : Nat → Fin (2^73)) (rise : Nat → Nat → Bool) (t : Nat) : PublicOutput :=
  ⟨CoefficientNet.run false theta rise t,CoefficientNet.run true theta rise t,
   MiscCapture.run (fun s => (misc s).val) rise t⟩

def expected (theta : Nat → Fin 4) (misc : Nat → Fin (2^73)) (t : Nat) : PublicOutput :=
  ⟨cosinRunSharedResolvedData p fftBiplexEightResolvedWords false (fun s => (theta s).val) t,
   cosinRunSharedResolvedData p fftBiplexEightResolvedWords true (fun s => (theta s).val) t,
   fun bit => bitAt (delayed 6 0 (fun s => (misc s).val) t) bit.val⟩

/-- All public data/sideband outputs match simultaneously on every clock,
including startup, for arbitrary phase and sideband histories. -/
theorem all_ports (theta : Nat → Fin 4) (misc : Nat → Fin (2^73)) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t = true) (t : Nat) :
    run theta misc rise t = expected theta misc t := by
  have hm : MiscCapture.run (fun s => (misc s).val) rise t = fun bit => bitAt (delayed 6 0 (fun s => (misc s).val) t) bit.val := by
    funext bit
    rw [MiscCapture.identity (fun s => (misc s).val) rise clock0 t bit]
    unfold delayed
    split <;> simp_all [bitAt]
  simp [run,expected,CoefficientNet.run_source _ _ _ clock0,hm]

/-- Exact identity of every public sideband bit after fill. -/
theorem misc_after (theta : Nat → Fin 4) (misc : Nat → Fin (2^73)) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t = true) (t : Nat) (ht : 6≤t) :
    (run theta misc rise t).misc = fun bit => bitAt (misc (t-6)).val bit.val :=
  MiscCapture.after (fun s => (misc s).val) rise clock0 t ht

theorem misc_startup (theta : Nat → Fin 4) (misc : Nat → Fin (2^73)) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t = true) (t : Nat) (ht : t<6) :
    (run theta misc rise t).misc = fun _ => 0 :=
  MiscCapture.startup (fun s => (misc s).val) rise clock0 t ht

/-- Phase-dependent coefficient outputs and arbitrary73-bit sideband originate
from exactly the same input sample at t-6. -/
theorem alignment (theta : Nat → Fin 4) (misc : Nat → Fin (2^73)) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t = true) (t : Nat) (ht : 6≤t) :
    (run theta misc rise t).cos = cosinRunSharedResolvedLookup p fftBiplexEightResolvedWords false (theta (t-6)).val ∧
    (run theta misc rise t).negativeSin = cosinRunSharedResolvedLookup p fftBiplexEightResolvedWords true (theta (t-6)).val ∧
    (run theta misc rise t).misc = fun bit => bitAt (misc (t-6)).val bit.val := by
  exact ⟨CoefficientNet.after false theta rise clock0 t ht,
    CoefficientNet.after true theta rise clock0 t ht,MiscCapture.after (fun s => (misc s).val) rise clock0 t ht⟩

/-- Concrete physical source-model inputs; each sideband word fits73 bits by
its Fin type, and every ordered physical bit is represented explicitly. -/
def inputs (theta : Nat → Fin 4) (misc : Nat → Fin (2^73)) (T : Nat) : Array (Array (Option TV)) :=
  #[(Array.range (T+1)).map fun t => some ⟨{w:=2},(theta t).val⟩,
    (Array.range (T+1)).map fun t => some ⟨{w:=73},(misc t).val⟩]

private theorem input_theta (theta : Nat → Fin 4) (misc : Nat → Fin (2^73)) (T s : Nat) (hs : s≤T) :
    ((inputs theta misc T)[0]?.bind (·[s]?)).getD none = some ⟨{w:=p.tableBits},(theta s).val⟩ := by
  have hw : p.tableBits=2 := by decide +kernel
  simp [inputs,hw,show s<T+1 by omega]

private theorem input_misc (theta : Nat → Fin 4) (misc : Nat → Fin (2^73)) (T s : Nat) (hs : s≤T) :
    ((inputs theta misc T)[1]?.bind (·[s]?)).getD none = some ⟨{w:=73},(misc s).val⟩ := by
  simp [inputs,show s<T+1 by omega]

/-- Both actual represented data outputs match the corresponding output of
execution of the original resolved Lean source graph, with all input premises
constructed here rather than assumed output equality. -/
theorem source_data_port (theta : Nat → Fin 4) (misc : Nat → Fin (2^73)) (T fuel : Nat)
    (rise : Nat → Nat → Bool) (clock0 : ∀ t, rise 0 t = true) (q : Bool) (t : Nat) (ht : t≤T) :
    ((Netlist.sem fuel (.ok (cosinRunSharedResolvedRaw p true fftBiplexEightResolvedWords))
      (inputs theta misc T) T)[if q then 1 else 0]?.bind (·[t]?)).getD none =
    some ⟨{w:=18,arith:=.signed,bp:=17},CoefficientNet.run q theta rise t⟩ := by
  have h := cosinRunSharedResolved_sem_value p true fftBiplexEightResolvedWords
    (by decide) (by decide) (by decide) (inputs theta misc T) T (fun s => (theta s).val)
    (fun s hs => input_theta theta misc T s hs) fuel q t ht
  rw [CoefficientNet.run_source q theta rise clock0 t]
  exact h

/-- Every represented public sideband bit matches the actual third output of
execution of the resolved source graph, including its initialization and timing. -/
theorem source_misc_port (theta : Nat → Fin 4) (misc : Nat → Fin (2^73)) (T fuel : Nat)
    (rise : Nat → Nat → Bool) (clock0 : ∀ t, rise 0 t = true) (t : Nat) (ht : t≤T) :
    ∃ value : TV,
      ((Netlist.sem fuel (.ok (cosinRunSharedResolvedRaw p true fftBiplexEightResolvedWords))
        (inputs theta misc T) T)[2]?.bind (·[t]?)).getD none = some value ∧ value.ty={w:=73} ∧
      ∀ bit : Fin 73, (run theta misc rise t).misc bit = bitAt value.bits bit.val := by
  have h := cosinRunSharedResolved_sem_misc_value p true fftBiplexEightResolvedWords
    (by decide) (by decide) (by decide) (inputs theta misc T) T {w:=73} (fun s => (misc s).val)
    (fun s hs => input_misc theta misc T s hs) fuel t ht
  refine ⟨⟨{w:=73},delayed 6 0 (fun s => (misc s).val) t⟩,?_,rfl,?_⟩
  · simpa only [CoefficientNet.latency] using h
  · intro bit
    change MiscCapture.run (fun s => (misc s).val) rise t bit = _
    rw [MiscCapture.identity (fun s => (misc s).val) rise clock0 t bit]
    unfold delayed
    split <;> simp_all [bitAt]

#print axioms all_ports
#print axioms alignment
#print axioms source_data_port
#print axioms source_misc_port

end Casper.Migration.M2025a.CoefficientInterface
