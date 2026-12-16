/- Exact sync timing through the original butterfly output register. -/
import CasperLean.Blocks.ButterflyRunStreams
import CasperLean.Core.RunRegisteredCombLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Source sync delay, including the DSP adder override and dynamic mux cycle. -/
def butterflySyncLatency (p : ButterflyP) : ℕ :=
  (if p.dsp48Adders then 2 else p.addLatency) +
    (if p.bitgrowth ∨ p.hardcodeShifts then 0 else 1) + p.convLatency

variable (p : ButterflyP) (q o : ℤ)
  (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))
  (ins : Array (Array (Option TV))) (T : ℕ)

/-- The actual clocked sync register keeps its input type and exact source latency. -/
theorem butterflyRunSync_value (t : ℕ) (ht : t≤T) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T, ((butterflyRunTwiddle p q o twSem ins T)[2]?.bind (·[s]?)).getD none =
      some ⟨ty,x s⟩) :
    ((butterflyRunSync p q o twSem ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed (butterflySyncLatency p) 0 x t⟩ := by
  have hi (s : ℕ) (hs : s≤T) :
      (butterflyRunAt (butterflyRunTwiddle p q o twSem ins T) T 2)[s]?.getD none =
        some ⟨ty,x s⟩ := by
    simpa [butterflyRunAt,run_sample_default] using hx s hs
  unfold butterflyRunSync
  change ((runBlockStreams ins T (.delay (butterflySyncLatency p) true)
    [butterflyRunAt (butterflyRunTwiddle p q o twSem ins T) T 2])[0]?.bind (·[t]?)).getD none = _
  by_cases hle : butterflySyncLatency p ≤ t
  · simp [runBlockStreams,show t < T+1 by omega,hi t ht,
      hi (t-butterflySyncLatency p) (by omega),delayed,hle]
  · simp [runBlockStreams,show t < T+1 by omega,hi t ht,delayed,hle]

/-- The physical fourth stream is the original twiddle sync followed by this register. -/
theorem butterflyRunStreams_sync_value (t : ℕ) (ht : t≤T) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T, ((butterflyRunTwiddle p q o twSem ins T)[2]?.bind (·[s]?)).getD none =
      some ⟨ty,x s⟩) :
    ((butterflyRunStreams p q o twSem ins T)[3]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed (butterflySyncLatency p) 0 x t⟩ := by
  simpa [butterflyRunStreams,butterflyRunAt,run_sample_default] using
    butterflyRunSync_value p q o twSem ins T t ht ty x hx

/-- The source sync register initializes its bits to zero. -/
theorem butterflyRunStreams_sync_startup (t : ℕ) (ht : t≤T) (ty : Ty) (x : ℕ → ℕ)
    (hstart : t < butterflySyncLatency p)
    (hx : ∀ s≤T, ((butterflyRunTwiddle p q o twSem ins T)[2]?.bind (·[s]?)).getD none =
      some ⟨ty,x s⟩) :
    ((butterflyRunStreams p q o twSem ins T)[3]?.bind (·[t]?)).getD none = some ⟨ty,0⟩ := by
  rw [butterflyRunStreams_sync_value p q o twSem ins T t ht ty x hx]
  simp [delayed,show ¬ butterflySyncLatency p ≤ t by omega]

end Casper.Blocks
