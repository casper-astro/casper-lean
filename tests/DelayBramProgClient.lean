import CasperLean.Candidates

/- A downstream user imports only the submitted-family public entry point. -/
namespace Casper.DelayBramProg.Client

example (p : Config) (zero : α) (seed : Seed)
    (control : Nat → Control) (data : Nat → α) (t : Nat) :
    circuitOutput (draw p) zero seed control data t = contractOutput p zero seed control data t :=
  circuit_contract p zero seed control data t

example (p : Config) (zero : α) (seed : Seed)
    (data : Nat → α) (s : Nat) (hs : 3 ≤ s) :
    circuitOutput (draw p) zero seed (fun _ => Control.ofInt (constantValue p))
      data (s + 1 + p.bramLatency) = data s :=
  public_productive_any_seed p zero seed data s hs

example (p : Config) (n : Nat) (zero : BitVec n) (seed : Seed)
    (control : Nat → Control) (data : Nat → BitVec n) (t s : Nat)
    (h : outputOrigin p seed control t = some s) :
    (circuitOutput (draw p) zero seed control data t).toInt = (data s).toInt :=
  public_decoding_exact p zero seed control data BitVec.toInt t s h

example :
    outputOrigin retuneConfig retuneSeed reorderControl 6 = some 4 ∧
    outputOrigin retuneConfig retuneSeed reorderControl 7 = some 3 :=
  retuning_reorders_events

example (t : Nat) : outputOrigin retuneConfig retuneSeed strandControl t ≠ some 3 :=
  retuning_can_strand_forever t

example (p : Config) (zero : α) (seed : Seed)
    (control : Nat → Control) (data : Nat → α) (t : Nat) :
    modelOutput p zero seed control data t = contractOutput p zero seed control data t :=
  model_contract p zero seed control data t

example (p : Config) (zero : α) (seed : Seed)
    (control : Nat → Control) (data : Nat → α) (t : Nat) :
    (execute p zero seed control data (t + 2)).second = adjusted p (control t) :=
  controls_two_cycles p zero seed control data t

example (p : Config) (c : Control) (x : α) (s : State α)
    (h : s.second ≤ s.address) : (step p c x s).address = 0 :=
  synchronous_reset_priority p c x s h

example : resolve ⟨-1, 4⟩ = .error .negativeAddressExponent := by rfl

example : resolve ⟨7, -1⟩ = .error .negativePipelineLength := by rfl

example : constantValue ⟨7, 4⟩ = 5 := by decide

example : adjusted ⟨7, 4⟩ (Control.ofInt 0) = 123 := by decide

example (p : Config) (d : Nat) (fits : p.bramLatency + 1 < depth p) :
    steadyDelay p (Control.ofInt d) = d ↔
      p.bramLatency + 1 ≤ d ∧ d ≤ p.bramLatency + depth p :=
  requested_delay_iff p d fits

example (zero : α) (seed : Seed) (data : Nat → α) (s : Nat) (active : 3 ≤ s) :
    circuitOutput (draw libraryDefaults) zero seed (fun _ => Control.ofInt 1)
      data (s + 129) = data s :=
  (documented_delivery libraryDefaults zero seed (fun _ => Control.ofInt 1) data 0 1
    (by decide) (by decide) (fun _ _ => rfl) s active).2

example (zero : α) (seed : Seed) (data : Nat → α) (s : Nat) (active : 3 ≤ s) :
    circuitOutput (draw libraryDefaults) zero seed (fun _ => Control.ofInt 5)
      data (s + 5) = data s :=
  (documented_delivery libraryDefaults zero seed (fun _ => Control.ofInt 5) data 0 5
    (by decide) (by decide) (fun _ _ => rfl) s active).2

end Casper.DelayBramProg.Client
