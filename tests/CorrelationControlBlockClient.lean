import CasperLean.Candidates

namespace CorrelationControlBlockPublicClient

open CasperLean.CorrelationControlBlock

example (seeds : Noise.Seeds) (input : Mixer.Inputs) (selector : Mixer.Selectors) :
    FamilyContract seeds input selector (execute seeds input selector) :=
  complete_contract seeds input selector

example (seeds : Noise.Seeds) (input : Mixer.Inputs) (selector : Mixer.Selectors)
    (t : Nat) (lane : Mixer.Lane) :
    (∃ value, execute seeds input selector t lane = some value) ↔ 10 ≤ t :=
  exact_presence seeds input selector t lane

example (seeds : Noise.Seeds) (width : Mixer.Lane → Nat)
    (input : (t : Nat) → (lane : Mixer.Lane) → BitVec (width lane))
    (selector : Mixer.Selectors) :
    FamilyContract seeds (Mixer.fromBits width input) selector
      (execute seeds (Mixer.fromBits width input) selector) :=
  bit_input_contract seeds width input selector

example (mode : Mixer.Mode) (t : Nat) (lane : Mixer.Lane) :
    ∃ value, execute Noise.defaultSeeds (Mixer.constantInput 0) (Mixer.constantSelector mode)
      (t + 10) lane = some value ∧ -128 ≤ value ∧ value < 128 :=
  default_all_modes_productive mode t lane

example (p : Noise.Polynomial) (t : Nat) :
    Noise.run p Noise.ignoredBitSeed t = Noise.zeroSeed :=
  Noise.ignored_seed_absorbing p t

end CorrelationControlBlockPublicClient
