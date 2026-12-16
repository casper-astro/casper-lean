/- Exact physical input interface of the butterfly's actual twiddle child. -/
import CasperLean.Blocks.ButterflyRunStreams
import CasperLean.Core.RunRegisteredCombLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

def butterflyTwiddleInputs (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Option TV)) :=
  #[butterflyRunInput ins T 0,butterflyRunInput ins T 1,butterflyRunInput ins T 2]

/-- Normalizing the child's finite stream horizon preserves every physical sample. -/
theorem butterflyTwiddleInputs_sample (ins : Array (Array (Option TV))) (T k t : ℕ)
    (hk : k<3) (ht : t≤T) :
    ((butterflyTwiddleInputs ins T)[k]?.bind (·[t]?)).getD none =
      (ins[k]?.bind (·[t]?)).getD none := by
  interval_cases k <;> simp [butterflyTwiddleInputs,butterflyRunInput,show t<T+1 by omega]

/-- Each actual child port is the supplied, resolved library semantics on the source inputs. -/
theorem butterflyRunTwiddle_sample (p : ButterflyP) (q o : ℤ)
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))
    (ins : Array (Array (Option TV))) (T k t : ℕ) (hk : k<3) :
    ((butterflyRunTwiddle p q o twSem ins T)[k]?.bind (·[t]?)).getD none =
      ((twSem (butterflyTwiddleInputs ins T) T)[k]?.bind (·[t]?)).getD none := by
  unfold butterflyRunTwiddle
  dsimp only [butterflyRunPrims]
  rw [run_lib_sample ins T _ _ 3 3 twSem _ k t hk]
  rfl

end Casper.Blocks
