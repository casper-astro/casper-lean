/- Physical control outputs of the generated butterfly, using its actual staged children. -/
import CasperLean.Blocks.ButterflyRunProofs
import CasperLean.Blocks.ButterflyFlagRunValues
import CasperLean.Blocks.ButterflySyncProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

variable (p : ButterflyP) (ha : p.async=false) (hn : 0<p.nInputs)
  (hf : p.FFTSize≠0) (htt : p.twiddleType≠"twiddle_coeff_1")
  (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))
  (htw : subSem (twiddle p.twiddleType (butterflyTwiddleParams p)) = .ok twSem)
  (q o : ℤ) (hq : butterflyQuantCode p.quantization = .ok q)
  (ho : butterflyOverflowCode p.overflow = .ok o)
  (fuel T t : ℕ) (ins : Array (Array (Option TV))) (ht : t≤T)

include ha hn hf htt htw hq ho ht

/-- Generated physical flag output, conditional only on the explicitly stated
finite prefix of its actual converter child. All source shift layouts are covered. -/
theorem butterfly_sem_flags_value (x : ℕ → TV)
    (hw : ∀ s≤T, (x s).ty.w = 4*p.nInputs)
    (hx : ∀ s≤T, ((butterflyRunConvert p q o twSem ins T)[1]?.bind (·[s]?)).getD none = some (x s)) :
    ((Netlist.sem fuel (butterfly p) ins T)[2]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.nInputs},Casper.concat ((List.range p.nInputs).map fun i =>
        (delayed 1 0 (fun s => if butterflyFlagPair p.nInputs (x s).bits i ≠ 0 then 1 else 0) t,1))⟩ := by
  rw [butterfly_sem_resolved p ha (by omega) hf htt twSem htw q o hq ho]
  exact butterflyRunStreams_flags_value p q o twSem ins T hn t ht x hw hx

/-- Zero stock flags from the actual converter imply zero generated flag output,
including the comparison register's startup. -/
theorem butterfly_sem_flags_zero
    (hx : ∀ s≤T, ((butterflyRunConvert p q o twSem ins T)[1]?.bind (·[s]?)).getD none =
      some (⟨{w:=4*p.nInputs},0⟩ : TV)) :
    ((Netlist.sem fuel (butterfly p) ins T)[2]?.bind (·[t]?)).getD none =
      some (⟨{w:=p.nInputs},0⟩ : TV) := by
  rw [butterfly_sem_resolved p ha (by omega) hf htt twSem htw q o hq ho]
  exact butterflyRunStreams_flags_zero p q o twSem ins T hn t ht hx

/-- Generated sync output is the actual twiddle sync followed by the exact
source adder/mux/conversion delay; no ideal twiddle behavior is assumed. -/
theorem butterfly_sem_sync_value (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T, ((butterflyRunTwiddle p q o twSem ins T)[2]?.bind (·[s]?)).getD none =
      some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (butterfly p) ins T)[3]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed (butterflySyncLatency p) 0 x t⟩ := by
  rw [butterfly_sem_resolved p ha (by omega) hf htt twSem htw q o hq ho]
  exact butterflyRunStreams_sync_value p q o twSem ins T t ht ty x hx

end Casper.Blocks
