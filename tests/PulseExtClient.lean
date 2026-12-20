/- A downstream client imports only the submitted-family public API. -/
import CasperLean.Candidates

namespace PulseExtClient
open Casper.HW Casper.Blocks

variable (x : ℕ → Bool) (T t : ℕ) (ht : t≤T)

-- The mask's default length five, for every input history and every prefix.
#check (pulseExt_integer_complete 5 (Int.natCast_nonneg 5) 0 T t x ht :
    ((Netlist.sem 0 (pulseExt 5) (pulseExtInputs x T) T)[0]?.bind (·[t]?)).getD none =
      some (edgeBit (pulseExtLevel 5 (pulseExtRising x) t)))

-- Quiet idle boot: all-false input never emits a spurious startup pulse.
#check (pulseExt_quiet_idle_boot 3 5 (fun _ => false) (fun _ => rfl) T t ht :
    (((pulseExtDrawing 3 5).run (pulseExtInputs (fun _ => false) T) T)[0]?.bind (·[t]?)).getD none =
      some (edgeBit false))

-- Exact rising-edge pulse extension width.
#check (pulseExt_rising_edge_exact_width 5 (Int.natCast_nonneg 5) 0 T 3 t ht)

-- A genuine input event has a guaranteed delivered interval.
variable (n : ℕ) (hn : 0<n)
#check (pulseExt_productive (pulseExtWidth n) n
  (Eq.mpr (congrArg (fun k : ℕ => 0 < k)
    (pulseExtLimit_exact _ _ (pulseExtWidth_fits n))) hn))

-- Zero is retained explicitly, with a present low sample in the model.
#check (pulseExt_zero 0 T t x ht :
    (((pulseExtDrawing 0 0).run (pulseExtInputs x T) T)[0]?.bind (·[t]?)).getD none =
      some (edgeBit false))

-- The client can inspect arbitrary typed optional histories as well.
variable (w L : ℕ) (ins : Array (Array (Option TV)))
#check (pulseExt_optional_complete w L T t ins ht :
    (((pulseExtDrawing w L).run ins T)[0]?.bind (·[t]?)).getD none =
      PulseExtOptionalContract w L (fun u => (ins[0]?.bind (·[u]?)).getD none) t)

-- Exact internal state is available on that same unrestricted input domain.
#check (pulseExt_state_optional w L T t ins ht :
    (((Netlist.runSchedule (pulseExtDrawing w L) ins T)[3]!).bind
      (fun ports => ports[0]?.bind (·[t]?))).getD none =
      let edge := fun u => EdgeWordContract .rising true
        (fun j => (ins[0]?.bind (·[j]?)).getD none) u
      if pulseExtHealthy edge t then
        some ⟨{w:=w},min (pulseExtAge (pulseExtDecodedEvent edge) t) (pulseExtLimit w L)⟩
      else none)

-- Quiet idle boot trace: constant-low input stays 0 on every clock (no startup burst).
#guard (((pulseExtDrawing 3 5).run (pulseExtInputs (fun _ => false) 9) 9)[0]?.getD
    #[]).toList.map (Option.map TV.bits) =
  [some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0]

-- Executed traces of the actual runner. K = min 2 (2^2-1) = 2: quiet startup [0..3],
-- one rising event at 3 owns [4,5]; holding the input high at 4 does not retrigger.
#guard (((pulseExtDrawing 2 2).run (pulseExtInputs (fun t => decide (t = 3 ∨ t = 4)) 9) 9)[0]?.getD
    #[]).toList.map (Option.map TV.bits) =
  [some 0, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 0, some 0]

-- Oversized constant saturates (K = min 9 3 = 3); a mid-pulse event at 6
-- restarts the interval, extending the output through clock 9.
#guard (((pulseExtDrawing 2 9).run (pulseExtInputs (fun t => decide (t = 4 ∨ t = 6)) 10) 10)[0]?.getD
    #[]).toList.map (Option.map TV.bits) =
  [some 0, some 0, some 0, some 0, some 0, some 1, some 1, some 1, some 1, some 1, some 0]

-- An absent input sample poisons the modeled counter from the next clock.
#guard (((pulseExtDrawing 2 2).run #[#[some (edgeBit false), none, some (edgeBit false)]] 2)[0]?.getD
    #[]).toList.map (Option.map TV.bits) = [some 0, some 0, none]

end PulseExtClient
