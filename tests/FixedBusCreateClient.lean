import CasperLean.Candidates

namespace Casper.Fixed.BusCreate.Client
open Casper.HW Casper.Blocks

#check Casper.Fixed.BusCreate.configuration_coverage
#check Casper.Fixed.BusCreate.parent_invariant
#check Casper.Fixed.BusCreate.delivery
#check Casper.Fixed.BusCreate.update_saved

example (e : Env) (old : State) :
    (init e old "bus_create" [("inputNum", .integral .int16 (-1))]).status = .badCount := by
  rw [negative_before_cache e old _ .int16 (-1) rfl (by decide)]

example (n : ℕ) :
    sameState (fun _ => 0) (save (fun _ => 0) false [("inputNum", .integral .double n)])
      [("inputNum", .integral .single n)] = false :=
  class_change_miss _ _ _ (by decide) n

example (xs : Streams) (T : ℕ) : run 0 xs T = #[] := empty_run xs T

example (n i : ℕ) (hi : i < n) :
    (drawing n).driver (.reint (i+1)) 1 = some (.inp (i+1), 1) :=
  (lane_route n i hi).2.2.1

example (n : ℕ) (hn : 0 < n) (xs : Streams) (t T : ℕ) (ht : t ≤ T)
    (v : ℕ → TV) (hx : ∀ i < n, sample xs i t = some (v i))
    (hf : ∀ i < n, 0 < (v i).ty.w ∧ (v i).bits < 2^(v i).ty.w) :
    ∃ y, sample (run n xs T) 0 t = some y ∧ BusCreateWord ((List.range n).map v) y := by
  obtain ⟨y, hy, hw, _⟩ := complete n hn xs T t ht v hx hf
  exact ⟨y, hy, hw⟩

example : sample (run 2 #[#[some ⟨{w := 1, arith := .signed}, 1⟩],
    #[some ⟨{w := 2, bp := -3}, 0⟩]] 0) 0 0 = some ⟨{w := 3}, 4⟩ := by
  let v : ℕ → TV := fun i =>
    if i = 0 then ⟨{w := 1, arith := .signed}, 1⟩ else ⟨{w := 2, bp := -3}, 0⟩
  exact raw_value 2 (by decide) _ 0 0 (by decide) v (by intro i hi; interval_cases i <;> rfl)

end Casper.Fixed.BusCreate.Client
