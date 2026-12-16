import CasperLean.Candidates

namespace Casper.Blocks.LoOscFamily.Client

#check @resolve_partition
#check @resolve_running_preserves_integers
#check @counter_eq_phaseSpec
#check @complete_contract
#check @complete_state
#check @romStage_terminal_output
#check @run_eq_specRun
#check @outputAt_eq_publicSpec
#check @reference_output_formula
#check @unique_delivery_time
#check @reset_first_phase
#check @reset_does_not_flush
#check @always_produces
#check @catalog_integers
#check @invalid_even_on_hit
#check @collision_miss
#check @imaginary_change_miss
#check @utf16_surrogate_cases
#check @precheck_skip_other
#check @nonempty_evaluated_ok
#check @reuse_preserves_omitted
#check @reuse_omitted_examples
#check @child_error_short_circuits
#check @prefix_exact
#check @manual_agreement
#check @documented_delivery
#check @fixture_contract
#check @latency_contract
#check @running_graph
#check @graph_inventory

#guard fixtures.map (fun f => resolveArgs (stateArgs (evaluated f.2))) =
  [some ⟨8,2,2,1,2⟩,some ⟨10,8,3,4,3⟩]
#guard (generatedNodes [] (requestedDrawing ⟨8,2,2,1,2⟩)).length = 10
#guard (generatedNodes [] (prefixDrawing true)).length = 2
#guard (generatedWires [] (requestedDrawing libraryDefault)).isEmpty

private def demo : Config :=
  { bitWidth := 4, width := 3, latency := 2, start := 1, step := 1
    width_pos := by decide, bitWidth_pos := by decide }

private def images : Images demo := fun w a =>
  match w with
  | .sine => ⟨a.val % 16, Nat.mod_lt _ (by decide)⟩
  | .cosine => ⟨(a.val + 8) % 16, Nat.mod_lt _ (by decide)⟩

private def reset (t : Nat) : Bool := t == 1

private def dataBits (sample : Option Token) : Option Nat := do
  let token ← sample
  match token.payload with
  | .data data => some data.bits
  | .sync _ => none

-- Reset at clock1 reloads the counter at clock2. ROM requests already in
-- flight are preserved; each output carries the exact original request ID.
#guard ((List.range 6).map (fun t => dataBits
  (outputAt (generate demo images) (portInputs reset) 1 t))) =
  [some 0, some 0, some 1, some 2, some 1, some 2]
#guard ((List.range 6).map (fun t => dataBits
  (outputAt (generate demo images) (portInputs reset) 2 t))) =
  [some 0, some 0, some 9, some 10, some 9, some 10]
#guard ((List.range 6).map (fun t => SincosFamily.originOf
  (outputAt (generate demo images) (portInputs reset) 1 t))) =
  [none, none, some 0, some 1, some 2, some 3]
#guard (run (generate demo images) (portInputs reset) 5).map Prod.fst = [1, 2]
#guard (run (generate demo images) (portInputs reset) 5).map (fun row => row.2.length) = [6, 6]
#guard resolve ⟨0, -100, -7, -3, -1⟩ = .empty
#guard resolve ⟨1, -2, 0, 1, 0⟩ = .outside ⟨1, -2, 0, 1, 0⟩
#guard effectiveWidth ⟨1, 0, 0, 1, 0⟩ = 2
#guard counter 3 0 (-1) (fun _ => false) 1 = 7
#guard (outputAt emptyCircuit (portInputs reset) 1 0).isNone

end Casper.Blocks.LoOscFamily.Client
