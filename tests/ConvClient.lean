import CasperLean.Candidates

/- Small downstream client of the public submitted-family import
`CasperLean.Candidates`. It applies the principal conv theorems to concrete
and arbitrary histories and executes the actual runner. No private module is
imported, and nothing here is part of the sealed family census. -/
namespace ConvPublicClient
open Casper.HW Casper.Blocks.Conv

theorem arbitrary_input_client (ins : Array (Array (Option TV))) (T : ℕ) :
    run ins T = trace ins T := run_contract ins T

theorem numeric_client (x : Fin 256) (T t : ℕ) (ht : t ≤ T) :
    ∃ y, outputAt (run #[(List.range (T+1)).toArray.map
      (fun _ => some (⟨{w := 8},x.val⟩ : TV))] T) t = some y ∧
      y.ty = outputTy ∧ y.bits < 256 ∧ y.val = (x.val : ℤ) - 128 ∧
      decode y = ((x.val : ℚ) - 128) / 128 := by
  apply run_intended _ T t ⟨{w := 8},x.val⟩ ht
  · simp [inputAt,show t < T+1 by omega]
  · exact ⟨rfl,x.isLt⟩

theorem sparse_trace_client :
    run #[#[some ⟨{w := 8},0⟩,none,some ⟨{w := 8},255⟩]] 2 =
      #[#[some ⟨outputTy,128⟩,none,some ⟨outputTy,127⟩]] := boundary_trace

theorem event_identity_client (ins : Array (Array (Option TV))) (T : ℕ) :
    (deliveredEvents (run ins T) T).map Prod.fst =
      (admittedEvents ins T).map Prod.fst := event_order ins T

theorem seven_bit_client (T t : ℕ) (ht : t ≤ T) :
    outputAt (run #[(List.range (T+1)).toArray.map
      (fun _ => some (⟨{w := 7},0⟩ : TV))] T) t = some ⟨outputTy,128⟩ :=
  productive_history 7 T t (by decide) ht

end ConvPublicClient

#check @Casper.Blocks.Conv.run_contract
#check @Casper.Blocks.Conv.run_delivers
#check @Casper.Blocks.Conv.run_intended
#check @Casper.Blocks.Conv.run_presence
#check @Casper.Blocks.Conv.run_events
#check @Casper.Blocks.Conv.history
#check @Casper.Blocks.Conv.structure_exact
#check @Casper.Blocks.Conv.children_refine
#check @Casper.Blocks.Conv.word_eq_iff
#check @Casper.Blocks.Conv.word8_bijective
#check @Casper.Blocks.Conv.wider_collision

-- Execute the actual optimized runner: offset-binary endpoints, absence and
-- the width-six model rejection, each at its own clock with no carried state.
#guard (((Casper.Blocks.Conv.run #[#[some ⟨{w := 8}, 0⟩, none,
    some ⟨{w := 8}, 255⟩, some ⟨{w := 6}, 63⟩, some ⟨{w := 8}, 128⟩]] 4)[0]?.getD #[]).toList.map
      (Option.map Casper.HW.TV.bits)) = [some 128, none, some 127, none, some 0]
