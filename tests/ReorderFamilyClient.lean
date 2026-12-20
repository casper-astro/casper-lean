import CasperLean.Blocks.ReorderFamilyWitnesses

open Casper.ReorderFamily

example (c : Resolved) (s : State) (d : LaneData) (seen : s.seenSync = true)
    (boundary : lowAddress c s = 0 ∨ lowAddress c s = frameLength c - 1) :
    addressSync c ⟨true, false, d⟩ s = false := by
  rcases boundary with h | h <;> simp [addressSync, seen, h]

example (c : Resolved) (data initial : Nat → LaneData) (mode : c.mode = .doubleBuffer)
    (frame slot : Nat) (bound : slot < frameLength c) :
    let w := executionWires c (perFrameTrace c data) initial
    w.phase ((frame + 1) * frameLength c + slot + 1) =
      !w.phase (frame * frameLength c + slot + 1) :=
  (per_frame_bank_alternation c data initial mode frame slot bound).2

example (c : Resolved) (data initial : Nat → LaneData) (mode : c.mode = .inplaceTwo)
    (frame slot : Nat) (bound : slot < frameLength c) :
    (executionWires c (perFrameTrace c data) initial).orderTwoWord
      (frame * frameLength c + slot + 1) =
        if doubleServiceBank frame then mapAt c slot else slot :=
  per_frame_order_two c data initial mode frame slot bound

example (c : Resolved) (data initial : Nat → LaneData) (mode : c.mode = .inplaceGeneral)
    (size : 2 ≤ frameLength c) (later : Nat) :
    (executionWires c (perFrameTrace c data) initial).mapSrc (frameLength c + 2 + later) = true :=
  per_frame_general_uses_map c data initial mode size later

example (c : Resolved) (data initial : Nat → LaneData)
    (mode : c.mode = .inplaceGeneral ∨ c.mode = .inplaceTwo)
    (size : 0 < frameLength c) (t : Nat) :
    (circuitAt c (perFrameTrace c data) initial t).origin =
      (circuitAt c (singleSyncTrace data) initial t).origin :=
  (per_frame_preserves_permutation c data initial
    (by rcases mode with h | h <;> simp [h]) size t).1

#print axioms Casper.ReorderFamily.per_frame_preserves_permutation
#print axioms Casper.ReorderFamily.per_frame_permutations
#print axioms Casper.ReorderFamily.per_frame_bank_alternation
#print axioms Casper.ReorderFamily.per_frame_order_two
#print axioms Casper.ReorderFamily.per_frame_general_uses_map
