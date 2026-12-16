import CasperLean.Candidates

/- Public API client: no direct family-module imports. -/
namespace CasperLean.Of1Client
open CasperLean.Of1

example (c : Resolved) (s : Samples) :
    runEvent c s = some (publicSpec c s) := runEvent_contract c s

example (p : Parameters) (x y : Rat) :
    runEvent (resolveExact p) ⟨.finite x, .finite y⟩ =
      some (.finite (if x < 0 ∨ (2 : Rat) ^ p.n_adc_bits - 1 < x ∨
          y < 0 ∨ (2 : Rat) ^ p.n_adc_bits - 1 < y
        then (2 : Rat) ^ p.bit_num else 0)) := exact_integer_contract p x y

example {shape : List Nat} (input : Nat → Frame shape)
    (event : Nat) (lane : Fin (elementCount shape)) :
    runStream input event lane =
      some ⟨event, lane.val,
        publicSpec ((input event).constants lane) (frameSamples (input event) lane)⟩ :=
  runStream_contract input event lane

example {shape : List Nat} (input : Nat → Frame shape) (n m : Nat)
    (h : n ≤ m) (lane : Fin (elementCount shape)) :
    (runPrefix input m lane).take n = runPrefix input n lane :=
  prefix_consistency input n m h lane

example (c : Resolved) (s : Samples) : ∃ value, runEvent c s = some value :=
  total_productive c s

example : sourceGraphSnapshot = sourceGraphExpected := source_snapshot_matches

example (input : Nat → DynamicFrame) (event : Nat)
    (lane : Fin (elementCount (input event).shape)) :
    runDynamicStream input event lane =
      some ⟨event, lane.val,
        publicSpec ((input event).frame.constants lane)
          (frameSamples (input event).frame lane)⟩ :=
  runDynamicStream_contract input event lane

example (input : Nat → DynamicFrame) (event : Nat) :
    (runDynamicEvent input event).length = elementCount (input event).shape :=
  dynamic_event_shape input event

example (input : Nat → DynamicFrame) (n m : Nat) (h : n ≤ m) :
    (runDynamicPrefix input m).take n = runDynamicPrefix input n :=
  dynamic_prefix_consistency input n m h

end CasperLean.Of1Client
