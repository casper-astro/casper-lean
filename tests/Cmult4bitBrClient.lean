import CasperLean.Candidates

namespace Casper.Cmult4bitBr.PublicClient

example : wires.Perm requiredWires := graph_wiring

example (w : Wire) (h : w ∈ requiredWires) : driver w.2 = w.1 :=
  graph_drivers w h

example (c : Config) (input : History) (event : Nat) :
    runOutput c input (event + latency c) =
      some (event, multiplyComplex
        ⟨decode4 (input event).a, decode4 (input event).b⟩
        ⟨decode4 (input event).c, decode4 (input event).d⟩) :=
  documented_delivery c input event

example (c : Config) (input : History) (event : Nat) :
    (runPackedOutput c input (event + latency c)).map
      (fun p => (p.1, decodePacked p.2)) =
      some (event, documentedProduct (input event)) := by
  rw [documented_ports, (documented_product (input event)).2]

example (c : Config) (event : Nat) :
    runOutput c (fun _ => ⟨0, 1, 1, 0⟩) (event + latency c) =
      some (event, ⟨0, 1⟩) :=
  cross_term_delivery c event 0

example (c : Config) (input : History) (t : Nat) :
    runOutput c input t = specification c input t := complete_contract c input t

example (c : Config) (input : History) (t : Nat) :
    runOutput c input t = execute c input t := runOutput_eq_execute c input t

example (hi lo : Nibble) :
    romProduct hi lo = decode4 hi * decode4 lo := romProduct_correct hi lo

example (x : Sample) : decodeOutput (encodedOutput x) = specValue x := encodedOutput_exact x

example (c : Config) (input : History) (event : Nat) :
    runPackedOutput c input (event + latency c) =
      some (event, packComplex (specValue (input event))) := packed_delivery c input event

example (c : Config) (input : History) (t event : Nat) (value : PackedComplex)
    (h : runPackedOutput c input t = some (event, value)) :
    value.format = outputFormat ∧ decodePacked value = specValue (input event) :=
  ⟨packed_metadata c input t event value h, packed_output_exact c input t event value h⟩

example (m a : Nat) : resolve ⟨(m : Int), (a : Int)⟩ = .ok ⟨m, a⟩ := every_latency_pair m a

example (c : Config) (input : History) (t : Nat) :
    runState c input t = stateAt c input t := runState_eq_stateAt c input t

example : circuitValue signSample = ⟨-1, 0⟩ := nonconjugating_sign_witness

example : circuitValue headroomSample = ⟨0, 128⟩ ∧
    (encodedOutput headroomSample).2.val = 128 := headroom_witness

end Casper.Cmult4bitBr.PublicClient
