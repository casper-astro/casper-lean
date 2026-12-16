import CasperLean.Candidates

/- The pending public API supplies the exact composition theorem and its
   initialization contract. No private implementation import is needed. -/
namespace FftPublicClient

theorem descendant_availability (parameters : Casper.FftFamily.Parameters)
    (bcuSync finalSync : Bool) (ready : Casper.FftFamily.FreshReady parameters) :
    Casper.FftFamily.descendantsReady parameters bcuSync finalSync = true ↔
      ∃ network : Casper.FftFamily.Network, network.source = parameters ∧
        network.bcuSyncEnable = bcuSync ∧ network.finalSyncEnable = finalSync :=
  Casper.FftFamily.descendants_ready_iff_network parameters bcuSync finalSync ready

theorem composition (network : Casper.FftFamily.Network)
    (environment : Casper.FftFamily.Environment network)
    (input : Nat → Casper.FftFamily.Input) :
    Casper.FftFamily.FamilyContract network environment input
      (Casper.FftFamily.execute network environment input) :=
  Casper.FftFamily.full_contract network environment input

theorem structural (parameters : Casper.FftFamily.Parameters) :
    Casper.FftFamily.StructuralContract parameters
      (Casper.FftFamily.requestedPlan parameters) :=
  Casper.FftFamily.structural_contract parameters

theorem data_port_numbers (p : Casper.FftFamily.Parameters) (s n : Nat)
    (hs : s < Casper.FftFamily.streams p) (hn : n < Casper.FftFamily.lanes p) :
    (Casper.FftFamily.requestedPlan p).inputs[s * Casper.FftFamily.lanes p + n + 2]? =
      some ⟨3 + s * Casper.FftFamily.lanes p + n, Casper.FftFamily.dataPortName p "in" s n⟩ ∧
    (Casper.FftFamily.requestedPlan p).outputs[s * Casper.FftFamily.lanes p + n + 1]? =
      some ⟨2 + s * Casper.FftFamily.lanes p + n, Casper.FftFamily.dataPortName p "out" s n⟩ :=
  Casper.FftFamily.indexed_public_ports p _ (structural p) s n hs hn

theorem finite_prefix_length (network : Casper.FftFamily.Network)
    (environment : Casper.FftFamily.Environment network)
    (input : Nat → Casper.FftFamily.Input) (length : Nat) :
    (Casper.FftFamily.run network environment input length).length = length :=
  Casper.FftFamily.run_length network environment input length

theorem graph (p : Casper.FftFamily.Parameters) :
    Casper.FftFamily.generatedNodes p = Casper.FftFamily.requiredNodes p ∧
    Casper.FftFamily.generatedWires p = Casper.FftFamily.requiredWires p :=
  Casper.FftFamily.generated_graph_complete p

theorem stream_widths (n : Casper.FftFamily.Network) :
    Casper.FftFamily.OverflowTypesAgree n :=
  Casper.FftFamily.overflow_width_compatible n

end FftPublicClient
