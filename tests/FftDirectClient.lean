import CasperLean.Candidates

/- External client: use only the generated submitted-family public surface. -/
namespace Casper.FftDirectFamily.Client

open Casper.FftDirectFamily

#check family_contract
#check request_partition
#check each_child_contract
#check network_source_resolution
#check port_alias_diagnostic_complete
#check zero_streams_rejected_after_setup
#check final_frame_identity
#check final_frame_delivery
#check final_frame_no_duplication
#check final_frame_order
#check final_frame_startup
#check final_frame_clock_formula
#check final_sync_delivery
#check final_valid_delivery
#check final_data_delivery
#check one_stage_numeric_delivery
#check one_stage_numeric_progress
#check witness_every_frame_delivered
#check network_numeric_delivery
#check network_numeric_progress
#check stage_numeric_completion_unused
#check tail_every_frame_delivered

example (network : Network) (env : Environment network) (input : Nat → Input) :
    FamilyContract network env input (execute network env input) :=
  family_contract network env input

example (network : Network) : allChildrenReady network.source = true :=
  network_children_ready network

example (network : Network) (env : Environment network) (input : Nat → Input)
    (length : Nat) : (run network env input length).length = length :=
  run_length network env input length

example (network : Network) (env : Environment network) (input : Nat → Input)
    (stage group time : Nat) :
    (stageInputs network env input stage group time).shift =
      decide ((input time).shift / 2 ^ stage % 2 = 1) :=
  shift_is_current_external_clock network env input stage group time

example (network : Network) (env : Environment network) (input : Nat → Input)
    (event : Nat) :
    (execute network env input (event + finalControlLatency network env)).sync =
      some (input event).sync :=
  final_sync_delivery network env input event

#check cache_match_exact
#check selectors_force_redraw
#check edited_cell_source
#check generated_graph_complete
#check public_drivers
#check network_split_width
#check network_final_width
#check invalid_selector_no_partial_plan
#check path_sidebands_aligned
#check ordinary_network_total
#check growing_source_slice_preserves_low_bits

example (p : Parameters) : AliasFreeInterface p := all_ports_injective p

example (network : Network) (i g : Nat)
    (hi : i < stageCount network.source) (hg : g < 2 ^ i) :
    Casper.ButterflyDirectFamily.publicBusWidth (network.child i g) =
      2 * intermediateHalfWidth network.source i :=
  network_split_width network i g hi hg

example (p : Parameters) (h : ReadyForChildren p) (dst : Node)
    (row : List (Node × Nat)) (hw : generatedWires p dst = some row) :
    ∀ src ∈ row, src.1 ∈ generatedNodes p ∧ 1 ≤ src.2 ∧ src.2 ≤ outputArity p src.1 :=
  (generated_graph_complete p h dst).2.2 row hw

end Casper.FftDirectFamily.Client
