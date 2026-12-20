import CasperLean.Candidates

/- Public-client access through the generated candidate API. -/
namespace CasperLean.MirrorSpectrumFull.PublicClient

#check CasperLean.MirrorSpectrumFull.resolution_partition
#check CasperLean.MirrorSpectrumFull.resolve_valid
#check CasperLean.MirrorSpectrumFull.active_success
#check CasperLean.MirrorSpectrumFull.zero_priority
#check CasperLean.MirrorSpectrumFull.child_parameters
#check CasperLean.MirrorSpectrumFull.control_latency
#check CasperLean.MirrorSpectrumFull.productive_configuration
#check CasperLean.MirrorSpectrumFull.counter_correct
#check CasperLean.MirrorSpectrumFull.counter_reset_priority
#check CasperLean.MirrorSpectrumFull.counter_stall
#check CasperLean.MirrorSpectrumFull.counter_range
#check CasperLean.MirrorSpectrumFull.one_bit_never_selects
#check CasperLean.MirrorSpectrumFull.delay_composition
#check CasperLean.MirrorSpectrumFull.fanoutNode_correct
#check CasperLean.MirrorSpectrumFull.replicateSelect_correct
#check CasperLean.MirrorSpectrumFull.resolved_contract
#check CasperLean.MirrorSpectrumFull.complete_contract
#check CasperLean.MirrorSpectrumFull.empty_no_ports
#check CasperLean.MirrorSpectrumFull.incompatible_width_rejected
#check CasperLean.MirrorSpectrumFull.compile_interface
#check CasperLean.MirrorSpectrumFull.compile_paths
#check CasperLean.MirrorSpectrumFull.conj_correct
#check CasperLean.MirrorSpectrumFull.conj_coherent
#check CasperLean.MirrorSpectrumFull.scalar_fixed_exact
#check CasperLean.MirrorSpectrumFull.scalar_fixed_minimum
#check CasperLean.MirrorSpectrumFull.scalar_fixed_residual
-- The high Fix_4_3 lane encodes 0 - 1j. Its conjugate reaches 0 + 7/8 j.
example : conjExec 16 arithmeticWitness 0x0800 = .ok 0x0700 := by decide

#check CasperLean.MirrorSpectrumFull.minimum_saturate_witness
#check CasperLean.MirrorSpectrumFull.run_minimum_imaginary_saturate
#check CasperLean.MirrorSpectrumFull.scalar_floating_payload
#check CasperLean.MirrorSpectrumFull.scalar_floating_sign
#check CasperLean.MirrorSpectrumFull.public_metadata
#check CasperLean.MirrorSpectrumFull.sideband_delivery
#check CasperLean.MirrorSpectrumFull.direct_delivery
#check CasperLean.MirrorSpectrumFull.reordered_delivery
#check CasperLean.MirrorSpectrumFull.event_origin
#check CasperLean.MirrorSpectrumFull.no_duplication
#check CasperLean.MirrorSpectrumFull.event_order
#check CasperLean.MirrorSpectrumFull.startup_no_event
#check CasperLean.MirrorSpectrumFull.every_clock_produces
#check CasperLean.MirrorSpectrumFull.productive_operation
#check CasperLean.MirrorSpectrumFull.prefix_consistency
#check CasperLean.MirrorSpectrumFull.logic_and_dsp_reordered_age_trace
#check CasperLean.MirrorSpectrumFull.disabled_data_still_advances
#check CasperLean.MirrorSpectrumFull.reset_while_disabled_changes_selection
#check CasperLean.MirrorSpectrumFull.equal_payload_distinct_event_trace
#check CasperLean.MirrorSpectrumFull.floating_startup_is_raw_zero
#check CasperLean.MirrorSpectrumFull.one_bit_all_direct_events_delivered

#check CasperLean.MirrorSpectrumFull.normalized_child_width
#check CasperLean.MirrorSpectrumFull.single_precision_width
#check CasperLean.MirrorSpectrumFull.conjugate_bus_not_cropped
#check CasperLean.MirrorSpectrumFull.pre_delay_nonnegative
#check CasperLean.MirrorSpectrumFull.selector_depth_bounded
#check CasperLean.MirrorSpectrumFull.effective_delay_partition
#check CasperLean.MirrorSpectrumFull.dsp_latency_shared
#check CasperLean.MirrorSpectrumFull.effective_latency_shared
#check CasperLean.MirrorSpectrumFull.selector_upgrade_target
#check CasperLean.MirrorSpectrumFull.existing_legacy_selector_upgraded
#check CasperLean.MirrorSpectrumFull.independent_upgrade_targets
#check CasperLean.MirrorSpectrumFull.generated_node_iff
#check CasperLean.MirrorSpectrumFull.generated_wire_ports
#check CasperLean.MirrorSpectrumFull.generated_wire_endpoints
#check CasperLean.MirrorSpectrumFull.internal_lane_wiring
#check CasperLean.MirrorSpectrumFull.replica_register_wiring
#check CasperLean.MirrorSpectrumFull.replica_register_reachable
#check CasperLean.MirrorSpectrumFull.replica_leaf_reachable
#check CasperLean.MirrorSpectrumFull.selector_output_path
#check CasperLean.MirrorSpectrumFull.conjugate_branch_wiring
#check CasperLean.MirrorSpectrumFull.control_internal_wiring
#check CasperLean.MirrorSpectrumFull.data_output_driver
#check CasperLean.MirrorSpectrumFull.sync_output_driver
#check CasperLean.MirrorSpectrumFull.valid_output_driver
#check CasperLean.MirrorSpectrumFull.public_output_drivers
#check CasperLean.MirrorSpectrumFull.complete_structural_contract

example (r : RawConfig) :
    ComplexConjFull.effectiveWidth (childRaw r) = parentWidth r :=
  normalized_child_width r

example (r : RawConfig) (hD : 0 ≤ directDelay r) :
    0 ≤ preDelay r ∧ (preDelay r).toNat + selectDelay r = (directDelay r).toNat :=
  ⟨pre_delay_nonnegative r hD, effective_delay_partition r hD⟩

example (r : RawConfig) (hm : r.negateMode.toLower = "dsp48e") :
    (childRaw r).latency = 3 ∧ directDelay r = 1 + r.bramLatency + 3 :=
  dsp_latency_shared r hm

example (index : Nat) (conjugatorCurrent : Bool) :
    upgradeRequests index conjugatorCurrent true false =
      conjugatorUpgrade index conjugatorCurrent ++ [selectorName index] :=
  independent_upgrade_targets index conjugatorCurrent

example (inputWidth : Nat) (c : Circuit) (hc : c.Valid) (bits : Nat) :
    c.totalWidth = c.child.totalWidth ∧
      conjExec inputWidth c bits = ComplexConjFull.eval inputWidth c.child bits :=
  conjugate_bus_not_cropped inputWidth c hc bits

example (c : Circuit) (node : GraphNode) :
    node ∈ (compile c).nodes ↔ NodePresent c node :=
  generated_node_iff c node

example (c : Circuit) (hc : c.Valid) (w : GraphWire)
    (hw : w ∈ (compile c).wires) :
    w.source ∈ (compile c).nodes ∧ w.target ∈ (compile c).nodes :=
  generated_wire_endpoints c hc w hw

example (c : Circuit) (hc : c.Valid) (w : GraphWire)
    (hw : w ∈ (compile c).wires) : WirePresent c w :=
  generated_wire_ports c hc w hw

example (c : Circuit) (k : Stream) (lane : Nat) (hl : lane < c.count) :
    wire (replicaLeaf c k lane) (.replicaJoin k) 1 (lane + 1) ∈ (compile c).wires ∧
    wire (.muxSelExpand k) (.muxLane k lane) (lane + 1) 1 ∈ (compile c).wires ∧
    wire (.muxDirectExpand k) (.muxLane k lane) (lane + 1) 2 ∈ (compile c).wires ∧
    wire (.muxReorderedExpand k) (.muxLane k lane) (lane + 1) 3 ∈ (compile c).wires ∧
    wire (.muxLane k lane) (.muxJoin k) 1 (lane + 1) ∈ (compile c).wires :=
  internal_lane_wiring c k lane hl

example (c : Circuit) (k : Stream) (stage node : Nat)
    (hs : stage < c.selectLatency)
    (hn : node < fanoutWidth c.count c.selectLatency (stage + 1)) :
    wire (replicaPredecessor c k stage node) (.replicaReg k stage node) ∈
      (compile c).wires := replica_register_wiring c k stage node hs hn

example (c : Circuit) (hc : c.Valid) (k : Stream) (lane : Nat) (hl : lane < c.count) :
    WireReachable (compile c).wires (.replicaIn k) (replicaLeaf c k lane) :=
  replica_leaf_reachable c hc k lane hl

example (c : Circuit) (hc : c.Valid) (k : Stream) :
    WireReachable (compile c).wires .relational (.dataOut k) :=
  selector_output_path c hc k

example (c : Circuit) (k : Stream) :
    wire (.conjExpand k) (.conjRealDelay k) ∈ (compile c).wires ∧
    wire (.conjRealDelay k) (.conjJoin k) ∈ (compile c).wires ∧
    wire (.conjExpand k) (.conjImagNegate k) 2 ∈ (compile c).wires ∧
    wire (.conjImagNegate k) (.conjJoin k) 1 2 ∈ (compile c).wires :=
  conjugate_branch_wiring c k

example (c : Circuit) :
    wire .syncDelay0 .counter ∈ (compile c).wires ∧
    wire .counter .relational ∈ (compile c).wires ∧
    wire .threshold .relational 1 2 ∈ (compile c).wires ∧
    (c.async = true → wire .enDelay0 .counter 1 2 ∈ (compile c).wires) :=
  control_internal_wiring c

example (c : Circuit) (hc : c.Valid) (k : Stream) :
    wire (.muxOut k) (.dataOut k) ∈ (compile c).wires ∧
    WireReachable (compile c).wires (.direct k) (.dataOut k) ∧
    WireReachable (compile c).wires (.reordered k) (.dataOut k) :=
  data_output_driver c hc k

example (c : Circuit) (ha : c.async = true) :
    wire .enDelay1 .dvalid ∈ (compile c).wires ∧
    WireReachable (compile c).wires .en .dvalid := valid_output_driver c ha

example (c : Circuit) (hc : c.Valid) (name : String) (port : Nat)
    (hp : (name, port) ∈ (compile c).outputPorts) :
    ∃ output input driver, publicOutputNode name = some output ∧ input ≠ output ∧
      wire driver output ∈ (compile c).wires ∧
      WireReachable (compile c).wires input output :=
  public_output_drivers c hc name port hp

example (c : Circuit) (hc : c.Valid) :
    (∀ w ∈ (compile c).wires,
      w.source ∈ (compile c).nodes ∧ w.target ∈ (compile c).nodes ∧ WirePresent c w) ∧
    (∀ name port, (name, port) ∈ (compile c).outputPorts →
      ∃ output input driver, publicOutputNode name = some output ∧ input ≠ output ∧
        wire driver output ∈ (compile c).wires ∧
        WireReachable (compile c).wires input output) := complete_structural_contract c hc

example (r : RawConfig) :
    (∃ e, resolve r = .error e) ∨ resolve r = .ok none ∨
      ∃ c, resolve r = .ok (some c) ∧ c.Valid := resolution_partition r

example (width : Nat) (controls : Nat → Control) (t : Nat) :
    counter width controls t = counterSpec width controls t :=
  counter_correct width controls t

example (width : Nat) (controls : Nat → Control) (t : Nat)
    (hr : (controls t).reset = true) : counter width controls (t + 1) = 0 :=
  counter_reset_priority width controls t hr

example (r : RawConfig) (w : InputWidths) (x : Inputs) (t : Nat) :
    executeResolved r w x t = resolvedSpecification r w x t :=
  resolved_contract r w x t

example (c : Circuit) (hc : c.Valid) (w : InputWidths) (x : Inputs) (t : Nat) :
    run c w x t = specification c w x t := complete_contract c hc w x t

example (c : Circuit) (hc : c.Valid) (w : InputWidths) (x : Inputs)
    (i j : Stream) (t u : Nat) (o : Origin)
    (ht : ((run c w x t).data i).origin = some o)
    (hu : ((run c w x u).data j).origin = some o) : t = u ∧ i = j :=
  no_duplication c hc w x i j t u o ht hu

example (c : Circuit) (hc : c.Valid) (w : InputWidths) (x y : Inputs)
    (T t : Nat) (ht : t ≤ T) (h : AgreeThrough x y T) :
    run c w x t = run c w y t := prefix_consistency c hc w x y T t ht h

example (c : Circuit) (hc : c.Valid) (hF : c.fftBits = 1)
    (w : InputWidths) (x : Inputs) (k : Stream) (s : Nat) :
    (run c w x (s + c.totalLatency)).data k =
      ⟨some ⟨s, k, .direct⟩, .ok (cropMSB (w.direct k) c.totalWidth (x.direct s k))⟩ :=
  one_bit_all_direct_events_delivered c hc hF w x k s

end CasperLean.MirrorSpectrumFull.PublicClient

