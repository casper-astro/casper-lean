import CasperLean.Candidates

namespace Casper.Blocks.AdderTreeFamily.Client
open Casper.HW Casper.HW.Netlist Casper.Blocks Casper.Fixed

/-! Public theorem inventory. No imports from implementation modules. -/

#check full_family_configuration_partition
#check full_family_disabled_fixed_contract
#check full_family_enabled_fixed_contract
#check floating_full_family_contract
#check sourceConfig_partition
#check legacy_configuration_partition
#check legacy_negative_latency_clamped
#check resolved_inports_fresh_disabled
#check resolved_inports_fresh_enabled_multi
#check resolved_inports_fresh_enabled_one
#check resolved_outports_always
#check dataSource_lanes
#check dataSource_no_delay_iff_pow2
#check floating_three_source
#check source_defaults_differ
#check signed_run_contract
#check signed_sem_contract
#check decoded_sem
#check signed_startup
#check signed_delivery_events
#check stream_delivery
#check productive_negative_all_widths
#check addFullEval_val_exact
#check addFullEval_scaled_sum
#check adderTree_run_optional_exact
#check adderTree_run_optional_presence_iff
#check adderTree_optional_current_none_poisons
#check general_fixed_run_contract
#check general_fixed_sem_contract
#check general_fixed_decoded_sum
#check unsigned_run_contract
#check unsigned_productive_all_widths
#check mixed_sign_unequal_bp_witness
#check prim_enSem_eq_enabledDelaySpec
#check prim_enSem_missing_en_poisons
#check enabledOriginStep_compose
#check enabledOriginStep_progress
#check adderTreeEnabledNetlist_ports
#check adderTreeEnabledNetlist_ports_resolved
#check adderTreeEnabledNetlist_run_refine
#check enabledThree_eq_netlist_run
#check enabled_all_count_run_contract
#check enabled_pow2_coherent_contract
#check enabled_pow2_identity_order
#check enabled_pow2_progress
#check enabled_all_true_matches_disabled
#check enabled_zero_latency_all_count
#check enabled_missing_dv_poisons_all_count
#check enabled_productive_witness
#check enabled_three_all_services
#check enabled_even_nonzero_holds
#check enabled_missing_poison
#check enabled_zero_latency_ignores_enable
#check roundNormal_contract
#check roundNormal_nearest
#check roundNormal_ties_even
#check encodeFloatInteger_contract
#check addFloat_contract
#check subnormal_input_flushed
#check floating_singleton_passthrough
#check float_single_four_sum_witness
#check float_single_nonassociative_witness
#check float_single_subnormal_flush_witness
#check float_single_underflow_flush_witness
#check float_single_overflow_inf_witness
#check float_single_inf_cancel_nan_witness
#check float_single_signed_zero_witness
#check float_custom_half_witness
#check validation_exact
#check reject_count
#check reject_latency
#check custom_failure_order
#check custom_width_exact
#check settings_exact
#check rejected_no_source
#check stages_exact
#check stages_minimal
#check stages_boundary
#check total_latency_exact
#check floating_all_cast
#check sourceForConfig_lanes
#check named_ports
#check physical_inputs
#check physical_outputs
#check numbering_exact
#check obsolete_exact
#check obsolete_inputs_order
#check enabled_inputs_all
#check first_value_exact
#check parse_scalars
#check read_config_exact
#check direct_default_config
#check callbacks_exact
#check mask_disclosure
#check loader_omitted
#check loader_last
#check loader_empty
#check state_key_exact
#check cache_exact
#check cache_collision_miss
#check empty_exact
#check reuse_exact
#check wires_exact
#check sync_draw_exact
#check lane_draw_exact
#check operand_exact
#check operation_exact
#check output_exact
#check generated_nodes_exact
#check singleton_pins
#check preflight_exact
#check hit_exact
#check miss_exact
#check stage_indexed
#check reduction_step
#check stable_origins
#check fixed_aligned_run
#check saved_controls
#check saved_graph
#check decoded_fields
#check float_wire_exact
#check failure_step
#check failure_root
#check bad_lane_rejected
#check update_mask_exact
#check link_changes_exact
#check saved_parameters
#check delay_recovery
#check direct_enable
#check enabled_implementation
#check complete_three_wiring
#check floating_stall_results
#check leafClock_aligned
#check fixed_frame_aligned
#check enabled_sync_exact
#check enabled_three_aligned
#check enabledOriginStep_strict_on_advance
#check width_check_exact
#check invalid_float_rejected
#check floatTreeStage_getD
#check floatTreeFold_cons_cons
#check floating_all_mode_contract
#check custom_format_checked
#check floating_single_effective_format
#check floating_custom_effective_format
#check float_steps
#check general_fixed_out_arith
#check general_fixed_out_bp
#check executable_settings
#check executable_names
#check executable_wires

/-! Use the exported propositions at the public boundary. -/

example (p : SourceConfig) : FullFamilyBranch p := full_family_configuration_partition p

example (p : SourceConfig) (bad : validation p ≠ none) :
    sourceForConfig p = none := rejected_no_source p bad

example (h : StateKey → Nat) (a b : Arguments) (hne : a ≠ b) :
    sameState h (some ⟨3,some (h (stateArgs a)),stateArgs b⟩) a = false :=
  cache_collision_miss h a b hne

example (args : Arguments) (n : Nat) :
    simulinkResolveInports libraryTemplateInports
      (readConfig (("dvalid_en",.text "on") :: args)) n = [.dvIn,.sync] ++ (List.range n).map PortId.din :=
  (direct_enable args n).2

example (old : List PortId) : simulinkResolveOutports old = [.syncOut, .dout] :=
  physical_outputs old

example (old : List PortId) (p : SourceConfig) (n : Nat) :
    simulinkResolveInports old p n =
      (if p.dvalidEn then [.dvIn, .sync] else [.sync]) ++ (List.range n).map PortId.din :=
  physical_inputs old p n

example (p : SourceConfig) (hf : p.floatingPoint = true) (ok : validation p = none)
    (en : Nat → Bool) (ins : Nat → Nat → Option WireVal) (i : Nat) (hi : i < p.nInputs.toNat)
    (absent : ∀ s, ins i s = none) (t : Nat) :
    evalFloatForConfig p en ins t = none :=
  bad_lane_rejected p hf ok en ins i hi (by simp [absent]) t

example (n L t : Nat) (en : Nat → Bool) (i : Fin n) :
    leafClock n L en i t = if Nat.clog 2 n * L = 0 then some t
      else ((List.range t).filter en).reverse[Nat.clog 2 n * L - 1]? :=
  stable_origins n L t en i

example : sourceStages (2^49+1) = 50 := stages_boundary

example : stalledHalf 10 5 = (some 18688,some 1) := floating_stall_results.2.2.2

/-! Literal controls for the replayable mutation tests. -/

example :
    validation { nInputs := 0 } = some .count := by decide +kernel

example :
    validation { nInputs := 9007199254740993 } = some .count := by decide +kernel

example :
    validation { latency := -1 } = some .latency := by decide +kernel

example :
    validation { latency := 9007199254740993 } = some .latency := by decide +kernel

example :
    validation { nInputs := 9007199254740992, latency := 9007199254740992 } = none := by decide +kernel

example :
    validation { floatingPoint := true } = none := by decide +kernel

example :
    validation { floatType := 2 } = none := by decide +kernel

example :
    validation { floatingPoint := true, floatType := 2, nInputs := 1, expWidth := 0, fracWidth := 0 } = some .exponent := by decide +kernel

example :
    validation { floatingPoint := true, floatType := 2, nInputs := 1, expWidth := 1, fracWidth := 0 } = some .fraction := by decide +kernel

example :
    validation { floatingPoint := true, floatType := 2, nInputs := 1, expWidth := 2147483648, fracWidth := 1 } = some .exponent := by decide +kernel

example :
    validation { floatingPoint := true, floatType := 2, nInputs := 1, expWidth := 1, fracWidth := 2147483648 } = some .fraction := by decide +kernel

example :
    validation { floatingPoint := true, floatType := 2, nInputs := 1, expWidth := 1, fracWidth := 1 } = none := by decide +kernel

example :
    validation { floatingPoint := true, floatType := 2, nInputs := 2, expWidth := 3, fracWidth := 4 } = some .exponent := by decide +kernel

example :
    validation { floatingPoint := true, floatType := 2, nInputs := 2, expWidth := 17, fracWidth := 4 } = some .exponent := by decide +kernel

example :
    validation { floatingPoint := true, floatType := 2, nInputs := 2, expWidth := 8, fracWidth := 3 } = some .fraction := by decide +kernel

example :
    validation { floatingPoint := true, floatType := 2, nInputs := 2, expWidth := 8, fracWidth := 65 } = some .fraction := by decide +kernel

example :
    validation { floatingPoint := true, floatType := 2, nInputs := 2, expWidth := 4, fracWidth := 6 } = some .normalize := by decide +kernel

example :
    validation { floatingPoint := true, floatType := 2, nInputs := 3, expWidth := 4, fracWidth := 5 } = none := by decide +kernel

example :
    validation { floatingPoint := true, floatType := 2, nInputs := 3, expWidth := 16, fracWidth := 64 } = none := by decide +kernel

example :
    selectedFraction { floatingPoint := true, floatType := 2, nInputs := 3, expWidth := 5, fracWidth := 11 } = 11 ∧
    selectedFraction maskDefaults = 24 := by decide +kernel

example :
    selectedExponent { floatingPoint := true, floatType := 2, nInputs := 3, expWidth := 5, fracWidth := 11 } = 5 ∧
    selectedExponent maskDefaults = 8 := by decide +kernel

example :
    packedWidth { floatingPoint := true, floatType := 2, nInputs := 3, expWidth := 5, fracWidth := 11 } = some 16 ∧
    packedWidth maskDefaults = none := by decide +kernel

example :
    gate { dvalidEn := true } = true ∧
    gate { dvalidEn := true, latency := 0 } = false ∧
    gate maskDefaults = false := by decide +kernel

example :
    addSettings { adderImp := "Behavioral" } false = ⟨1,false,true,"Fabric"⟩ ∧
    addSettings { adderImp := "on", firstStageHdl := false } true = ⟨1,false,true,"on"⟩ ∧
    addSettings { adderImp := "DSP48", dvalidEn := true } false = ⟨1,true,false,"DSP48"⟩ := by decide +kernel

example :
    integral (.number "int8" 3) = 3 := by decide +kernel

example :
    integral (.logical false) = 0 := by decide +kernel

example :
    integral (.logical true) = 1 := by decide +kernel

example :
    integral (.text "1") = -1 := by decide +kernel

example :
    checkbox (.text "on") = true := by decide +kernel

example :
    checkbox (.number "single" 2) = false := by decide +kernel

example :
    checkbox (.logical true) = true := by decide +kernel

example :
    checkbox (.other "double" [1,2] "1,1") = false := by decide +kernel

example :
    customSelector (.text "custom") = true := by decide +kernel

example :
    customSelector (.number "uint8" 2) = true := by decide +kernel

example :
    customSelector (.logical true) = false := by decide +kernel

example :
    firstValue "k" [("q",.text "k"),("k",.logical true),("k",.logical false)] = some (.logical true) := by decide +kernel

example :
    readConfig [("latency",.number "double" 6),("n_inputs",.number "int32" 5),("first_stage_hdl",.text "on"),("adder_imp",.text "DSP48"),("dvalid_en",.text "on"),("floating_point",.logical true),("float_type",.text "custom"),("exp_width",.number "double" 5),("frac_width",.number "double" 11)] = ⟨5,6,true,"DSP48",true,true,2,5,11⟩ := by decide +kernel

example :
    (readConfig [("latency",.number "double" 0),("csp_latency",.number "double" 3)]).latency = 3 := by decide +kernel

example :
    (readConfig [("adder_imp",.logical false)]).adderImp = "" := by decide +kernel

example :
    (directDefaults.length = 9 ∧
    firstValue "n_inputs" directDefaults = some (.number "double" 3) ∧
    firstValue "first_stage_hdl" directDefaults = some (.text "off")) := by decide +kernel

example :
    loadSlot (fun _ => "2") "k" "old" [("other",.text "x")] = "old" ∧
    loadSlot (fun _ => "2") "k" "old" [("k",.text "x"),("k",.logical false)] = "2" ∧
    loadSlot (fun _ => "2") "k" "old" [("k",.text "x")] = "x" := by decide +kernel

example :
    loadMask (fun _ => "") [] = maskValues := by decide +kernel

example :
    callbackEnables true "off" "custom" true = (false,false,false) ∧
    callbackEnables false "off" "custom" true = (true,true,true) ∧
    callbackEnables true "on" "single" false = (true,false,false) := by decide +kernel

example :
    maskTable[6]? = some ("float_type","radiobutton","single",true,false,true) := by decide +kernel

example :
    readConfig maskCall = maskDefaults := by decide +kernel

example :
    savedChoices[1]? = some ("float_type",["single","custom"]) := by decide +kernel

example :
    ("precision","Full") ∈ savedSelectors := by decide +kernel

example :
    (stateArgs [("k",.logical true)]) = (("defaults",directDefaults),[("adder_tree_draw_version",.number "double" 5),("draw_version",.number "double" 3),("k",.logical true)]) := by decide +kernel

example :
    sameState (fun _ => 7) (some ⟨3,some 7,stateArgs []⟩) [] = true ∧
    sameState (fun _ => 7) none [] = false ∧
    sameState (fun _ => 7) (some ⟨3,some 8,stateArgs []⟩) [] = false ∧
    sameState (fun _ => 7) (some ⟨3,some 7,stateArgs [("k",.logical true)]⟩) [] = false := by decide +kernel

example :
    emptyCheck true true true true none = some .unresolved ∧
    emptyCheck true true true true (some true) = none ∧
    emptyCheck true true true true (some false) = some .empty ∧
    emptyCheck true true true false none = some .empty ∧
    emptyCheck false true true true none = none := by decide +kernel

example :
    childAction "x" [("y",1)] false false = .create ∧
    childAction "x" [("x",1),("x",1)] false false = .replace 1 ∧
    childAction "x" [("x",1)] false true = .keep 1 ∧
    childAction "x" [("x",1),("x",2)] true true = .conflict := by decide +kernel

example :
    linkChanges false [("munge",.text "unmask")] = [.disableLink,.removeMask] ∧
    linkChanges true [] = [] ∧
    (linkChanges false [("munge",.text "dumbdown")]).length = 5 := by decide +kernel

example :
    backPopulate [("k",.logical true),("k",.logical false)] "k" = some (.inr (.logical false)) := by decide +kernel

example :
    (initializeTree "adder_tree" [] (fun _ => 1) none [] false none none).trace.length = 8 ∧
    (initializeTree "adder_tree" [] (fun _ => 1) none [] true none none).cache = none ∧
    (initializeTree "wrong" [] (fun _ => 1) none [] false none none).error = some .mask ∧
    (initializeTree "adder_tree" [] (fun _ => 1) none [] false (some .empty) none).error = some .empty ∧
    (initializeTree "adder_tree" [] (fun _ => 1) none [] false none (some .child)).error = some .child := by decide +kernel

example :
    (initializeTree "adder_tree" [] (fun _ => 1) (some ⟨3,some 1,stateArgs []⟩) [] false none (some .child)).trace = [] := by decide +kernel

example :
    desiredInputs { nInputs := 1, dvalidEn := true } 1 = [.dvIn,.sync,.din 0] ∧
    desiredInputs maskDefaults 2 = [.sync,.din 0,.din 1] := by decide +kernel

example :
    inportRequests { nInputs := 1, dvalidEn := true } 1 = [⟨.dvIn,some 1⟩,⟨.sync,some 2⟩,⟨.din 0,some 3⟩] := by decide +kernel

example :
    outportRequests = [⟨.syncOut,some 1⟩,⟨.dout,some 2⟩] := by decide +kernel

example :
    simulinkResolveOutports [.dout,.syncOut] = [.syncOut,.dout] := by decide +kernel

example :
    simulinkResolveInports [.din 1,.din 0,.sync] maskDefaults 2 = [.sync,.din 0,.din 1] := by decide +kernel

example :
    obsoleteInputs [.din 3,.sync,.dvIn,.din 3,.din 2] maskDefaults 2 = [.din 3,.dvIn,.din 3,.din 2] :=
  by decide +kernel

example :
    obsoleteInputs [.din 2,.sync,.dvIn,.din 0] maskDefaults 2 = [.din 2,.dvIn] := by decide +kernel

example :
    sourceStages 0 = 0 ∧
    sourceStages 1 = 0 ∧
    sourceStages 5 = 3 := by decide +kernel

example :
    syncDelayLatency { nInputs := 3, dvalidEn := true } = 2 := by decide +kernel

example :
    sourceForConfig { nInputs := 1 } = some (.input 0) ∧
    sourceForConfig { latency := -1 } = none := by decide +kernel

example :
    dataSource { nInputs := 1, floatingPoint := true } 1 = some (.input 0) := by decide +kernel

example :
    sourceStage { floatingPoint := true, floatType := 2, nInputs := 3, expWidth := 5, fracWidth := 11 , dvalidEn := true } true [.input 0,.input 1,.input 2] = [.add ⟨1,true,true,"Fabric"⟩ (.floatCast 11 (some 16) (.input 0)) (.floatCast 11 (some 16) (.input 1)),.delay 1 true (.floatCast 11 (some 16) (.input 2))] := by decide +kernel

example :
    firstInput { floatingPoint := true, floatType := 2, nInputs := 3, expWidth := 5, fracWidth := 11 } true (.input 1) = .floatCast 11 (some 16) (.input 1) ∧
    firstInput { floatingPoint := true, floatType := 2, nInputs := 3, expWidth := 5, fracWidth := 11 } false (.input 1) = .input 1 := by decide +kernel

example :
    adderOps 1 = 1 ∧
    adderOps 5 = 11 := by decide +kernel

example :
    nodeInfo 3 2 = none ∧
    nodeInfo 3 4 = some (false,2) ∧
    nodeInfo 3 5 = some (true,3) ∧
    nodeInfo 1 1 = none := by decide +kernel

example :
    syncDraw { nInputs := 1, dvalidEn := true } = [⟨"sync_out",.output 1,["sync"]⟩,⟨"dv_term",.terminator,["dv_in"]⟩] ∧
    syncDraw { nInputs := 3, dvalidEn := true } = [⟨"sync_delay",.delay 2 true true,["sync","dv_in"]⟩,⟨"sync_out",.output 1,["sync_delay"]⟩] := by decide +kernel

example :
    laneDraw { floatingPoint := true, floatType := 2, nInputs := 3, expWidth := 5, fracWidth := 11 } 2 = [⟨"raw3",.unsigned 0,["din3"]⟩,⟨"width3",.width 16 true,["raw3"]⟩,⟨"reint3",.floatIn 11,["width3"]⟩] ∧
    laneDraw { floatingPoint := true, floatType := 2, nInputs := 1, expWidth := 1, fracWidth := 1 } 0 = [⟨"raw1",.unsigned 0,["din1"]⟩,⟨"width1",.width 2 false,["raw1"]⟩] ∧
    laneDraw { floatingPoint := true } 0 = [⟨"reint1",.floatIn 24,["din1"]⟩] ∧
    laneDraw maskDefaults 0 = [] := by decide +kernel

example :
    operand { floatingPoint := true, floatType := 2, nInputs := 3, expWidth := 5, fracWidth := 11 } 2 = "reint3" ∧
    operand { nInputs := 3, dvalidEn := true } 4 = "dly2" ∧
    operand { nInputs := 3, dvalidEn := true } 5 = "addr3" ∧
    operand { nInputs := 1, dvalidEn := true } 0 = "din1" := by decide +kernel

example :
    operation { floatingPoint := true, floatType := 2, nInputs := 3, expWidth := 5, fracWidth := 11 , dvalidEn := true } 3 = ⟨"addr1",.add ⟨1,true,true,"Fabric"⟩ true true,["reint1","reint2","dv_in"]⟩ ∧
    operation { floatingPoint := true, floatType := 2, nInputs := 3, expWidth := 5, fracWidth := 11 , dvalidEn := true } 4 = ⟨"dly2",.delay 1 true true,["reint3","dv_in"]⟩ ∧
    operation { floatingPoint := true, floatType := 2, nInputs := 3, expWidth := 5, fracWidth := 11 , dvalidEn := true } 5 = ⟨"addr3",.add ⟨1,true,false,"Fabric"⟩ true true,["addr1","dly2","dv_in"]⟩ := by decide +kernel

example :
    outputDraw { floatingPoint := true, floatType := 2, nInputs := 3, expWidth := 5, fracWidth := 11 } = [⟨"reint_out",.unsigned 0,["addr3"]⟩,⟨"dout",.output 2,["reint_out"]⟩] ∧
    outputDraw { nInputs := 1, dvalidEn := true } = [⟨"dout",.output 2,["din1"]⟩] := by decide +kernel

example :
    (generatedNodes { floatingPoint := true, floatType := 2, nInputs := 3, expWidth := 5, fracWidth := 11 , dvalidEn := true }).map Component.name = ["dv_in","sync","din1","din2","din3","sync_delay","sync_out","raw1","width1","reint1","raw2","width2","reint2","raw3","width3","reint3","addr1","dly2","addr3","reint_out","dout"] := by decide +kernel

example :
    ("reint3",1,"dly2",1) ∈ generatedWires { floatingPoint := true, floatType := 2, nInputs := 3, expWidth := 5, fracWidth := 11 , dvalidEn := true } ∧
    ("dv_in",1,"addr3",3) ∈ generatedWires { floatingPoint := true, floatType := 2, nInputs := 3, expWidth := 5, fracWidth := 11 , dvalidEn := true } ∧
    ("dv_in",1,"dly2",2) ∈ generatedWires { floatingPoint := true, floatType := 2, nInputs := 3, expWidth := 5, fracWidth := 11 , dvalidEn := true } ∧
    ("dv_in",1,"sync_delay",2) ∈ generatedWires { floatingPoint := true, floatType := 2, nInputs := 3, expWidth := 5, fracWidth := 11 , dvalidEn := true } ∧
    ("reint_out",1,"dout",1) ∈ generatedWires { floatingPoint := true, floatType := 2, nInputs := 3, expWidth := 5, fracWidth := 11 , dvalidEn := true } := by decide +kernel

example :
    enSrcs 3 2 = [1,0] ∧
    enSrcs 3 3 = [2] ∧
    enSrcs 3 7 = [4,5,0] ∧
    enSrcs 3 8 = [6,0] ∧
    enSrcs 3 9 = [7,8,0] ∧
    enSrcs 3 10 = [9] := by decide +kernel

example :
    enHdr 1 = 1 := by decide +kernel

example :
    eventTimes (fun t => decide (t = 0 ∨ t = 2)) 3 = [2,0] := by decide +kernel

example :
    enabledOriginStep 0 (fun t => decide (t = 0 ∨ t = 2)) 3 = some 3 ∧
    enabledOriginStep 2 (fun t => decide (t = 0 ∨ t = 2)) 3 = some 0 ∧
    enabledOriginStep 1 (fun t => decide (t = 0 ∨ t = 2)) 2 = some 0 := by decide +kernel

example :
    clockOriginStep 2 2 = some 0 ∧
    clockOriginStep 3 2 = none := by decide +kernel

example :
    enBit (witnessEnable 2) = some false ∧
    enBit (witnessEnable 3) = some true := by decide +kernel

example :
    pathStep 1 (fun t => decide (t = 0 ∨ t = 2)) false 2 = some 0 := by decide +kernel

example :
    delaySample 1 #[none,witnessEnable 0,witnessEnable 1] witnessA 2 = none ∧
    delaySample 1 #[none,witnessEnable 0,witnessEnable 1] witnessA 3 = witnessA[2]?.getD none ∧
    delaySample 0 #[] witnessA 2 = witnessA[2]?.getD none ∧
    delaySample 1 witnessStall witnessA 2 = witnessA[0]?.getD none ∧
    delaySample 1 witnessStall witnessA 0 = witnessSigned 0 := by decide +kernel

example :
    (enDelayS 1 witnessStall witnessA 3).size = 4 := by decide +kernel

example :
    addFullTy (mixedTys 0) (mixedTys 1) = { w := 8, arith := .signed, bp := 2 } ∧
    addFullTy (mixedTys 0) (mixedTys 0) = { w := 5, arith := .unsigned, bp := 0 } := by decide +kernel

example :
    optDelayStep 1 (fun t => witnessSigned (t+1)) 1 = witnessSigned 1 ∧
    optDelayStep 1 (fun t => witnessSigned (t+1)) 0 = witnessSigned 0 ∧
    optDelayStep 1 (fun t => if t = 1 then none else witnessSigned 4) 1 = none := by decide +kernel

example :
    (optAddStep 1 (fun t => witnessSigned (t+1)) (fun t => witnessSigned (2*t+2)) 1).map TV.bits = some 3 ∧
    (optAddStep 1 (fun t => witnessSigned (t+1)) (fun t => witnessSigned (2*t+2)) 0).map TV.bits = some 0 ∧
    (optAddStep 0 (fun t => witnessSigned (t+1)) (fun t => witnessSigned (2*t+2)) 1).map TV.bits = some 6 := by decide +kernel

example :
    (generalFixedWord 3 1 mixedTys mixedBits 2).bits = 24 ∧
    (generalFixedWord 3 1 mixedTys mixedBits 1).bits = 0 := by decide +kernel

example :
    floatDecode ⟨4,4⟩ 249 = .nan ∧
    floatDecode ⟨4,4⟩ 248 = .infinity true ∧
    floatDecode ⟨4,4⟩ 129 = .zero true ∧
    floatDecode ⟨4,4⟩ 137 = .finite (-9) ∧
    floatDecode ⟨4,4⟩ 16 = .finite 16 := by decide +kernel

example :
    floatFraction ⟨4,4⟩ 11 = 3 := by decide +kernel

example :
    floatSign ⟨4,4⟩ 128 = true := by decide +kernel

example :
    floatExponent ⟨4,4⟩ 144 = 2 := by decide +kernel

example :
    floatMagnitude ⟨4,4⟩ 19 = 22 ∧
    floatMagnitude ⟨4,4⟩ 2 = 0 := by decide +kernel

example :
    roundNormal ⟨4,4⟩ 17 = 16 ∧
    roundNormal ⟨4,4⟩ 19 = 18 := by decide +kernel

example :
    roundingScore ⟨4,4⟩ 19 17 = 3 ∧
    roundingScore ⟨4,4⟩ 19 18 = 2 := by decide +kernel

example :
    encodeFloatInteger ⟨4,4⟩ (-3) = 128 ∧
    encodeFloatInteger ⟨4,4⟩ 19 = 18 ∧
    encodeFloatInteger ⟨4,4⟩ 126976 = 120 := by decide +kernel

example :
    addFloatValues ⟨4,4⟩ .nan (.zero false) = 124 := by decide +kernel

example :
    addFloatValues ⟨4,4⟩ (.zero true) .nan = 124 := by decide +kernel

example :
    addFloatValues ⟨4,4⟩ (.infinity true) (.infinity false) = 124 := by decide +kernel

example :
    addFloatValues ⟨4,4⟩ (.infinity true) (.infinity true) = 248 := by decide +kernel

example :
    addFloatValues ⟨4,4⟩ (.infinity true) (.finite 9) = 248 := by decide +kernel

example :
    addFloatValues ⟨4,4⟩ (.finite 9) (.infinity false) = 120 := by decide +kernel

example :
    addFloatValues ⟨4,4⟩ (.zero true) (.zero false) = 0 := by decide +kernel

example :
    addFloatValues ⟨4,4⟩ (.zero true) (.finite 9) = 9 := by decide +kernel

example :
    addFloatValues ⟨4,4⟩ (.finite 8) (.zero true) = 8 := by decide +kernel

example :
    addFloatValues ⟨4,4⟩ (.finite 8) (.finite 8) = 16 := by decide +kernel

example :
    floatTreeStage ⟨4,4⟩ [8,8,9] = [16,9] ∧
    floatTreeStage ⟨4,4⟩ [] = [] := by decide +kernel

example :
    reinterpretToFloat 11 ⟨.fixed 16 true 7, 15360⟩ = some ⟨.float ⟨5,11⟩,15360⟩ ∧
    reinterpretToFloat 15 ⟨.fixed 16 true 7, 15360⟩ = none ∧
    reinterpretToFloat 1 ⟨.fixed 16 true 7, 15360⟩ = none := by decide +kernel

example :
    reinterpretToUnsigned ⟨.fixed 16 true 7, 15360⟩ = ⟨.fixed 16 false 0,15360⟩ := by decide +kernel

example :
    widthCheck (some 15) ⟨.fixed 16 true 7, 15360⟩ = none ∧
    widthCheck (some 16) ⟨.fixed 16 true 7, 15360⟩ = some ⟨.fixed 16 true 7, 15360⟩ ∧
    widthCheck none ⟨.fixed 16 true 7, 15360⟩ = some ⟨.fixed 16 true 7, 15360⟩ := by decide +kernel

example :
    evalFloatAddWire ⟨.float ⟨4,4⟩,8⟩ ⟨.float ⟨4,4⟩,9⟩ = some ⟨.float ⟨4,4⟩,16⟩ ∧
    evalFloatAddWire ⟨.float ⟨5,4⟩,8⟩ ⟨.float ⟨4,4⟩,9⟩ = none ∧
    evalFloatAddWire ⟨.fixed 16 true 7, 15360⟩ ⟨.fixed 16 true 7, 15360⟩ = none := by decide +kernel

example :
    addNodeStep ⟨1,true,false,"Fabric"⟩ (fun t => decide (t = 0 ∨ t = 2)) 2 = some 0 := by decide +kernel

example :
    delayNodeStep 1 true (fun t => decide (t = 0 ∨ t = 2)) 2 = some 0 := by decide +kernel

example :
    evalFloatForConfig { floatingPoint := true, floatType := 2, nInputs := 1, expWidth := 4, fracWidth := 4 } (fun t => decide (t = 0 ∨ t = 2)) (fun _ _ => some ⟨.fixed 16 true 7, 15360⟩) 1 = none ∧
    evalFloatForConfig { floatingPoint := true, floatType := 2, nInputs := 1, expWidth := 5, fracWidth := 11 } (fun t => decide (t = 0 ∨ t = 2)) (fun _ _ => some ⟨.fixed 16 true 7, 15360⟩) 1 = some ⟨.fixed 16 true 7, 15360⟩ ∧
    evalFloatForConfig { floatingPoint := true, floatType := 2, nInputs := 3, expWidth := 5, fracWidth := 11 } (fun t => decide (t = 0 ∨ t = 2)) (fun _ _ => some ⟨.fixed 16 true 7, 15360⟩) 2 = some ⟨.fixed 16 false 0,16896⟩ := by decide +kernel

example :
    evalFloatSourceTree (fun t => decide (t = 0 ∨ t = 2)) (fun _ _ => some ⟨.fixed 16 true 7, 15360⟩) (.floatCast 11 (some 15) (.input 0)) 0 = none ∧
    evalFloatSourceTree (fun t => decide (t = 0 ∨ t = 2)) (fun _ _ => some ⟨.fixed 16 true 7, 15360⟩) (.delay 1 true (.input 0)) 0 = some ⟨.fixed 16 true 7,0⟩ ∧
    evalFloatSourceTree (fun t => decide (t = 0 ∨ t = 2)) (fun _ _ => some ⟨.fixed 16 true 7, 15360⟩) (.delay (-1) true (.input 0)) 0 = none ∧
    evalFloatSourceTree (fun t => decide (t = 0 ∨ t = 2)) (fun _ _ => some ⟨.fixed 16 true 7, 15360⟩) (.unsignedCast (.input 0)) 1 = some ⟨.fixed 16 false 0,15360⟩ := by decide +kernel

example :
    (evalFloatSyncForConfig { floatingPoint := true, floatType := 2, nInputs := 3, expWidth := 5, fracWidth := 11 , dvalidEn := true } (fun t => decide (t = 0 ∨ t = 2)) (fun t => some ⟨.fixed 4 false 0,t+1⟩) 3).map WireVal.bits = some 1 ∧
    (evalFloatSyncForConfig { floatingPoint := true, floatType := 2, nInputs := 3, expWidth := 5, fracWidth := 11 } (fun t => decide (t = 0 ∨ t = 2)) (fun t => some ⟨.fixed 4 false 0,t+1⟩) 3).map WireVal.bits = some 2 ∧
    (evalFloatSyncForConfig { nInputs := 1, dvalidEn := true } (fun t => decide (t = 0 ∨ t = 2)) (fun t => some ⟨.fixed 4 false 0,t+1⟩) 3).map WireVal.bits = some 4 ∧
    evalFloatSyncForConfig { latency := -1 } (fun t => decide (t = 0 ∨ t = 2)) (fun t => some ⟨.fixed 4 false 0,t+1⟩) 3 = none := by decide +kernel

example :
    emptyCheck true false true false none = none ∧
    emptyCheck true true false false none = none := by decide +kernel

example :
    updateMask (fun _ => "8") [("k","1"),("t","old")] [("q",.text "x"),("k",.number "double" 8)] = ([("k","8"),("t","old")],["q"]) := by decide +kernel

example :
    backPopulate [] "defaults" = some (.inl directDefaults) := by decide +kernel

example :
    (initializeTree "adder_tree" [] (fun _ => 8) (some ⟨2,some 8,stateArgs []⟩) [] false none (some .child)).cache = some ⟨2,none,stateArgs []⟩ ∧
    (initializeTree "adder_tree" [] (fun _ => 8) none [] false none none).cache = some ⟨3,some 8,stateArgs []⟩ ∧
    (initializeTree "adder_tree" [("n_inputs",.logical false)] (fun _ => 8) none [] false (some .empty) none).error = some .count := by decide +kernel

example :
    (initializeTree "adder_tree" [] (fun _ => 8) none [] false none none).trace = [.munge none,.invalidate,.deleteLines,.prune [],.draw (generatedNodes fallbackDefaults) (generatedWires fallbackDefaults),.clean,.annotate "latency 2",.persist (stateArgs [])] := by decide +kernel

example :
    enablePin { floatingPoint := true, floatType := 2, nInputs := 3, expWidth := 5, fracWidth := 11 , dvalidEn := true } = ["dv_in"] ∧
    enablePin { nInputs := 1, dvalidEn := true } = ["dv_in"] ∧
    enablePin maskDefaults = [] := by decide +kernel

example :
    enHw "Behavioral" = "Fabric" ∧
    enHw "DSP48" = "DSP48" := by decide +kernel

example :
    enFirst false "on" = true ∧
    enFirst false "Behavioral" = false := by decide +kernel

example :
    enBeh "Behavioral" = true ∧
    enBeh "Fabric" = false := by decide +kernel

example :
    (List.range 11).map (enId 3) = [.dvIn,.sync,.syncDelay,.syncOut,.din 1,.din 2,.din 3,.addr 1,.dly 2,.addr 3,.dout] := by decide +kernel

example :
    enSize 3 = 11 := by decide +kernel

example :
    enName (.dly 2) = "dly2" ∧
    enName .syncDelay = "sync_delay" := by decide +kernel

example :
    (enWires 3 9).map (fun w => (w.src,w.sp,w.dst,w.dp)) = [(.addr 1,1,.addr 3,1),(.dly 2,1,.addr 3,2),(.dvIn,1,.addr 3,3)] := by decide +kernel

example :
    (enPrim 3 1 true "DSP48" 2).params = [("latency","2"),("reg_retiming","on"),("en","on")] ∧
    (enPrim 3 1 true "DSP48" 7).arity = 3 ∧
    (enPrim 3 1 true "DSP48" 8).arity = 2 ∧
    (enPrim 3 1 true "DSP48" 10).params = [("Port","2")] := by decide +kernel

example :
    (delayPrimitive 3).params = [("latency","3"),("reg_retiming","on"),("en","on")] ∧
    (delayPrimitive 3).arity = 2 ∧
    (delayPrimitive 3).kind = "xbsIndex_r4/Delay" := by decide +kernel

example :
    (adderTreeEnabledNetlist 3 1 true "Fabric").blocks.length = 11 ∧
    (adderTreeEnabledNetlist 3 1 true "Fabric").wires.length = 12 := by decide +kernel

example :
    evalFloatSourceTree (fun t => decide (t = 0 ∨ t = 2)) (fun _ _ => some ⟨.fixed 16 true 7, 15360⟩) (.add ⟨-1,true,true,"Fabric"⟩ (.floatCast 11 none (.input 0)) (.floatCast 11 none (.input 1))) 0 = none ∧
    evalFloatSourceTree (fun t => decide (t = 0 ∨ t = 2)) (fun _ _ => some ⟨.fixed 16 true 7, 15360⟩) (.add ⟨1,true,true,"Fabric"⟩ (.floatCast 11 none (.input 0)) (.floatCast 11 none (.input 1))) 0 = some ⟨.float ⟨5,11⟩,0⟩ ∧
    evalFloatSourceTree (fun t => decide (t = 0 ∨ t = 2)) (fun _ _ => some ⟨.fixed 16 true 7, 15360⟩) (.add ⟨0,false,true,"Fabric"⟩ (.floatCast 11 none (.input 0)) (.floatCast 11 none (.input 1))) 1 = some ⟨.float ⟨5,11⟩,16384⟩ := by decide +kernel

example :
    stalledHalf 6 4 = (some 17920,some 1) ∧
    stalledHalf 10 5 = (some 18688,some 1) := by decide +kernel

end Casper.Blocks.AdderTreeFamily.Client
