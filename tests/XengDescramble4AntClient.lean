import CasperLean.Candidates

/- Public pending-certificate client. The only import is the public Candidates
surface. Applied theorem terms exercise the all-history contract and useful
payload delivery without introducing unaudited client theorem declarations. -/
open Casper.Blocks.XengDescramble4Ant

#check (resolved_integer_partition ⟨-1, 8, 1⟩)
#check (shipping_configuration_partition defaultConfig)
#check (shipping_delay_zero_iff defaultConfig)
#check (standalone_overrun_iff defaultConfig)
#check standalone_overrun_resolves
#check (standalone_overrun_implies_capacity_dialog defaultConfig)
#check standalone_dialog_fits_witness
#check generated_layout
#check public_interface
#check source_settings_contract
#check source_subsystem_topology_contract
#check provenance_boundary
#check mask_defaults
#check one_accumulation_is_resolved
#check negative_input_width_is_not_silently_discarded
#check (nonpositive_accumulation_unresolved ⟨8, 0, 1⟩ (by decide))
#check (unsupported_demux_unresolved ⟨8, 256, 3⟩ (by decide))
#check (readGroup_numeric_contract defaultConfig true (fun _ => BitVec.ofInt 25 (-3))
  0 ⟨0, by decide⟩)
#check (group_source_coverage defaultConfig ⟨7, by decide⟩)
#check (conjugation_minimum_wrap (q := 4))
#check (complete_output_contract defaultConfig (sourceInitialMemory defaultConfig)
  (burstInput defaultConfig (fun _ => zeroPayload 25)) 16)
-- The sync and read-schedule clauses are closed-form history statements.
#check ((complete_output_contract defaultConfig (sourceInitialMemory defaultConfig)
  (burstInput defaultConfig (fun _ => zeroPayload 25)) 16).2.2.2.1)
#check ((complete_output_contract defaultConfig (sourceInitialMemory defaultConfig)
  (burstInput defaultConfig (fun _ => zeroPayload 25)) 16).2.2.2.2)
#check (memory_history defaultConfig (sourceInitialMemory defaultConfig)
  (burstInput defaultConfig (fun _ => zeroPayload 25)) 16 0)
#check (read_history_schedule defaultConfig (fun t => decide (t % 7 = 0)) 100)
#check (read_history_event_identity defaultConfig (fun t => decide (t % 7 = 0)) 100 0)
#check (sync_latch_history defaultConfig (sourceInitialMemory defaultConfig)
  (burstInput defaultConfig (fun _ => zeroPayload 25)) 17)
#check (run_eq_executeWith defaultConfig (sourceInitialMemory defaultConfig)
  (burstInput defaultConfig (fun _ => zeroPayload 25)) 8)
#check (source_initial_group_lane defaultConfig 0 ⟨0, by decide⟩)
#check (extended_window_raw_contract defaultConfig
  (burstInput defaultConfig (fun _ => zeroPayload 25)) 17)
#check (valid_pipeline_raw defaultConfig
  (burstInput defaultConfig (fun _ => zeroPayload 25)) 8)
#check (write_reachable_bounds defaultConfig
  (stalledBurstInput defaultConfig (fun _ => zeroPayload 25)) 20)
#check (useful_burst_complete_delivery defaultConfig (sourceInitialMemory defaultConfig)
  (fun _ => zeroPayload 25) ⟨0, by decide⟩)
#check (useful_burst_produces_output (usefulConfig 0 1 (by decide) .eight)
  (sourceInitialMemory (usefulConfig 0 1 (by decide) .eight)) (fun _ => zeroPayload 3))
#check (forced_tap_wrap ⟨2, 4⟩)
#check pending_write_on_sync
#check (sync_priority true)
#check (stalled_burst_reachable_wrap (fun _ => zeroPayload 25))
#check (stalled_burst_loses_third_event (sourceInitialMemory defaultConfig)
  (fun _ => zeroPayload 25))
#check (stalled_burst_overwrites_conjugate (sourceInitialMemory defaultConfig)
  (fun _ => zeroPayload 25))

-- Distinguishing executable controls: startup is active, reset is synchronous,
-- and wrapping the signed minimum cannot be replaced by unbounded negation.
#guard sourceNodeCount = 281
#guard sourceWireCount = 303
#guard ((List.range 4).map fun t =>
  readEnable ⟨0, 2, 2, 4⟩ (fun _ => false) t) = [true, true, true, false]
#guard writeCommand (burstReference 4) = some (9, true)
#guard writeCommand (burstReference 5) = some (0, false)
#guard writeCommand (burstReference 6) = none
#guard (-BitVec.ofInt 4 (-8)).toInt = -8
#guard (List.ofFn (castOffset .four)) = [1, 0, 3, 2, 5, 4, 7, 6]
