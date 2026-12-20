import CasperLean.Candidates

namespace Casper.Dsp48eBramVacc.Client

#check Casper.Dsp48eBramVacc.validation_coverage
#check Casper.Dsp48eBramVacc.validation_result_sound
#check Casper.Dsp48eBramVacc.configuration_family_complete
#check Casper.Dsp48eBramVacc.configuration_witness
#check Casper.Dsp48eBramVacc.one_bit_signed_unsigned_witness
#check Casper.Dsp48eBramVacc.thirty_two_bit_signed_unsigned_witness
#check Casper.Dsp48eBramVacc.negative_ingress_witness
#check Casper.Dsp48eBramVacc.Ring.view_step
#check Casper.Dsp48eBramVacc.dsp_arithmetic
#check Casper.Dsp48eBramVacc.bram_narrowing
#check Casper.Dsp48eBramVacc.pulseRun_valid
#check Casper.Dsp48eBramVacc.pulse_window
#check Casper.Dsp48eBramVacc.pulse_reset_priority
#check Casper.Dsp48eBramVacc.delayed_pulse_witness
#check Casper.Dsp48eBramVacc.source_interface
#check Casper.Dsp48eBramVacc.source_resolved_schedule
#check Casper.Dsp48eBramVacc.family_contract
#check Casper.Dsp48eBramVacc.output_signed_sum_contract
#check Casper.Dsp48eBramVacc.state_invariants
#check Casper.Dsp48eBramVacc.counter_width_adequacy
#check Casper.Dsp48eBramVacc.ram_depth_adequacy
#check Casper.Dsp48eBramVacc.valid_frame_progress
#check Casper.Dsp48eBramVacc.useful_operation
#check Casper.Dsp48eBramVacc.pulse_alignment_counterexample
#check Casper.Dsp48eBramVacc.wide_storage_narrow_feedback_witness
#check Casper.Dsp48eBramVacc.instrumented_run_projection
#check Casper.Dsp48eBramVacc.physical_event_identity
#check Casper.Dsp48eBramVacc.physical_no_duplication
#check Casper.Dsp48eBramVacc.physical_delivery

#check Casper.Dsp48eBramVacc.embedded_windows
#check Casper.Dsp48eBramVacc.restart_window
#check Casper.Dsp48eBramVacc.held_level_window
#check Casper.Dsp48eBramVacc.active_restart
#check Casper.Dsp48eBramVacc.extender_in_circuit
#check Casper.Dsp48eBramVacc.extender_rst_example
#check Casper.Dsp48eBramVacc.physical_clock
#check Casper.Dsp48eBramVacc.public_decode
#check Casper.Dsp48eBramVacc.resolved_topology_exact
#check Casper.Dsp48eBramVacc.sourceTop_netlist
#check Casper.Dsp48eBramVacc.sourceDelayBram_netlist
#check Casper.Dsp48eBramVacc.sourcePulseExt_netlist
#check Casper.Dsp48eBramVacc.sourcePosedge_netlist
#check Casper.Dsp48eBramVacc.window_feedback
#check Casper.Dsp48eBramVacc.callback_exact
#check Casper.Dsp48eBramVacc.first_matching_key
#check Casper.Dsp48eBramVacc.fallback_exact
#check Casper.Dsp48eBramVacc.resolve_callback
#check Casper.Dsp48eBramVacc.cache_hit_iff
#check Casper.Dsp48eBramVacc.collision_misses
#check Casper.Dsp48eBramVacc.saved_parameters
#check Casper.Dsp48eBramVacc.save_reuse
#check Casper.Dsp48eBramVacc.empty_check_exact
#check Casper.Dsp48eBramVacc.preflight_failure
#check Casper.Dsp48eBramVacc.munge_exact
#check Casper.Dsp48eBramVacc.finish_exact
#check Casper.Dsp48eBramVacc.callback_trace
#check Casper.Dsp48eBramVacc.empty_first
#check Casper.Dsp48eBramVacc.raw_trace
#check Casper.Dsp48eBramVacc.typed_redraw
#check Casper.Dsp48eBramVacc.duplicate_resolution
#check Casper.Dsp48eBramVacc.child_guard

#check Casper.Dsp48eBramVacc.overlap_delivery
#check Casper.Dsp48eBramVacc.exact_geometry
#check Casper.Dsp48eBramVacc.primitive_controls
#check Casper.Dsp48eBramVacc.embedded_settings
#check Casper.Dsp48eBramVacc.runPrefix_length
#check Casper.Dsp48eBramVacc.runPrefix_get
#check Casper.Dsp48eBramVacc.resolve_typed_numeric
#check Casper.Dsp48eBramVacc.resolve_typed_length
#check Casper.Dsp48eBramVacc.feedback_slice_exact
#check Casper.Dsp48eBramVacc.slice_parameters_exact
#check Casper.Dsp48eBramVacc.reinterpret_parameters_exact
#check Casper.Dsp48eBramVacc.convert_parameters_exact
#check Casper.Dsp48eBramVacc.dsp_parameters_exact
#check Casper.Dsp48eBramVacc.opmode_parameters_exact
#check Casper.Dsp48eBramVacc.control_constants_exact
#check Casper.Dsp48eBramVacc.ram_parameters_exact
#check Casper.Dsp48eBramVacc.pulse_parameters_exact
#check Casper.Dsp48eBramVacc.gate_parameters_exact
#check Casper.Dsp48eBramVacc.edge_parameters_exact

-- The public adapter preserves negative cases and the initializer's first error.
example : validate ⟨-1, .signed, -1, -1⟩ = some .vectorTooShort := by decide
example : validate ⟨6, .unsigned, 0, 33⟩ = some .widthExceeds32 := by decide

-- An arbitrary successful integer configuration has a represented witness.
example (r : RawConfig) : validate r = none ↔ ∃ c : Config, c.raw = r :=
  configuration_family_complete r

-- A client can use the exact public event-window statement for every history.
example (c : Config) (ns : Nat → Bool) (t : Nat) :
    pulseValid c (pulseRun c ns t) = true ↔
      ∃ s, s < t ∧ rising ns s = true ∧ t ≤ s + c.length := by
  rw [pulseRun_valid]
  exact pulse_window c ns t

-- Feedback addition wraps to the selected width; the DSP input is signed48.
example (c : Config) (feedback : Nat) (x : Input) :
    trunc c.width (dspAlu (dspLoad c feedback false x)) =
      trunc c.width (ingress x.numerator + trunc c.width feedback) := by
  simpa using dsp_arithmetic c feedback false x

example (c : Config) : pulseValid c pulseInitial = false :=
  pulse_initial_quiet c

example (c : Config) (xs : Nat → Input) (t : Nat)
    (quiet : ∀ s < t, (xs s).newAcc = false) :
    (observe c (run c xs t)).valid = false :=
  cold_start_quiet c xs t quiet

-- The client receives the complete runner-to-independent-specification result.
example (c : Config) (xs : Nat → Input) (t : Nat) :
    observe c (run c xs t) = specObserve c xs t :=
  family_contract c xs t

-- Signed inputs are summed mathematically at the exact named clock identities.
example (c : Config) (xs : Nat → Input) (t : Nat) :
    outputBits c (run c xs t) =
      (signedEventSum xs (histories c (fun s => (xs s).newAcc) t 0) %
        (2 : Int) ^ c.width).toNat :=
  output_signed_sum_contract c xs t

-- Public event identity is not inferred from distinct numerical payloads.
example (c : Config) (ns : Nat → Bool) (t : Nat) :
    (histories c ns t 0).Nodup := history_nodup c ns t 0

example (c : Config) (ns : Nat → Bool) (t : Nat) :
    t ∈ histories c ns (t + c.length) 0 := event_delivery c ns t

-- The source-width counter cannot wrap on any legal input history.
example (c : Config) (ns : Nat → Bool) (t : Nat) :
    (pulseRun c ns t).count < 2 ^ pulseBits c :=
  reachable_counter_fits c ns t

-- Consume the fixed control contract without assuming anything about outputs.
example (c : Config) (xs : Nat → Input) (s j : Nat)
    (prior : s = 0 ∨ (xs (s - 1)).newAcc = false)
    (high : ∀ u, s ≤ u → u ≤ s + j → (xs u).newAcc = true) :
    outputValid c (run c xs (s + j + 1)) = true ↔ j < c.length :=
  (held_level_window c xs s j prior high).2

example (c : Config) (xs : Nat → Input) (a b : Nat) (ha : requestAt xs a)
    (hb : requestAt xs b) (hab : a < b) (overlap : b ≤ a + c.length) :
    outputValid c (run c xs (b + c.length)) = true :=
  (active_restart c xs a b ha hb hab overlap).2.2.1 _ (by omega) (by omega)

example (c : Config) (xs : Nat → Input) (s t : Nat)
    (edge : requestAt xs s) (hst : s < t)
    (last : ∀ u, s < u → u < t → ¬ requestAt xs u) :
    (run c xs t).pulse.count = min c.length (t - (s + 1)) :=
  (restart_window c xs s t edge hst last).1

example (c : Config) (xs : Nat → Input) (t : Nat) :
    (run c xs (t+1)).dsp.op = 12 ↔
      ∃ s, s < t ∧ (xs s).newAcc = true ∧
        (s = 0 ∨ (xs (s-1)).newAcc = false) ∧ t ≤ s + c.length :=
  (embedded_windows c xs t).2.1

example (c : Config) (xs : Nat → Input) (t : Nat) (h : t < c.length) :
    outputBits c (run c xs (t + c.length)) = ingress (xs t).numerator % 2 ^ c.width :=
  by
    rw [output_recurrence, output_startup c xs t h]
    cases outputValid c (run c xs t) <;> simp [combine, trunc]

example (c : Config) (xs : Nat → Input) (t : Nat)
    (h : ¬ (∃ s, s < t ∧ requestAt xs s ∧ t ≤ s + c.length)) :
    outputBits c (run c xs (t + c.length)) =
      (ingress (xs t).numerator + outputBits c (run c xs t)) % 2 ^ c.width :=
  (window_feedback c xs t).2 h

example : (List.range 10).map (fun t => extenderValid 4 (extenderCount 4 (fun _ => true) t)) =
    [false, true, true, true, true, false, false, false, false, false] :=
  extender_rst_example

example (c : Config) (xs : Nat → Input) (t : Nat) :
    (run c xs t).pulse = extenderCount c.length (fun i => (xs i).newAcc) t :=
  extender_in_circuit c xs t

-- Even a wrong mask or invalid numeric configuration is skipped on an exact hit.
example (env : Editor) (r : RawConfig)
    (hit : env.old = some (savedCache env.hash false (drawingKey (callbackArgs r)))) :
    initializeMask env (callbackArgs r) = [.probe (drawingKey (callbackArgs r))] := by
  rw [callback_trace]
  simp [hit, savedCache]

example (r : RawConfig) (env : Editor) (e : InitError)
    (why : InitResultSpec r (some e)) :
    finish env (drawingKey (callbackArgs r)) r = [.dialog e] :=
  finish_exact env _ r _ why

example (env : Editor) (r : RawConfig) (ok : InitResultSpec r none)
    (setter : env.setterOK = false) :
    finish env (drawingKey (callbackArgs r)) r =
      [.setParam "Reinterpret" "arith_type"
        (if r.arithmetic = .signed then "Signed  (2's comp)" else "Unsigned"), .fail .setter] := by
  rw [finish_exact env _ _ _ ok]
  simp [setter]

example (env : Editor) (r : RawConfig) (ok : InitResultSpec r none)
    (setter : env.setterOK = true) :
    let k := drawingKey (callbackArgs r)
    finish env k r = [.setParam "Reinterpret" "arith_type"
        (if r.arithmetic = .signed then "Signed  (2's comp)" else "Unsigned"),
      .userData (savedCache env.hash env.library k) (parameterAt k), .persistentOn] := by
  intro k
  rw [finish_exact env _ _ _ ok]
  simp [setter, savedCache]

example (hash : DrawingKey → Nat) (k : DrawingKey) :
    cacheHit hash (some (savedCache hash true k)) k = false ∧
    cacheHit hash (some (savedCache hash false k)) k = true :=
  ⟨(save_reuse hash k).2.1, (save_reuse hash k).2.2.2⟩

example (c : Config) (s : Nat) (hs : c.length ≤ s) :
    outputValid c (run c (pairedRequests s) (s + 2 + c.length + 1)) = false :=
  (overlap_delivery c s hs).2.2.2

example (c : Config) (xs : Nat → Input) (horizon : Nat) :
    (runPrefix c xs horizon).length = horizon :=
  runPrefix_length c xs horizon

example (c : Config) (xs : Nat → Input) :
    (runPrefix c xs 1)[0]? = some (observe c initial) :=
  runPrefix_get c xs 1 0 (by decide)

example : resolveArgs [("vec_len", .number "uint8" 8)] = some ⟨8, .unsigned, 0, 32⟩ :=
  resolve_typed_length "uint8" 8

example : resolveArgs [("vec_len", .number "single" 8),
    ("arith_type", .text "Signed  (2's comp)"), ("bin_pt_in", .number "logical" 0),
    ("n_bits_out", .number "int32" 32)] = some ⟨8, .signed, 0, 32⟩ :=
  resolve_typed_numeric ⟨8, .signed, 0, 32⟩ "single" "logical" "int32"

example : sourceParam sourceTop "Slice" "bit0" = some "0" :=
  feedback_slice_exact.2.1

example : sourceParam sourceTop "Slice_p" "bit0" = some "0" ∧
    sourceParam sourceTop "Slice_B" "bit0" = some "0" ∧
    sourceParam sourceTop "Slice_A" "mode" = some "Upper Bit Location + Width" ∧
    sourceParam sourceTop "Reinterpret" "force_bin_pt" = some "on" := by
  unfold sourceParam
  rw [slice_parameters_exact.2.2.2, slice_parameters_exact.2.2.1,
      slice_parameters_exact.2.1, reinterpret_parameters_exact.1]
  exact ⟨rfl, rfl, rfl, rfl⟩

example : sourceParam sourceTop "Convert_AB" "quantization" = some "Truncate" ∧
    sourceParam sourceTop "DSP48E" "use_a" = some "Direct from A Port" ∧
    sourceParam sourceTop "Concat" "num_inputs" = some "3" ∧
    sourceParam sourceTop "opmode_Z" "const" = some "3" := by
  unfold sourceParam
  rw [convert_parameters_exact.1, dsp_parameters_exact,
      opmode_parameters_exact.1, control_constants_exact.2.2.2]
  exact ⟨rfl, rfl, rfl, rfl⟩

example : sourceParam sourceDelayBram "Single Port RAM" "write_mode" = some "Read Before Write" ∧
    sourceParam sourcePulseExt "Counter3" "rst" = some "on" ∧
    sourceParam sourcePosedge "Delay" "latency" = some "1" := by
  unfold sourceParam
  rw [ram_parameters_exact.2.2, pulse_parameters_exact.2.1, edge_parameters_exact.1]
  exact ⟨rfl, rfl, rfl⟩

end Casper.Dsp48eBramVacc.Client
