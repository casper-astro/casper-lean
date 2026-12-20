import CasperLean.Candidates

/- Downstream client of the pending xeng_descramble API. These commands use
   the public import and introduce no extra proof declarations. The checks
   cover exact resolved defaults, raw boundary classification, all demux
   modes, read timing, memory-event identity and physical packed-word lanes. -/
open CasperLean.Blocks.XengDescramble

#check default_inventory
#check (configurations_exhaustive ⟨8, 4, 128, 8⟩)
#check (configurations_exhaustive ⟨-1, 4, 128, 8⟩)
#check all_demux_modes_resolved
#check full_contract
#check (full_contract defaultConfig (by decide)
  (fun _ => ⟨(fun _ => 0), false, false, false⟩))
#check public_event_delivery
#check WriteBounds.requested_write_covers_all_chunks
#check resolved_continuous_start
#check odd_execution_overwrite
#check Circuit.Witness.sync_without_valid_all_modes
#check Circuit.Witness.written_delivery_all_modes
#check output_space_error_witness
#check negative_delay_rejected
#check output_space_service_witness
#check Parent.output_space_boundary
#check Circuit.pre_sync_invalid
#check Circuit.Witness.startup_image_all_modes
#check Parent.preflight_iff
#check Parent.admission_iff
#check Parent.all_read_beats_live
#check Parent.callback_rejects
#check Parent.child_error_short_circuits
#check Mask.equality_examples
#check Mask.reuse_preserves_omitted
#check Mask.reuse_examples
#check Graph.hierarchy_exact
#check Graph.inventory_exact
#check Graph.general_exact
#check Graph.general_reuse_preserves_omitted
#check parent_admitted_general_contract
#check odd_triangle_obstruction
#check (Data.output_identity_complete .one)
#check (Data.output_identity_complete .two)
#check (Data.output_identity_complete .four)
#check (Data.output_identity_complete .eight)
#check (Data.physicalChunk_component 16 .eight true
  (fun _ => (0 : BitVec 16)) ⟨0, by decide⟩ ⟨0, by decide⟩)
#check (Data.negate_minimum 16)
#check (write_execution_contract defaultConfig (0 : Nat)
  (fun _ => ⟨0, false, false, false⟩) 20)
#check (Read.arbitrary_history_contract ⟨2, 288, 9, 2⟩ (fun _ => false))
#check (Read.service_delivery ⟨2, 288, 9, 2⟩ 288
  (by constructor <;> decide) 200 (by decide))
#check (Circuit.memory_history defaultConfig
  (fun _ => ⟨(fun _ => 0), false, false, false⟩) 3 2)
#check (Circuit.output_contract defaultConfig
  (fun _ => ⟨(fun _ => 0), false, false, false⟩) 3)

-- A zero delay is legal only when the signed mask delay is nonnegative.
#guard elaborate ⟨4, 1, 1, 8⟩ = .outputSpaceError
#guard elaborate ⟨4, 1, 24, 8⟩ = .resolved ⟨4, 1, 24, 8⟩
#guard inputWidth ⟨6, 4, 9, 1⟩ = 13
#guard insufficientSpace ⟨4, 1, 1, 8⟩ = true
#guard elaborate ⟨8, 4, 128, 3⟩ = .unassignedOffsets

-- Dense terminal delivery latches completion before a power-of-two wrap.
#guard ((List.range 6).map fun t =>
  Read.observe ⟨0, 3, 2, 1⟩ (Read.run ⟨0, 3, 2, 1⟩ (fun _ => false) t)) =
  [(0, true), (1, true), (2, true), (3, true), (0, false), (0, false)]

-- A gap of two gives exact delivery at ticks 2, 5, 8, 11, then completion.
#guard ((List.range 14).filterMap fun t =>
  let o := Read.observe ⟨2, 4, 3, 2⟩ (Read.run ⟨2, 4, 3, 2⟩ (fun _ => false) t)
  if o.2 then some (t, o.1) else none) = [(2, 0), (5, 1), (8, 2), (11, 3)]

-- The conjugated third complex pair comes from pair four: imaginary 7
-- becomes -7 in four bits and sign-extends to the eight-bit word 249.
#guard (Data.physicalChunk 8 .eight true
  (fun i => BitVec.ofNat 4 i.val) ⟨5, by decide⟩).toNat = 249
#guard -(BitVec.intMin 4) = BitVec.intMin 4

