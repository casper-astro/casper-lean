import CasperLean.Candidates

namespace Casper.Blocks.SincosFamily.Client

#check @checked_ready_characterization
#check @checked_rawOfConfig
#check @sourcePlan_generate_bridge
#check @run_eq_specRun
#check @outputAt_eq_publicSpec
#check @reference_output_formula
#check @data_delivery
#check @data_origin_clock
#check @no_event_duplication
#check @event_order
#check @data_sync_alignment
#check @sync_does_not_control_data
#check @productive_witness
#check @unbounded_progress
#check @cosine_asymmetric_wrap_witness
#check @cosine_asymmetric_saturate_witness
#check @source_width_one_symmetric_witness

private def demo : Config :=
  { mode := .both, handleSync := true, depthBits := 2, bitWidth := 3, latency := 2 }

private def images : Images demo := fun w a =>
  match w with
  | .sine => ⟨a.val % 8, Nat.mod_lt _ (by decide)⟩
  | .cosine => ⟨(7 - a.val) % 8, Nat.mod_lt _ (by decide)⟩

private def ins : Inputs Bool :=
  portInputs demo (fun t => if t < 4 then some t else none)
    (fun t => some (t % 2 == 0))

private def dataBits (v : Option (Token Bool)) : Option Nat := do
  let x ← v
  match x.payload with
  | .data d => some d.bits
  | .sync _ => none

private def syncBit (v : Option (Token Bool)) : Option Bool := do
  let x ← v
  match x.payload with
  | .sync b => some b
  | .data _ => none

-- Two startup zeros followed by all four distinct address events.
#guard ((List.range 6).map (fun t => dataBits (outputAt (generate demo images) ins false 2 t))) =
  [some 0, some 0, some 0, some 1, some 2, some 3]
#guard ((List.range 6).map (fun t => dataBits (outputAt (generate demo images) ins false 3 t))) =
  [some 0, some 0, some 7, some 6, some 5, some 4]
#guard ((List.range 6).map (fun t => syncBit (outputAt (generate demo images) ins false 1 t))) =
  [some false, some false, some true, some false, some true, some false]

-- At t=4 theta is absent, but source event 2 is still delivered; draining is
-- governed by prior events, not a current-input presence guard.
#guard originOf (outputAt (generate demo images) ins false 2 4) = some 2
#guard (outputAt (generate demo images) ins false 2 6).isNone
#guard (run (generate demo images) ins false 5).map Prod.fst = [1, 2, 3]
#guard (run (generate demo images) ins false 5).map (fun p => p.2.length) = [6, 6, 6]
#guard sourcePlan {func := "invalid", depthBits := 0, bitWidth := -1, latency := -1} = .empty
#guard checked {func := "cosine", depthBits := 1, bitWidth := 1, latency := 0} =
  .ready {mode := .cosine, depthBits := 1, bitWidth := 1, latency := 0}

#check @cosine_contiguous_without_sync
#check @cosine_contiguous_with_sync
#check @cosine_only_first_data
#check @generated_inventory
#check @redraw_contract
#check @version_three_hit
#check @recursive_defaults

private def onlyCos (sync : Bool) : Config := { demo with mode := .cosine, handleSync := sync }
#guard [false, true].all fun s =>
  let c := onlyCos s
  let d := generate c images
  let i := portInputs c (fun _ => some 0) (fun _ => some true)
  let p := if s then 2 else 1
  dataBits (outputAt d i false p 2) == some 7 && (outputAt d i false (p + 1) 2).isNone &&
    (generatedWires (drawingEdits (rawOfConfig c) d.request)).contains ("rom0/1", "cos/1")

#guard [MClass.logical, .int8, .uint8, .int16, .uint16, .int32, .uint32,
    .int64, .uint64, .single, .double].all fun cls =>
  isequal (number cls 1) (charUnits [1]) &&
    isequaln (number cls 1) (.array .double [1,1] [⟨.finite 1, .finite 0⟩]) &&
    !(sameValues (cellRow [number cls 1]) (cellRow [charUnits [1]]))
#guard !isequal (.array .double [2,0] []) (.array .double [0,2] [])
#guard !sameValues (.cell [0,0] []) (.cell [0,2] [])
#guard isequaln (chars "𝄞") (charUnits [55348,56606])

#check @duplicate_parameter_last_wins
#check @parameter_values_compared
#check @changed_parameter_requires_write
#check @empty_parameter_requires_validation
#check @opposite_infinities_distinct

#guard (match fieldsOf [chars "bit_width", number .double 10, chars "bit_width", number .uint8 11] with
  | [(key, value)] => sameValues key (chars "bit_width") && sameValues value (number .uint8 11)
  | _ => false)

private def saveWithKey (value : MValue) (width : Rat) (valid : Bool) : SaveResult :=
  let key := cellRow [chars "depth_bits", value]
  let old := savedData (fun _ => 7) false key [chars "bit_width", number .double 10]
  saveState (fun _ => 7) false true old (fun _ => valid) [key, chars "bit_width", number .double width]

#guard (saveWithKey (number .double 4) 10 true matches .skip)
#guard (match saveWithKey (number .double 4) 11 true with
  | .write { parameters := some [(_, value)], .. } true => sameValues value (number .double 11)
  | _ => false)
#guard (saveWithKey emptyArray 10 false matches .evaluationError)
#guard (saveWithKey emptyArray 10 true matches .skip)

#guard
  let neg := MValue.array .double [1,1] [⟨.negInf, .finite 0⟩]
  let pos := MValue.array .double [1,1] [⟨.posInf, .finite 0⟩]
  !isequal neg pos && !isequaln neg pos && !sameValues neg pos &&
    isequal neg neg && isequaln pos pos

end Casper.Blocks.SincosFamily.Client
