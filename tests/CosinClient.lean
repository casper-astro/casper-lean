import CasperLean.Candidates

namespace Casper.Blocks.CosinFamily.Client

#check Casper.Blocks.CosinFamily.derive_storage_matches_source_stages
#check Casper.Blocks.CosinFamily.normalized_partition
#check Casper.Blocks.CosinFamily.floating_latency

example (r : RawConfig) (coefficients : Coefficients) (ins : Inputs α)
    (initial : α) (T : Nat) :
    runResolved r coefficients ins initial T = resolvedSpec r coefficients ins initial T :=
  resolved_run_contract r coefficients ins initial T

example (r : RawConfig) (coefficients : Coefficients) (ins : Inputs α)
    (initial : α) (T : Nat) :
    runResolved r coefficients ins initial T = .empty ↔ r.tableBits = 0 :=
  runResolved_empty_iff r coefficients ins initial T

example (c : Config) (images : Images c) (ins : Inputs α) (initial : α) (T : Nat) :
    run (generate c images) ins initial T = specRun c images ins initial T :=
  run_eq_specRun c images ins initial T

example (c : Config) (coefficients : Coefficients) (ins : Inputs α)
    (lane : Bool) (t : Nat) (ht : c.tableBits ≠ 0) :
    dataOutput (generate c (constructedImages c coefficients)) ins lane (t + totalLatency c) =
      eventSpec c (constructedImages c coefficients) ins lane t :=
  constructed_delivery c coefficients ins lane t ht

example (c : Config) (images : Images c) (ins : Inputs α) (lane : Bool) (t : Nat)
    (ht : c.tableBits ≠ 0) (lo : tailLatency c ≤ t) (hi : t < totalLatency c) :
    dataOutput (generate c images) ins lane t =
      some (makeOutput c lane (convertValue c (tableZero c images lane)) none none) :=
  dataOutput_startup_tableZero c images ins lane t ht lo hi

#check productive_stream_exists
#check run_prefix
#check packed_independent_theta_witness
#check floating_alignment_witness
#check resolved_productive_stream_exists
#check resolved_word_contract
#check addressChild_eq_generated_addressStage
#check inverterChild_eq_dataOutput
#check singleCoefficient_negative_zero



#check initializeMask
#check cache_miss_redraw
#check snapshot_required
#check parameters_required
#check custom_ram_type
#check packed_float_native
#check generated_topology
#check display_matches_plan
#check small_table_subsystems
#check endpoint_selected
#check packed_rom_exact

example (c : Config) (h : c.indepTheta = true) : (sourcePlan c).dataLane1 = true :=
  (independentTheta_routes c h).2.1

example (c : Config) (ht : c.tableBits ≠ 0) (ho : c.hasSecond = false) :
    outputPorts c = (if c.misc then [1,2] else [1]) := (none_ports c ht ho).1


/- Executable public API checks in addition to the kernel theorems above. -/
private def testContext : Context := {hashcell := fun _ => 7}

#guard decodeArgs [] == some {}
#guard (initializeMask testContext (maskCallback maskDefaults)).outcome == .cleared
#guard (initializeMask testContext []).outcome == .drawn { initializerDefaults with packed := true }
#guard (initializeMask {testContext with saved := (initializeMask testContext []).saved} []).outcome == .hit
#guard (initializeMask {testContext with saved := (initializeMask testContext []).saved, display := previousTokens} []).outcome == .drawn { initializerDefaults with packed := true }
#guard (initializeMask {testContext with saved := (initializeMask testContext []).saved}
    [("phase",.numbers .double [1,2] [{real := .finite 1},{real := .finite 2}])]).outcome == .badArgument
#guard (initializeMask testContext [("table_bits",digit (-1))]).outcome == .invalid .negativeTableBits
#guard (initializeMask {testContext with emptyErrors := ["x"]}
    [("x",.numbers .logical [3,0,2] [])]).outcome == .badEmpty
#guard (initializeMask {testContext with existing := [⟨[],"theta",9⟩,⟨[],"theta",7⟩]} []).outcome == .duplicate
#guard (initializeMask {testContext with existing := [⟨[],"theta",9⟩,⟨[],"theta",9⟩]} []).outcome ==
  .drawn { initializerDefaults with packed := true }
#guard (integerValue (getVar "x" (serialize [("defaults",serialize [("defaults",serialize
    [("x",digit 8),("x",digit 1)])])])) == some 8)
#guard (decodeArgs [("output1",.chars [1,4] [110,111,110,101]),("indep_theta",.chars [1,2] [111,110])]) ==
    some {output1 := none, indepTheta := true}
#guard ([NumberClass.double,.single,.logical,.int8,.uint8,.int16,.uint16,.int32,.uint32,.int64,.uint64]).all
  (fun k => let v := Value.numbers k [1,1] [{real := .finite 1,imag := .finite 0}]
            wellFormed v && isequal v (digit 1) && (sameValues v (digit 1) == (k == .double)))
#guard [[0,0],[0,2],[2,0],[3,0,2]].all (fun ds =>
  let v := Value.numbers .single ds []
  wellFormed v && shape v == ds && (integerValue v).isNone)
#guard (isequaln (.numbers .double [1,1] [{real := .finite 0,imag := .nan}])
                 (.numbers .double [1,1] [{real := .finite 1,imag := .nan}])) == false

private def nodeName : Node → String
  | .block n _ _ _ _ => n

private def connected (nodes : List Node) (edges : List Wire) : Bool :=
  let names := nodes.map nodeName
  let ends := edges.flatMap (fun (a,b) => [a,b])
  let referenced := ends.map (fun s => (s.splitOn "/").headD "")
  let sinks := edges.map Prod.snd
  names.eraseDups.length == names.length && sinks.eraseDups.length == sinks.length &&
    referenced.all (fun n => names.contains n) && names.all (fun n => referenced.contains n)

private def graphCheck (c : Config) : Bool :=
  let g := sourceGraph c
  !g.nodes.isEmpty && connected g.nodes g.wires && g.nodes.all (fun
    | .block _ _ _ ns es => connected ns es)

#guard ([Format.fixed,.single,.custom]).all (fun fmt =>
  [1,18,27,32,33,53,54,64].all (fun w =>
    [0,1,2].all (fun storage =>
      [false,true].all (fun pack =>
        [false,true].all (fun second =>
          [false,true].all (fun independent =>
            [false,true].all (fun misc =>
              [Memory.block,.distributed].all (fun memory =>
                graphCheck {format := fmt, width := w, fraction := 0, store := storage, packed := pack, hasSecond := second, indepTheta := independent, misc := misc, memory := memory}))))))))

end Casper.Blocks.CosinFamily.Client
