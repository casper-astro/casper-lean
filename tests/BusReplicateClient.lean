import CasperLean.Candidates

open Casper.HW Casper.Blocks.BusReplicateResolved

-- Elaboration of the complete public contract needs no implementation imports.
#check fun (c : Config) (fuel T : ℕ) (ins : Array (Array (Option TV))) =>
  initialize_complete c fuel T ins
#check active_run_spec
#check active_numeric_delivery
#check active_misc_delivery
#check active_event_identity
#check active_misc_event_identity
#check active_productive_witness
#check active_fixed_type
#check active_prefix_consistency
#check packedWord_lane_bit
#check sourceEvent_unique
#check fun (R L event : ℕ) (positive : 0 < R) (misc behavioral : Bool) =>
  active_productive_witness (witnessConfig R L misc behavioral)
    ⟨R,L,misc,behavioral,1,1⟩ (witnessConfig_active R L positive misc behavioral)
    event (event+L) (Nat.le_refl _)
#check initialize_complete libraryDefaults 0 0 #[]
#check initialize_complete ⟨some 1,-1,"on","behavioral",0,0⟩ 0 0 #[]
#check initialize_complete ⟨some 3,2,"off","core",1,2⟩ 0 4 #[]
#check initialize_complete ⟨some 1,1,"on","core",0,0⟩ 0 2 #[]
#check initialize_complete ⟨none,-17,"on","core",0,0⟩ 0 0 #[]
#check initialize_complete ⟨some (-1),0,"on","core",0,0⟩ 0 0 #[]

#guard (match classify libraryDefaults with | .empty => true | _ => false)
#guard (match classify ⟨some 1,-1,"on","behavioral",0,0⟩ with | .active _ => true | _ => false)
#guard (match classify ⟨some 1,1,"on","core",0,0⟩ with | .active _ => true | _ => false)
#guard (match classify ⟨some 3,3,"off","core",1,0⟩ with | .rejected .missingSourceParent => true | _ => false)

open Casper.Blocks.BusReplicateResolved.Mask

#check negative_before_cache
#check validation_first
#check empty_cleanup
#check positive_redraw
#check every_redraw
#check graph_inventory
#check child_inventory
#check child_callback
#check child_template_miss
#check lookup_first
#check lookup_defaults
#check same_state_iff
#check no_collision_reuse
#check empty_failure_first
#check direct_child
#check equality_examples

example (e : Context) (s : State) (roots : Roots) (t : e.maskType = "bus_replicate") :
    runMask e s (callback (dbl (-1)) (dbl 0) "core" "on") roots = .stopped .validationError :=
  negative_before_cache e s roots .double (-1) _ _ _ t (by decide)

example (e : Context) (s : State) (roots : Roots) (t : e.maskType = "bus_replicate")
    (h : sameState e s (parentKey (callback (logical false) (dbl 0) "core" "on")) = .ok false) :
    runMask e s (callback (logical false) (dbl 0) "core" "on") roots =
      .built ⟨invalidate s,none,none,.ok emptyDrawing,
        save e (parentKey (callback (logical false) (dbl 0) "core" "on"))⟩ :=
  empty_cleanup e s roots _ _ _ _ t (.inr (logical_validation false).2.1) h

-- Public applications of the shape, encoding and precedence contracts.
#check shape_column 7
#check shape_higher 2 3 [1,0,4] 2 (by decide)
#check utf16_exact "a𝄞A"
#check text_snapshot (String.singleton (Char.ofNat 2)) true
#check strict_character_class "a" .uint16 [1,1] [integer 97]
#check control_and_case
#check char_array_name "a" [1,1] [integer 97]
#check char_array_lookup "a" (dbl 42) [chars "a",dbl 0]
#check findKey_all_pairs "k" [("k",dbl 1),("k",dbl 2)]
#check lookup_unbounded "k" (dbl 1) (values (List.replicate 5 ("k",dbl 2)))
#check fun (e : Context) => parameter_last e [("k",dbl 1),("k",dbl 2)] "k" (dbl 2)
#check repeated_writes

example : shape [2,3,1,0,4,1,1] = [2,3,1,0,4] :=
  shape_higher 2 3 [1,0,4] 2 (by decide)

example : getVar "a" [.array .char [1,1] [integer 97], dbl 42, chars "a", dbl 0] = dbl 42 :=
  char_array_lookup "a" (dbl 42) [chars "a",dbl 0]

example (e : Context) :
    parameter (save e [("replication",dbl 1),("replication",dbl 2)]) "replication" = some (dbl 2) :=
  (repeated_writes e).1
