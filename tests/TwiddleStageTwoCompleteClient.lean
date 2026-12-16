import CasperLean.Candidates

/-! Public-client contract checks. This file deliberately uses the combined
candidate API. A focused author diagnostic may substitute the family imports
in an ignored copy; that is not a pass for this actual combined API. -/
namespace Casper.TwiddleStage2.Client

example (c : Config) (h : History c) (t : Nat) :
    execute c h t = publicSpecification c h t := complete_contract c h t

example (c : Config) (h : History c) (k : Nat) :
    execute c h (k + c.total) = deliveredCycle c h k := execute_delivery c h k

example (p : Raw) (hz : p.nInputs = 0) :
    resolve p = .cleared ∧ drawing p = ⟨[], []⟩ ∧ ports p = ([], []) :=
  empty_family_contract p hz

example (width : Nat) (sync enable : Nat → Bool) (t : Nat) :
    counter width sync enable t = counterSpec width (counterHistory sync enable t) :=
  counter_eq_spec width sync enable t

example (c : Config) (h : History c) (k : Nat) :
    ∃ b, (execute c h (k + c.total)).bwo = some b ∧ b.realEvent = k ∧ b.imagEvent = k :=
  delivery_identity c h k

example {w : Nat} (x : Word w) :
    signedValue (satNeg x) = saturatingNegation w (signedValue x) := satNeg_correct x

example {w : Nat} (x : Word w) (fractionBits : Nat) :
    decodeFloat fractionBits (floatNeg x) = (decodeFloat fractionBits x).negate :=
  floatNeg_decoded fractionBits x

example (lanesTail fftTail : Nat) (async : Bool) (h : lanesTail < 512) :
    FloatingLayout (singleWitness lanesTail fftTail async h) ∧
    (singleWitness lanesTail fftTail async h).widthTail = 31 ∧
    (singleWitness lanesTail fftTail async h).fractionBits = 23 :=
  singleWitness_layout lanesTail fftTail async h

#check fixed_output_contract
#check floating_output_contract
#check floating_packed_fields
#check conversion_clock_contract
#check conversion_increases_delivery
#check generatedNetwork_exact
#check validation_precedes_child_hit
#check recursive_defaults
#check cache_requires_snapshot
#check initializeCallback_exact
#check configuration_partition
#check negative_latency_parameter_supported
#check startup_boundary
#check unconditional_progress
#check no_loss_duplication_reordering
#check runPrefix_causality
#check source_sync_invalid
#check counter_at_first_input


/- Execute the complete callback and recursive drawing on a fresh instance.
The constant hash forces all distinctions to come from typed snapshots. -/
def fresh : Site :=
  { host := { hashcell := fun _ => 1 }, saved := {}, maskOK := true, found := [],
    force := false, previous := .scope ⟨[], []⟩ [] [] }

def built (args : Args) (width latency : Int) (async : Bool) : Bool :=
  match initializeDrawing (fun _ => fresh) "stage" args with
  | .finished p (.scope d _ cs) updates cache =>
    componentWidth p == width && totalRaw p == latency && p.async == async &&
    d.nodes.length == (if async then 27 else 23) && d.wires.length == (if async then 29 else 25) &&
    cs.length == 5 && updates.length == 11 && updates.all successful &&
    snapshotHit fresh.host cache (serialize (withDefaults parentDefaults args))
  | _ => false

#guard built [] 18 7 false
#guard built [("floating_point", number 1), ("async", chars "on")] 32 7 true
#guard built [("floating_point", chars "on"), ("float_type", chars "custom"),
              ("exp_width", number 5), ("frac_width", number 11), ("n_inputs", number 3),
              ("conv_latency", number 5), ("input_bit_width", missing)] 16 10 false
#guard built [("n_inputs", number 2), ("bin_pt_in", vector [17, 8])] 18 7 false

def badCreate : Args := withDefaults (childDefaults "bus_create")
  [("inputNum", .numbers .logical [1,1] false [realPart 1])]

#guard childDecision "bus_create" fresh.host (saveState fresh.host (serialize badCreate) badCreate)
  true badCreate == .invalid

#guard !snapshotHit fresh.host (saveState fresh.host (serialize [("x", number 1)]) [])
  (serialize [("x", .numbers .uint8 [1,1] false [realPart 1])])

#guard !snapshotHit fresh.host (saveState fresh.host (.cells [0,2] []) []) (.cells [2,0] [])
#guard !snapshotHit fresh.host (saveState fresh.host (.cells [0,0] []) []) (.cells [0,2] [])
#guard isequal (chars "𝄞") (vector [55348,56606])

example : ∃ c, resolve { initializerDefaults with nInputs := 513 } = .ready c ∧
    c.raw = { initializerDefaults with nInputs := 513 } :=
  resolved_nonempty _ rejected_packing.1

example (c : Config) (fits : packingFits c.raw) :
    2 * (c.lanes : Int) ≤ 1024 ∧ 2 * (c.lanes : Int) * (c.widthTail + 1 : Int) ≤ 9007199254740992 :=
  packing_limits c fits

example : decodeFloat 23 (⟨false, ⟨1065353216, by decide⟩⟩ : Word 31) =
    .finite false 8388608 (-23) := single_one

example : getVar "a" (serialize [("defaults", .cells [2,1]
    [chars "defaults", .cells [2,1] [chars "a", number 7]])]) = number 7 := column_defaults

#check decode_normal
#check scalar_cell_single
#check scalar_cell_custom
#check omitted_child_value
#check supplied_child_value
#check retained_prefix
#check reused_expand_hit
#check expand_prefix_cache_hit

#guard built [("floating_point", cellRow [chars "on"])] 32 7 false
#guard built [("floating_point", cellRow [chars "on"]), ("float_type", cellRow [chars "custom"]),
              ("exp_width", number 5), ("frac_width", number 11)] 16 7 false
#guard !childValid "munge" (serialize (childArgs "munge" (mungeArgs 513 18 false) missing))

def prefixDecision (live : Option Args) (keep : Bool) : Decision :=
  let settings := ((parentParams initializerDefaults).lookup "bus_expand").getD []
  let args := childArgs "bus_expand" (("variablePrefix", .text "z") :: settings) missing
  let site := { fresh with saved := saveState fresh.host (serialize args) args, current := live }
  let action := if keep then Reuse.keep 1 settings else Reuse.replace 1 "stage/bus_expand" settings
  (childStep (fun _ => site) missing "stage" [("bus_expand", settings)]
    [("bus_expand", action)] "bus_expand").decision

#guard prefixDecision none true == .hit
#guard prefixDecision (some [("variablePrefix", chars "z"), ("outputWidth", number 7)]) true == .hit
#guard prefixDecision (some [("variablePrefix", chars "changed")]) true == .draw
#guard prefixDecision (some [("variablePrefix", chars "z")]) false == .draw

end Casper.TwiddleStage2.Client
