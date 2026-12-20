import CasperLean.Candidates

/-!
Public candidate client. This file deliberately uses the framework's complete
candidate import surface. It is not a substitute for the canonical isolated
inventory capture, fresh verification, or independent acceptance.
-/

open Casper.Blocks.SquareTransposer

universe u

example : maskDefaults = ⟨0, false⟩ := mask_defaults_exact

-- Exhaustive resolved configuration, including the successful empty case.
example (p : Parameters) :
    (p.nInputs < 0 ∧ resolve p = .rejected) ∨
    (p.nInputs = 0 ∧ resolve p = .empty) ∨
    (0 < p.nInputs ∧ resolve p = .populated p.nInputs.toNat p.async) :=
  configuration_partition p

-- The callback's cached path precedes mask/parameter revalidation.
example (mask : Bool) (p : Parameters) :
    initializerOutcome ⟨.hit, mask⟩ p = .cachedNoop ∧
    initializerActions ⟨.hit, mask⟩ p = [.probeCache, .returnCached] :=
  initializer_cached_noop mask p

-- Main total public contract, over arbitrary payloads and control histories.
example {α : Type u} (p : Parameters) (initial : α)
    (input : CircuitInput α) (t : Nat) :
    runFamily p initial input t = familySpecification p initial input t :=
  family_contract p initial input t

example {α : Type u} (async : Bool) (initial : α)
    (input : CircuitInput α) (t : Nat) :
    runFamily ⟨0, async⟩ initial input t = .ok [] :=
  family_empty_success async initial input t

-- Full-rate transpose is quantified over every frame and lane.
example {α : Type u} (n : Nat) (async : Bool) (initial : α)
    (data : Nat → Nat → α) (f : Nat) (o r : Fin (laneCount n)) :
    (runAt n async initial (continuousInput data) (frameClock n f r.val)).data o =
      data (f * laneCount n + o.val) r.val :=
  runAt_matrix n async initial data f o r

-- Progress assumes only an input-side service enumeration; all stalls may vary.
example {α : Type u} {n : Nat} {enable : Nat → Bool} {clock : Nat → Nat}
    (service : ServiceEnumeration enable clock) (initial : α)
    (data : Nat → Nat → α) (f : Nat) (o r : Fin (laneCount n)) :
    ∃ t, t = clock (laneCount n - 1 + f * laneCount n + r.val) + n ∧
      (runAt n true initial (serviceInput enable data) t).valid = some true ∧
      (runAt n true initial (serviceInput enable data) t).data o =
        data (clock (f * laneCount n + o.val)) r.val :=
  runAt_stalled_delivery service initial data f o r

-- Arbitrary resync changes delivery coordinates without losing accepted cells.
example {α : Type u} {n : Nat} {enable : Nat → Bool} {clock : Nat → Nat}
    (service : ServiceEnumeration enable clock) (reset : Nat → Bool)
    (initial : α) (data : Nat → Nat → α) (k : Nat) (q : Fin (laneCount n)) :
    let time := deliveryClock n enable reset clock k q
    let lane := deliveryLane n enable reset clock k q
    (runAt n true initial (controlledInput enable reset data) time).data lane =
        data (clock k) q.val ∧
    (runAt n true initial (controlledInput enable reset data) time).valid = some true ∧
    k ≤ deliveryIndex n enable reset clock k q ∧
    deliveryIndex n enable reset clock k q ≤ k + 2 * (laneCount n - 1) :=
  runAt_arbitrary_delivery service reset initial data k q

-- Uniqueness covers every physical clock with dvalid=true, not just a schedule.
example {n t t' o o' : Nat} {enable : Nat → Bool} {clock : Nat → Nat}
    (service : ServiceEnumeration enable clock) (reset : Nat → Bool)
    (ho : o < laneCount n) (ho' : o' < laneCount n)
    (hv : outputService n enable t = true) (hv' : outputService n enable t' = true)
    (p : Nat × Nat)
    (hp : sourceOrigin n true enable reset t o = some p)
    (hp' : sourceOrigin n true enable reset t' o' = some p) :
    t = t' ∧ o = o' :=
  sourceOrigin_valid_no_duplication service reset ho ho' hv hv' p hp hp'

-- Uniqueness also holds after input service stops permanently. The observed
-- payloads here are independent physical-clock/lane tags, not arbitrary equal
-- application values; no fairness or future-service hypothesis is needed.
example {n t t' : Nat} (async : Bool) (enable reset : Nat → Bool)
    (o o' : Fin (laneCount n))
    (hv : async = true → (runAt n async none (identityInput enable reset) t).valid = some true)
    (hv' : async = true → (runAt n async none (identityInput enable reset) t').valid = some true)
    (p : Nat × Nat)
    (hp : (runAt n async none (identityInput enable reset) t).data o = some p)
    (hp' : (runAt n async none (identityInput enable reset) t').data o' = some p) :
    t = t' ∧ o = o' :=
  runAt_identity_no_duplication_finite async enable reset o o' hv hv' p hp hp'

-- The actual public list slot carries the corresponding represented lane.
example {α : Type u} {n : Nat} (async : Bool) (out : CircuitOutput α n)
    (q : Fin (laneCount n)) :
    (publicValues async out)[q.val + 1]? = some (.payload (out.data q)) :=
  public_payload_slot async out q

-- A distinguishing executable witness: valid does not mean startup is filled.
example :
    (runAt 1 true none Witnesses.fullRate 0).valid = some false ∧
    (runAt 1 true none Witnesses.fullRate 1).valid = some true ∧
    Witnesses.observed 1 true Witnesses.fullRate 1 = [none, none] :=
  Witnesses.startup_valid_is_not_filled

example (i j k l : Nat) : muxName i j = muxName k l ↔ i = k ∧ j = l :=
  mux_names_collision_free_iff i j k l

example (n i j k l : Nat) (a : Bool) (hn : 0 < n)
    (hi : validMuxLocation n i j) (hk : validMuxLocation n k l) :
    ("barrel_switcher", barrelGraph n a) ∈ (generatedGraph n a).nested ∧
    muxNode i j ∈ (barrelGraph n a).nodes ∧ muxNode k l ∈ (barrelGraph n a).nodes ∧
    ((muxNode i j).name = (muxNode k l).name ↔ i = k ∧ j = l) :=
  barrel_child_collision_free n a hn i j k l hi hk

example (e : Environment) (xs : List Value) (h : validatePairs e.field xs = false) :
    sameState e xs = .failed := validation_before_lookup e xs h

example (p n : String) (found : List FoundBlock) : (handles p n found).Pairwise (· < ·) :=
  handles_ascending p n found

namespace SquareTransposerChecks

private def context : Environment :=
  ⟨fun _ => ⟨"expr", true, true, some (number 3)⟩, fun _ => 77, none,
    "square_transposer", false, true⟩

private def keyed (key : List Value) : Environment :=
  {context with previous := some (makeData context (rowCell key) (collectFields key []))}

example :
    let xs := serialized .square [textValue "n_inputs", .numeric .single [2,0] []]
    sameState (keyed xs) xs = .failed := by decide +kernel

example :
    let args := [textValue "n_inputs", number 3 .uint16]
    let xs := serialized .square args
    let e := keyed xs
    (callback .square e args).steps = [.validateEmpty, .lookup, .cached] ∧
    sameState e (serialized .square [textValue "n_inputs", number 3 .int16]) = .miss ∧
    sameState (deleteLines e) xs = .miss := by decide +kernel

example :
    (callback .barrel {context with mask := "barrel_switcher"}
      [textValue "n_inputs", number 1 .uint64]).steps =
      [.validateEmpty, .lookup, .checkMask, .readSize, .readAsync, .validateSize, .castDouble,
       .munge, .invalidateState, .readLines, .deleteEach, .draw, .clean, .save] ∧
    (callback .delay context []).steps = [.checkMask, .maskError] := by decide +kernel

private def skipped : SaveResult → Bool
  | .unchanged => true
  | _ => false

example :
    let args := [textValue "x", number 3 .single]
    skipped (saveState (keyed args) (rowCell args :: args)) = true ∧
    skipped (saveState (keyed args) [rowCell args, textValue "x", number 3]) = false ∧
    skipped (saveState (keyed args) (rowCell [textValue "x", number 3] :: args)) = false := by
  decide +kernel

-- A NaN in the separate key must survive the whole-struct comparison.
example :
    let key := [textValue "x", missingValue]
    let fields := [textValue "async", textValue "off"]
    let old := makeData context (rowCell key) (collectFields fields [])
    saveState {context with previous := some old} (rowCell key :: fields) = .unchanged :=
  (nan_key_skips_save context rfl rfl).2.2

-- All other sites are fresh with matching masks, so a later call would succeed.
private def duplicateAt (bad name : String) : Site :=
  { parent := "square"
    found := [⟨"square", bad, true, 8⟩, ⟨"square", bad, true, 3⟩]
    link := fun _ => .other
    force := false
    existing := fun _ => (context, ⟨[], []⟩)
    fresh := {context with mask := if name == "barrel_switcher" then name else "delay_slr"} }

example :
    let attempt := squareCallback context (explicitArgs .square 1 true) (duplicateAt "dsync")
    attempt.visits = [("dsync", .failed)] ∧ attempt.saved = none :=
  duplicate_dsync_stops_redraw context _ (duplicateAt "dsync") ⟨1, true⟩ rfl
    (by decide) (by simp [handles, duplicateAt, List.eraseDups_cons])

example :
    let attempt := squareCallback context (explicitArgs .square 1 true) (duplicateAt "barrel_switcher")
    attempt.visits.map Prod.fst = ["dsync", "barrel_switcher"] ∧ attempt.saved = none := by
  let dsync : Child := ⟨"dsync", false, syncDelay 1, true, [370,52,400,78]⟩
  let barrel : Child := ⟨"barrel_switcher", true, 1, true, [245,22,305,222]⟩
  let sites := duplicateAt "barrel_switcher"
  have ok : (visitChild dsync (sites dsync.name)).isError = false := by
    rw [fresh_child_has_no_cache]
    · simp [dsync, sites, duplicateAt]
      decide +kernel
    · simp [dsync, sites, handles, duplicateAt]
  have bad : visitChild barrel (sites barrel.name) = .failed := by
    simp [barrel, sites, visitChild, reuseBlock, handles, duplicateAt, List.eraseDups_cons]
  have stop := first_child_error_stops_redraw context (explicitArgs .square 1 true) sites
    ⟨1, true⟩ rfl [dsync] barrel ((List.range (laneCount 1)).flatMap (laneChildren 1 true))
    rfl (by simpa using ok) (by rw [bad]; rfl)
  exact ⟨congrArg (List.map Prod.fst) stop.1, stop.2⟩

example (n : Nat) (input : CircuitInput Nat) (t : Nat) (idle : input.enable t = false) :
    (frontPacket n true 0 input (t+1)).selector = (frontPacket n true 0 input t).selector ∧
    (frontPacket n true 0 input t).sync = false :=
  idle_sync_ignored n 0 input t idle

example (n : Nat) (input : CircuitInput Nat) (t : Nat) :
    (runAt n true 0 input t).sync = true → (runAt n true 0 input t).valid = some true :=
  async_sync_valid n 0 input t

end SquareTransposerChecks
