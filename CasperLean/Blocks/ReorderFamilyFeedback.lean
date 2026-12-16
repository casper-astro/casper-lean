import CasperLean.Blocks.ReorderFamilyWitnesses

/-!
Higher-order map write-forwarding correctness at pin 6989d899e (CASPER-061).

In `reorder_init.m`, higher-order (`order > 2`) single-buffer drawings bound
`update_latency = min(map_latency, map_length - 2)` so
`write_pipeline = update_latency + 2 <= map_length`, and forward in-flight
`current_map` writes across ages `map_latency` down to `0` (newest match wins)
via `forward_map_writes`.

This module proves:
1. `sourceForwardedMap_eq_latest`: for every resolved circuit, trace, and clock
   `time >= c.mapLatency`, the hardware forwarding cascade equals the exact
   latest-write state of `current_map` through clock `time` inclusive.
2. `inplaceGeneral_frameLength_ge_four`: every resolved higher-order drawing has
   `frameLength >= 4`, hence `writePipeline <= frameLength`.
3. `forwarding_deadline_always_met`: for every unit-separated enable schedule
   (including zero stalls and arbitrary stalls), a slot's map write always
   arrives on or before the next visit's forwarding clock.
4. `feedback_event_three_now_delivered`: on the former CASPER-061 stall
   counterexample (`feedbackConfig` with `feedbackTrace`), event 3 and the
   post-stall frame are now delivered cleanly with zero event loss.
-/

namespace Casper.ReorderFamily

theorem input_clock_frame_gap (eventClock : Nat → Nat)
    (unitSeparated : ∀ event, eventClock event + 1 ≤ eventClock (event + 1))
    (first distance : Nat) :
    eventClock first + distance ≤ eventClock (first + distance) := by
  induction distance with
  | zero => simp
  | succ distance ih =>
    have next := unitSeparated (first + distance)
    change eventClock first + (distance + 1) ≤ eventClock ((first + distance) + 1)
    omega

/-- With `update_latency = min(map_latency, frameSize - 2)`, the physical
`current_map` write from `event` always arrives on or before the next visit
(`event + frameSize`) evaluates `forward_map_writes`, for EVERY `mapLatency`
and EVERY enable schedule (with zero or arbitrary stalls). -/
theorem forwarding_deadline_always_met (eventClock : Nat → Nat)
    (unitSeparated : ∀ event, eventClock event + 1 ≤ eventClock (event + 1))
    (frameSize mapLatency : Nat) (minFrame : 4 ≤ frameSize) (event : Nat) :
    eventClock event + (mapLatency + writePipeline frameSize mapLatency + 1) ≤
      eventClock (event + frameSize) + (mapLatency + 1) := by
  have gap := input_clock_frame_gap eventClock unitSeparated event frameSize
  have pipe := (update_latency_bounded frameSize mapLatency minFrame).2.1
  omega

/-- Every resolved `inplaceGeneral` configuration has `frameLength >= 4`
(since length 1 has order 1 and length 2 permutations have order 1 or 2),
so `writePipeline <= frameLength` holds unconditionally. -/
theorem inplaceGeneral_frameLength_ge_four (raw : RawConfig) (c : Resolved)
    (resolved : resolve raw = .ready c) (mode : c.mode = .inplaceGeneral) :
    4 ≤ frameLength c ∧ writePipeline (frameLength c) c.mapLatency ≤ frameLength c := by
  obtain ⟨p, emitted, ready⟩ := resolved_plan _ _ resolved
  obtain ⟨lenPos, _, _, _, _, pow2, _, choose⟩ := planRaw_emitted _ _ emitted
  obtain ⟨order, _, after, origin⟩ := chooseOrder_plan _ _ choose
  obtain ⟨rfl, _, _⟩ := afterOrder_plan _ _ _ after
  obtain ⟨rfl, addr, _, _, _⟩ := resolvePlan_emission _ _ ready
  have hmode : modeOf (effectiveDoubleBuffer raw) order = .inplaceGeneral := mode
  have hparams : effectiveDoubleBuffer raw = 0 ∧ order ≠ 1 ∧ order ≠ 2 := by
    unfold modeOf at hmode
    split at hmode; · cases hmode
    next h1 =>
      split at hmode
      next hdb =>
        split at hmode; · cases hmode
        next h2 =>
          simp only [beq_iff_eq] at h1 hdb h2
          exact ⟨hdb, h1, h2⟩
      next => cases hmode
  have hcomp : computeOrder raw.map = .found order := by
    rcases origin with ⟨h1, _⟩ | ⟨_, hc⟩
    · omega
    · exact hc
  have hlenEq : frameLength (resolveEmission (makeRawPlan raw order)) = raw.map.length := by
    simp [frameLength, resolveEmission, makeRawPlan]
  have hbitsPos : 0 < ceilBits raw.map.length := by
    rcases addr with hid | hpos
    · change modeOf (effectiveDoubleBuffer raw) order = .identity at hid
      rw [hmode] at hid; cases hid
    · exact hpos
  have hge4 : 4 ≤ raw.map.length := by
    by_cases h1 : ceilBits raw.map.length = 1
    · have hlen2 : raw.map.length = 2 := by rw [← pow2, h1]
      cases hm : raw.map with
      | nil => simp [hm] at hlen2
      | cons a rest =>
        cases rest with
        | nil => simp [hm] at hlen2
        | cons b rest2 =>
          cases rest2 with
          | cons _ _ => simp [hm] at hlen2
          | nil =>
            rw [hm] at hcomp
            unfold computeOrder at hcomp
            split at hcomp
            next hperm =>
              have h0 : ([a, b] : List Int).contains 0 = true := by
                have := List.all_eq_true.mp hperm 0 (List.mem_range.mpr (by simp))
                simpa using this
              have h1m : ([a, b] : List Int).contains 1 = true := by
                have := List.all_eq_true.mp hperm 1 (List.mem_range.mpr (by simp))
                simpa using this
              simp only [List.contains_cons, List.contains_nil, Bool.or_false,
                Bool.or_eq_true, beq_iff_eq] at h0 h1m
              rcases h0 with rfl | rfl <;> rcases h1m with hba | hba
              · omega
              · subst hba
                change orderFold [0, 1] (List.range 2) 1 = .found order at hcomp
                have : orderFold [0, 1] (List.range 2) 1 = .found 1 := by decide
                rw [this] at hcomp
                cases hcomp
                exact absurd rfl hparams.2.1
              · subst hba
                change orderFold [1, 0] (List.range 2) 1 = .found order at hcomp
                have : orderFold [1, 0] (List.range 2) 1 = .found 2 := by decide
                rw [this] at hcomp
                cases hcomp
                exact absurd rfl hparams.2.2
              · omega
            next => cases hcomp
    · have hbitsGe2 : 2 ≤ ceilBits raw.map.length := by omega
      have hpow : 2 ^ 2 ≤ 2 ^ ceilBits raw.map.length :=
        Nat.pow_le_pow_right (by decide) hbitsGe2
      omega
  rw [hlenEq]
  exact ⟨hge4, (update_latency_bounded raw.map.length _ hge4).2.1⟩

theorem forwardWrites_append (base addr : Nat) (xs ys : List (Option (Write Nat Nat))) :
    forwardWrites base addr (xs ++ ys) = forwardWrites (forwardWrites base addr xs) addr ys := by
  induction xs generalizing base with
  | nil => rfl
  | cons x rest ih =>
    cases x with
    | none => exact ih base
    | some w => exact ih (if w.address == addr then w.value else base)

theorem historyCell_succ {κ α : Type} [DecidableEq κ] (initial : Memory κ α)
    (writes : Nat → Option (Write κ α)) (time : Nat) (address : κ) :
    historyCell initial writes (time + 1) address =
      match writes time with
      | none => historyCell initial writes time address
      | some event =>
        if event.address = address then ⟨event.value, some event.eventId⟩
        else historyCell initial writes time address := by
  have hmem : memoryRun initial (writesBefore writes (time + 1)) address =
      memoryTick (memoryRun initial (writesBefore writes time)) (writes time) address := by
    rw [writesBefore_succ, memory_run_optional]
  have h1 : historyCell initial writes (time + 1) address =
      memoryRun initial (writesBefore writes (time + 1)) address := by
    rw [memory_run_latest]; unfold historyCell; split <;> simp [*, writtenCell]
  have h2 : historyCell initial writes time address =
      memoryRun initial (writesBefore writes time) address := by
    rw [memory_run_latest]; unfold historyCell; split <;> simp [*, writtenCell]
  rw [h1, hmem]
  cases writes time with
  | none => exact h2.symm
  | some event =>
    unfold memoryTick memoryStep writtenCell
    by_cases hEq : address = event.address
    · subst hEq; simp
    · have hNe : event.address ≠ address := fun h => hEq h.symm
      simp [hEq, hNe, h2]

/-- Folding `forwardWrites` over the contiguous write window `[start, start + count)`
starting from `historyCell` at `start` produces the exact `historyCell` value at
`start + count` (including every in-flight write and newest-wins tie breaking). -/
theorem forwardWrites_historyCell (initial : Memory Nat Nat)
    (writes : Nat → Option (Write Nat Nat)) (start count addr : Nat) :
    forwardWrites (historyCell initial writes start addr).value addr
      ((List.range count).map fun i => writes (start + i)) =
      (historyCell initial writes (start + count) addr).value := by
  induction count with
  | zero => simp [forwardWrites]
  | succ count ih =>
    rw [List.range_succ, List.map_append, forwardWrites_append, ih]
    simp only [List.map_cons, List.map_nil]
    have hsucc : start + (count + 1) = (start + count) + 1 := by omega
    rw [hsucc, historyCell_succ]
    cases writes (start + count) with
    | none => rfl
    | some w =>
      by_cases hEq : w.address = addr
      · simp [forwardWrites, hEq]
      · simp [forwardWrites, hEq]

theorem reverse_range_clockDelay {α : Type} (fill : α) (signal : Nat → α)
    (depth time : Nat) (ready : depth ≤ time) :
    ((List.range (depth + 1)).reverse).map (fun age => clockDelay fill age signal time) =
      (List.range (depth + 1)).map (fun i => signal (time - depth + i)) := by
  have hrev : (List.range (depth + 1)).reverse = (List.range (depth + 1)).map (fun i => depth - i) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_reverse, List.length_range, List.getElem_range, List.getElem_map]
      omega
  rw [hrev, List.map_map]
  apply List.map_congr_left
  intro i hi
  have hlt : i < depth + 1 := List.mem_range.mp hi
  have hle : ¬ time < depth - i := by omega
  have hsub : time - (depth - i) = time - depth + i := by omega
  simp [Function.comp, clockDelay, hle, hsub]

/-- Core forwarding equivalence theorem (CASPER-061): for EVERY resolved circuit `c`,
arbitrary trace `trace`, and every clock `time >= c.mapLatency`, the hardware
`forward_map_writes` output `sourceForwardedMap` equals the exact latest-write
`current_map` cell at `daddr1(time)` through clock `time` inclusive. -/
theorem sourceForwardedMap_eq_latest (c : Resolved) (trace : Nat → Input)
    (vendorInitial : Nat → LaneData) (time : Nat) (ready : c.mapLatency ≤ time) :
    sourceForwardedMap c (executionWires c trace vendorInitial) time =
      (historyCell (initialMapMemory c)
        (fun k => (actualSample c trace vendorInitial k).mapWrite)
        (time + 1)
        (clockDelay 0 (c.mapLatency + 1) (executionWires c trace vendorInitial).low time %
          frameLength c)).value := by
  have contract := circuit_refines_source c trace vendorInitial
  unfold sourceForwardedMap
  have hnotlt : ¬ time < c.mapLatency := by omega
  have hbase : clockDelay 0 c.mapLatency
      (fun k => ((executionWires c trace vendorInitial).mapRead k).value) time =
      (historyCell (initialMapMemory c)
        (fun k => (actualSample c trace vendorInitial k).mapWrite)
        (time - c.mapLatency)
        (clockDelay 0 (c.mapLatency + 1) (executionWires c trace vendorInitial).low time %
          frameLength c)).value := by
    simp only [clockDelay, hnotlt, ite_false]
    rw [contract.mapRead_eq (time - c.mapLatency)]
    have haddr : clockDelay 0 1 (executionWires c trace vendorInitial).low (time - c.mapLatency) =
        clockDelay 0 (c.mapLatency + 1) (executionWires c trace vendorInitial).low time := by
      by_cases h1 : time - c.mapLatency < 1
      · have h2 : time < c.mapLatency + 1 := by omega
        simp [clockDelay, h1, h2]
      · have h2 : ¬ time < c.mapLatency + 1 := by omega
        have hsub : time - c.mapLatency - 1 = time - (c.mapLatency + 1) := by omega
        simp [clockDelay, h1, h2, hsub]
    rw [haddr]
    rfl
  rw [hbase, reverse_range_clockDelay none (executionWires c trace vendorInitial).mapWrite
    c.mapLatency time ready]
  have hwin := forwardWrites_historyCell (initialMapMemory c)
    (fun k => (actualSample c trace vendorInitial k).mapWrite)
    (time - c.mapLatency) (c.mapLatency + 1)
    (clockDelay 0 (c.mapLatency + 1) (executionWires c trace vendorInitial).low time % frameLength c)
  have hadd : time - c.mapLatency + (c.mapLatency + 1) = time + 1 := by omega
  rw [hadd] at hwin
  exact hwin

def feedbackConfig : Resolved := resolveEmission (makeRawPlan generalWitness 3)

def feedbackWord : Word := ⟨0, 16, false, 0⟩

/-- Former CASPER-061 stall trace: eight accepted events, eight stalled clocks,
then continuous acceptance. -/
def feedbackTrace (time : Nat) : Input :=
  ⟨false, decide (time < 8 ∨ 16 ≤ time), fun _ => feedbackWord⟩

def feedbackVendor : Nat → LaneData := fun _ _ => feedbackWord

theorem feedback_config_resolves : resolve generalWitness = .ready feedbackConfig :=
  general_order_resolves

theorem feedback_words_legal : LegalInputWords feedbackConfig feedbackTrace := by
  intro time lane bound
  change 0 < 16 ∧ 0 < 2 ^ 16 ∧
    (16 = 16 ∧ false = false ∧ (0 : Int) = 0) ∧ (false = true → 0 ≤ 16)
  decide

theorem feedback_initial_words_legal :
    LegalInitialWords feedbackConfig feedbackTrace feedbackVendor := by
  intro address lane bound
  change 0 < 2 ^ 16 ∧ (16 = 16 ∧ false = false ∧ (0 : Int) = 0)
  decide

theorem feedback_never_resets (time : Nat) : (feedbackTrace time).sync = false := rfl

theorem feedback_enable_is_fair (bound : Nat) :
    ∃ time, bound ≤ time ∧ (feedbackTrace time).en = true := by
  refine ⟨bound + 16, by omega, ?_⟩
  have afterPause : 16 ≤ bound + 16 := by omega
  simp [feedbackTrace, afterPause]

theorem feedback_event_three_accepted : (feedbackTrace 3).en = true := by decide

/-- On the former CASPER-061 counterexample (`feedbackConfig` with `feedbackTrace`),
all four first-frame events (including event 3) and the post-stall second frame
are now delivered cleanly with valid asserted and exact map updates. -/
theorem feedback_event_three_now_delivered :
    (circuitAt feedbackConfig feedbackTrace feedbackVendor 11).origin = some 3 ∧
    (circuitAt feedbackConfig feedbackTrace feedbackVendor 11).valid = true ∧
    (List.range 4).map (fun slot =>
      (circuitAt feedbackConfig feedbackTrace feedbackVendor (8 + slot)).origin) =
      [some 1, some 2, some 0, some 3] ∧
    (List.range 4).map (fun slot =>
      (circuitAt feedbackConfig feedbackTrace feedbackVendor (20 + slot)).origin) =
      [some 5, some 6, some 4, some 7] ∧
    (List.range 4).map (fun address =>
      ((stateAt feedbackConfig feedbackTrace feedbackVendor 13).currentMap address).value) =
      [2, 0, 1, 3] := by decide

end Casper.ReorderFamily
