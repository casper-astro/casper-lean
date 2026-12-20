import CasperLean.Blocks.XengContract

/-! Exact feedback latency, event identity, synchronization and bounded local
production for the composed engine. The event trace is diagnostic provenance,
not an added hardware-valid signal. Its tags distinguish equal payloads. No
losslessness claim is made for the downstream descrambler: its accepted memory
contract retains collisions and the odd-antenna overwrite counterexample. -/
namespace Casper.Xeng

theorem auto_half_ceiling (c : Config) :
    AutoTap.halfCeil (autoConfig c) = (Source.ceilHalf (antennas c) : Int) := by
  simp only [AutoTap.halfCeil, autoConfig, Source.ceilHalf, Int.natCast_ediv,
    Int.natCast_add, Int.natCast_one]
  rfl

theorem auto_half_floor (c : Config) :
    AutoTap.halfFloor (autoConfig c) = (Source.floorHalf (antennas c) : Int) := by
  simp only [AutoTap.halfFloor, autoConfig, Source.floorHalf, Int.natCast_ediv]
  rfl

/-- The parent source formula uses truncated natural differences; the accepted
child uses integer arithmetic before conversion to a delay. Both differences
are nonnegative here, so this bridge preserves both parity branches. -/
theorem auto_loop_length_source (c : Config) :
    AutoTap.loopLength (autoConfig c) =
      (Source.autoLoopDelay (antennas c) c.accLen : Int) := by
  have hacc : 1 ≤ c.accLen := by have hp := c.accLen_pos; omega
  have hhalf := (Source.halves_partition (antennas c)).2
  change (c.accLen : Int) * AutoTap.halfCeil (autoConfig c) -
    AutoTap.halfFloor (autoConfig c) = _
  rw [auto_half_ceiling, auto_half_floor]
  unfold Source.autoLoopDelay
  rw [Int.natCast_add, Int.natCast_mul, Int.natCast_sub hacc, Int.natCast_sub hhalf]
  ring

theorem auto_loop_delay_source (c : Config) :
    AutoTap.loopDelay (autoConfig c) = Source.autoLoopDelay (antennas c) c.accLen := by
  unfold AutoTap.loopDelay
  rw [auto_loop_length_source]
  rfl

theorem feedback_frame_balance (c : Config) :
    AutoTap.loopDelay (autoConfig c) + baselineCount c * (c.accLen + 1) = frameLength c := by
  rw [auto_loop_delay_source]
  change Source.autoLoopDelay (antennas c) c.accLen +
    Source.tailDelay (antennas c) c.accLen = antennas c * c.accLen
  exact Source.feedback_frame_delay _ _ (by have hp := c.accLen_pos; omega)

/-- An original antenna word returns through the last baseline's delayed path
and the actual auto-tap loop exactly one complete frame later. The initial
contents of every represented register and loop pipeline remain arbitrary. -/
theorem feedback_delivery (c : Config) (hc : Legal c) (initial : Startup c)
    (input : Nat → Input c) (n : Nat) :
    (tapTrace c initial input 0 (n + frameLength c)).endData = (input n).ant := by
  change (AutoTap.wiredExecute (autoConfig c) initial.auto (autoInput c initial input)
    (n + frameLength c)).aEndOut = _
  rw [AutoTap.source_execution_refines]
  have htime : n + frameLength c =
      (n + baselineCount c * (c.accLen + 1)) + AutoTap.loopDelay (autoConfig c) := by
    have h := feedback_frame_balance c
    omega
  rw [htime, AutoTap.loop_delivery _ (auto_legal c hc)]
  exact antenna_path_delivery c hc initial input (baselineCount c) n

theorem baseline_forwarding_step (c : Config) (hc : Legal c) (j : Nat)
    (hj : j < baselineCount c) (initial : CasperLean.BaselineTap.Startup (baselineConfig c j))
    (bus : Nat → TapBus c) (t : Nat) :
    (fromBaseline c j (CasperLean.BaselineTap.execute (baselineConfig c j) initial
      (fun k => baselineInput c j (bus k)) (t + 1))).nonDelayed = (bus t).nonDelayed ∧
    (fromBaseline c j (CasperLean.BaselineTap.execute (baselineConfig c j) initial
      (fun k => baselineInput c j (bus k)) (t + 1))).endData = (bus t).endData ∧
    (fromBaseline c j (CasperLean.BaselineTap.execute (baselineConfig c j) initial
      (fun k => baselineInput c j (bus k)) (t + 1))).reset = (bus t).reset := by
  have h := CasperLean.BaselineTap.forwarding_contract (baselineConfig c j)
    (baseline_legal c hc ⟨j, hj⟩) initial (fun k => baselineInput c j (bus k)) t
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- The non-delayed antenna, loop-end data and reset channels each acquire one
clock per baseline. Sync is proved separately to acquire zero clocks. -/
theorem tap_forwarding_delivery (c : Config) (hc : Legal c) (initial : Startup c)
    (input : Nat → Input c) (j n : Nat) (hj : j ≤ baselineCount c) :
    (tapTrace c initial input j (n + j)).nonDelayed = (input n).ant ∧
    (tapTrace c initial input j (n + j)).endData = (tapTrace c initial input 0 n).endData ∧
    (tapTrace c initial input j (n + j)).reset = (input n).sync := by
  induction j with
  | zero =>
    simp [tapTrace, AutoTap.source_execution_refines, fromAuto,
      AutoTap.execute, autoInput]
  | succ j ih =>
    have hp := ih (by omega)
    have hf := baseline_forwarding_step c hc j (by omega) (initial.baseline j)
      (tapTrace c initial input j) (n + j)
    rw [show n + (j + 1) = (n + j) + 1 by omega]
    exact ⟨hf.1.trans hp.1, hf.2.1.trans hp.2.1, hf.2.2.trans hp.2.2⟩

/-- The public input clocks of both operands at product clock u. The selector
compares the public sync age at n, the clock of the non-delayed operand. -/
def externalBaselineOperands (c : Config) (input : Nat → Input c) (j u : Nat) :
    AntennaWord c × AntennaWord c :=
  let n := u - (j + 1)
  ((input (u - (j + 1) * (c.accLen + 1))).ant,
    if CasperLean.BaselineTap.age (fun k => (input k).sync) n % frameLength c < (j + 1) * c.accLen
    then (input (n - frameLength c)).ant else (input n).ant)

private theorem age_after_forwarded_sync (localReset publicSync : Nat → Bool) (j s : Nat)
    (wire : ∀ n, localReset (n + j) = publicSync n) (pulse : publicSync s = true) (k : Nat) :
    CasperLean.BaselineTap.age localReset ((s + 1 + k) + j) =
      CasperLean.BaselineTap.age publicSync (s + 1 + k) := by
  induction k with
  | zero =>
    rw [Nat.add_zero, show s + 1 + j = (s + j) + 1 by omega]
    simp only [CasperLean.BaselineTap.age, wire, pulse, ite_true]
  | succ k ih =>
    rw [show (s + 1 + (k + 1)) + j = ((s + 1 + k) + j) + 1 by omega]
    change (if localReset ((s + 1 + k) + j) then 0 else
      CasperLean.BaselineTap.age localReset ((s + 1 + k) + j) + 1) =
      (if publicSync (s + 1 + k) then 0 else CasperLean.BaselineTap.age publicSync (s + 1 + k) + 1)
    rw [wire, ih]

/-- At u = n+j+1 the selector sees both public alternatives once n reaches
one frame. A public pulse strictly before n synchronizes even an arbitrary
startup reset prefix. Later syncs may occur anywhere. -/
theorem baseline_postfill_operands (c : Config) (hc : Legal c) (initial : Startup c)
    (input : Nat → Input c) (j : Fin (baselineCount c)) (s u : Nat)
    (pulse : (input s).sync = true) (frame : frameLength c + j.val + 1 ≤ u)
    (restart : s + j.val + 2 ≤ u) :
    let regs := CasperLean.BaselineTap.specifiedRegisters (baselineConfig c j.val)
      (initial.baseline j.val) (specifiedBaselineInput c initial input j.val) u
    (regs.delayed, regs.selected) = externalBaselineOperands c input j.val u := by
  let n := u - (j.val + 1)
  have hu : u = (n + j.val) + 1 := by dsimp [n]; omega
  have hn : frameLength c ≤ n := by omega
  have hj := j.isLt
  have hd : (j.val + 1) * (c.accLen + 1) ≤ u := by
    have hN : j.val + 1 ≤ antennas c := by unfold baselineCount at hj; omega
    have hmul := Nat.mul_le_mul_right c.accLen hN
    change antennas c * c.accLen + j.val + 1 ≤ u at frame
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have left := antenna_path_delivery c hc initial input (j.val + 1)
    (u - (j.val + 1) * (c.accLen + 1))
  rw [show u - (j.val + 1) * (c.accLen + 1) + (j.val + 1) * (c.accLen + 1) = u by omega] at left
  have forward := tap_forwarding_delivery c hc initial input j.val n (Nat.le_of_lt hj)
  have feedback := feedback_delivery c hc initial input (n - frameLength c)
  rw [show n - frameLength c + frameLength c = n by omega] at feedback
  let reset := fun k => (specifiedBaselineInput c initial input j.val k).rst
  have wire (a : Nat) : reset (a + j.val) = (input a).sync := by
    change (tapSpecification c initial input j.val (a + j.val)).reset = _
    rw [← tap_history c hc initial input j.val (Nat.le_of_lt hj)]
    exact (tap_forwarding_delivery c hc initial input j.val a (Nat.le_of_lt hj)).2.2
  have phase := age_after_forwarded_sync reset (fun k => (input k).sync) j.val s wire pulse (n - (s + 1))
  rw [show s + 1 + (n - (s + 1)) = n by omega] at phase
  apply Prod.ext
  · change (tapSpecification c initial input (j.val + 1) u).delayed = _
    rw [← tap_history c hc initial input (j.val + 1) (by omega), tap_delayed_path]
    exact left
  · change (CasperLean.BaselineTap.specifiedRegisters (baselineConfig c j.val)
        (initial.baseline j.val) (specifiedBaselineInput c initial input j.val) u).selected =
      (if CasperLean.BaselineTap.age (fun k => (input k).sync) n % frameLength c < (j.val + 1) * c.accLen
       then (input (n - frameLength c)).ant else (input n).ant)
    conv_lhs => rw [hu]
    change (if CasperLean.BaselineTap.age reset (n + j.val) % frameLength c < (j.val + 1) * c.accLen
      then (tapSpecification c initial input j.val (n + j.val)).endData
      else (tapSpecification c initial input j.val (n + j.val)).nonDelayed) = _
    rw [phase, ← tap_history c hc initial input j.val (Nat.le_of_lt hj),
      forward.2.1, feedback, forward.1]

/-- Signed visibility defined entirely on the public antenna and sync histories. -/
def externalBaselineVisibility (c : Config) (input : Nat → Input c) (j u : Nat)
    (lane : DualPolCmac.Lane) : Int × Int :=
  let operands := externalBaselineOperands c input j u
  DualPolCmac.inputVisibility (CasperLean.BaselineTap.childConfig (baselineConfig c j))
    ⟨operands.1, operands.2, 0, false, false⟩ lane

/-- A selected local sum at t+2 equals an ordered interval of public-input
products, including both polarization components. The bounds apply to its
first product clock and hence to every subsequent product in the window. -/
theorem baseline_postfill_signed_window (c : Config) (hc : Legal c) (initial : Startup c)
    (input : Nat → Input c) (j : Fin (baselineCount c)) (t first s : Nat)
    (selected : baselineBoundary c initial input j.val t = true)
    (latest : Cmac.History.lastReset (baselineBoundary c initial input j.val) t = some first)
    (pulse : (input s).sync = true)
    (frame : c.multLatency + c.addLatency + (frameLength c + j.val + 1) ≤ first)
    (restart : c.multLatency + c.addLatency + (s + j.val + 2) ≤ first) :
    let start := first - (c.multLatency + c.addLatency)
    0 < t - first ∧ t - first ≤ c.accLen ∧
    (tapTrace c initial input (j.val + 1) (t + 2)).valid = true ∧
    ∀ lane, decodeAccumulator c (tapTrace c initial input (j.val + 1) (t + 2)) lane =
      (Cmac.History.intervalSum (fun u => (externalBaselineVisibility c input j.val u lane).1) start (t - first),
       Cmac.History.intervalSum (fun u => (externalBaselineVisibility c input j.val u lane).2) start (t - first)) := by
  let start := first - (c.multLatency + c.addLatency)
  obtain ⟨hp, hl, hv, hs⟩ := baseline_arbitrary_signed_window c hc initial input j t first
    selected latest (by omega)
  refine ⟨hp, hl, hv, ?_⟩
  intro lane
  rw [hs lane]
  have hterm (k : Nat) :
      CasperLean.BaselineTap.pairedVisibility (baselineConfig c j.val) (initial.baseline j.val)
        (specifiedBaselineInput c initial input j.val) (start + k) lane =
        externalBaselineVisibility c input j.val (start + k) lane := by
    have h := baseline_postfill_operands c hc initial input j s (start + k) pulse
      (by dsimp [start]; omega) (by dsimp [start]; omega)
    have h1 : (CasperLean.BaselineTap.specifiedChildTrace (baselineConfig c j.val)
        (initial.baseline j.val) (specifiedBaselineInput c initial input j.val) (start + k)).a1 =
        (externalBaselineOperands c input j.val (start + k)).1 := congrArg Prod.fst h
    have h2 : (CasperLean.BaselineTap.specifiedChildTrace (baselineConfig c j.val)
        (initial.baseline j.val) (specifiedBaselineInput c initial input j.val) (start + k)).a2 =
        (externalBaselineOperands c input j.val (start + k)).2 := congrArg Prod.snd h
    simp only [CasperLean.BaselineTap.pairedVisibility, externalBaselineVisibility,
      DualPolCmac.inputVisibility, h1, h2]
  unfold baselineSignedWindow CasperLean.BaselineTap.window
  apply Prod.ext
  · apply Cmac.History.intervalSum_congr
    exact fun k _ => congrArg Prod.fst (hterm k)
  · apply Cmac.History.intervalSum_congr
    exact fun k _ => congrArg Prod.snd (hterm k)

theorem final_end_delivery (c : Config) (hc : Legal c) (initial : Startup c)
    (input : Nat → Input c) (n : Nat) :
    (finalTap c initial input (n + frameLength c + baselineCount c)).endData = (input n).ant := by
  have h := (tap_forwarding_delivery c hc initial input (baselineCount c)
    (n + frameLength c) (Nat.le_refl _)).2.1
  exact h.trans (feedback_delivery c hc initial input n)

/-- Lift the already proved delayed-antenna schedule to diagnostic event tags.
The absent startup tags say nothing about hardware valid or startup bits. -/
def antennaEvents (c : Config) {α : Type} (input : Nat → α) (t : Nat) : Option (Nat × α) :=
  AutoTap.Delay.shiftRead (baselineCount c * (c.accLen + 1)) (fun _ => none)
    (fun n => some (n, input n)) t

def feedbackEvents (c : Config) {α : Type} (input : Nat → α) (t : Nat) : Option (Nat × α) :=
  (AutoTap.taggedLoop (autoConfig c) (antennaEvents c input) t).bind (fun event => event.2)

theorem loop_tag_history (c : Config) (hc : Legal c) {α : Type}
    (input : Nat → α) (t : Nat) :
    AutoTap.taggedLoop (autoConfig c) input t =
      if t < AutoTap.loopDelay (autoConfig c) then none
      else some (t - AutoTap.loopDelay (autoConfig c), input (t - AutoTap.loopDelay (autoConfig c))) := by
  cases hb : (autoConfig c).useBram
  · simp only [AutoTap.taggedLoop, hb, Bool.false_eq_true, ite_false, AutoTap.Delay.shiftRead_spec]
  · have hslots := AutoTap.ring_slots_positive (autoConfig c) (auto_legal c hc) hb
    simp only [AutoTap.taggedLoop, hb, ite_true]
    rw [AutoTap.Delay.ramRead_tagged (by omega : 0 < AutoTap.ringSlots (autoConfig c)), hslots.2]

theorem feedback_event_history (c : Config) (hc : Legal c) {α : Type}
    (input : Nat → α) (t : Nat) :
    feedbackEvents c input t =
      if t < frameLength c then none else some (t - frameLength c, input (t - frameLength c)) := by
  have hframe := feedback_frame_balance c
  unfold feedbackEvents
  rw [loop_tag_history c hc]
  by_cases hloop : t < AutoTap.loopDelay (autoConfig c)
  · rw [if_pos hloop, if_pos (by omega : t < frameLength c)]
    rfl
  · rw [if_neg hloop]
    change antennaEvents c input (t - AutoTap.loopDelay (autoConfig c)) = _
    rw [antennaEvents, AutoTap.Delay.shiftRead_spec]
    by_cases htail : t - AutoTap.loopDelay (autoConfig c) < baselineCount c * (c.accLen + 1)
    · rw [if_pos htail, if_pos (by omega : t < frameLength c)]
    · rw [if_neg htail, if_neg (by omega : ¬t < frameLength c)]
      have he : t - AutoTap.loopDelay (autoConfig c) - baselineCount c * (c.accLen + 1) =
          t - frameLength c := by omega
      rw [he]

theorem feedback_event_identity (c : Config) (hc : Legal c) {α : Type}
    (input : Nat → α) (n t : Nat) :
    feedbackEvents c input t = some (n, input n) ↔ t = n + frameLength c := by
  rw [feedback_event_history c hc]
  by_cases ht : t < frameLength c
  · simp [ht, show t ≠ n + frameLength c by omega]
  · simp only [ht, ite_false, Option.some.injEq, Prod.mk.injEq]
    constructor
    · intro h; omega
    · intro h
      have hn : t - frameLength c = n := by omega
      simp [hn]

theorem feedback_event_matches_value (c : Config) (hc : Legal c) (initial : Startup c)
    (input : Nat → Input c) (n t : Nat)
    (h : feedbackEvents c (fun k => (input k).ant) t = some (n, (input n).ant)) :
    (tapTrace c initial input 0 t).endData = (input n).ant := by
  rw [(feedback_event_identity c hc (fun k => (input k).ant) n t).mp h]
  exact feedback_delivery c hc initial input n

theorem feedback_event_injective (c : Config) (hc : Legal c) {α : Type}
    (input : Nat → α) (a b t : Nat)
    (ha : feedbackEvents c input t = some (a, input a))
    (hb : feedbackEvents c input t = some (b, input b)) : a = b := by
  have h₁ := (feedback_event_identity c hc input a t).mp ha
  have h₂ := (feedback_event_identity c hc input b t).mp hb
  omega

theorem feedback_delivery_clock_unique (c : Config) (hc : Legal c) {α : Type}
    (input : Nat → α) (n t u : Nat)
    (ht : feedbackEvents c input t = some (n, input n))
    (hu : feedbackEvents c input u = some (n, input n)) : t = u := by
  have h₁ := (feedback_event_identity c hc input n t).mp ht
  have h₂ := (feedback_event_identity c hc input n u).mp hu
  omega

theorem feedback_delivery_order (c : Config) (a b : Nat) :
    a + frameLength c < b + frameLength c ↔ a < b := by omega

theorem feedback_event_progress (c : Config) (hc : Legal c) {α : Type}
    (input : Nat → α) (deadline : Nat) :
    ∃ t, deadline < t ∧ feedbackEvents c input t = some (deadline + 1, input (deadline + 1)) := by
  refine ⟨deadline + 1 + frameLength c, by omega, ?_⟩
  exact (feedback_event_identity c hc input (deadline + 1) _).mpr rfl

theorem baseline_sync_passthrough (c : Config) (j : Nat)
    (initial : CasperLean.BaselineTap.Startup (baselineConfig c j))
    (bus : Nat → TapBus c) (t : Nat) :
    (fromBaseline c j (CasperLean.BaselineTap.execute (baselineConfig c j) initial
      (fun k => baselineInput c j (bus k)) t)).sync = (bus t).sync := by
  simp only [fromBaseline, CasperLean.BaselineTap.execute,
    CasperLean.BaselineTap.wired_assemble_refines, CasperLean.BaselineTap.assemble, baselineInput]

/-- The entire baseline cascade forwards the same present sync word at the
same clock, independent of startup, antenna parity or arithmetic data. -/
theorem tap_sync_history (c : Config) (initial : Startup c) (input : Nat → Input c)
    (j t : Nat) :
    (tapTrace c initial input j t).sync = some (SampleAndHold.bit
      (AutoTap.Sync.execute (AutoTap.syncDelay (autoConfig c)) (fun k => (input k).sync) t)) := by
  induction j with
  | zero =>
    simp only [tapTrace, AutoTap.source_execution_refines, fromAuto, AutoTap.execute, autoInput]
  | succ j ih =>
    change (fromBaseline c j (CasperLean.BaselineTap.execute (baselineConfig c j)
      (initial.baseline j) (fun k => baselineInput c j (tapTrace c initial input j k)) t)).sync = _
    rw [baseline_sync_passthrough]
    exact ih

theorem final_sync_equals_auto (c : Config) (initial : Startup c)
    (input : Nat → Input c) (t : Nat) :
    (finalTap c initial input t).sync = (tapTrace c initial input 0 t).sync := by
  unfold finalTap
  rw [tap_sync_history, tap_sync_history]

theorem auto_sync_delay_exact (c : Config) :
    AutoTap.syncDelay (autoConfig c) =
      c.addLatency + c.multLatency + c.accLen + baselineCount c + 2 := by
  unfold AutoTap.syncDelay AutoTap.syncLength
  rw [auto_half_floor]
  change ((c.addLatency : Int) + c.multLatency + c.accLen +
    (Source.floorHalf (antennas c) : Int) + 2).toNat = _
  unfold Source.floorHalf baselineCount
  omega

theorem auto_sync_delay_positive (c : Config) : 0 < AutoTap.syncDelay (autoConfig c) := by
  rw [auto_sync_delay_exact]
  omega

theorem metadata_middle_sync_exact (c : Config) (initial : Startup c)
    (input : Nat → Input c) (t : Nat) :
    (metadataControls c initial input).middleSync t =
      AutoTap.Sync.execute (AutoTap.syncDelay (autoConfig c)) (fun k => (input k).sync) t := by
  simp [metadataControls, finalTap, busSync, tap_sync_history]

/-- The second metadata sampler observes the auto-tap's retriggerable delayed
sync, including cancellation by a more recent sync, without baseline latency. -/
theorem metadata_middle_sync_event (c : Config) (initial : Startup c)
    (input : Nat → Input c) (t : Nat) :
    (metadataControls c initial input).middleSync t = true ↔
      ∃ k, k < t ∧ (input k).sync = true ∧
        t = k + AutoTap.syncDelay (autoConfig c) ∧
        ∀ j, k < j → j < t → (input j).sync = false := by
  rw [metadata_middle_sync_exact]
  exact AutoTap.Sync.event_contract _ (auto_sync_delay_positive c) _ t

def lastBaselineBoundary (c : Config) (initial : Startup c) (input : Nat → Input c) : Nat → Bool :=
  CasperLean.BaselineTap.boundaryStream (baselineConfig c (baselineCount c - 1))
    (initial.baseline (baselineCount c - 1))
    (fun k => baselineInput c (baselineCount c - 1) (tapTrace c initial input (baselineCount c - 1) k))

/-- Bounded production by the last baseline's own accumulator for every legal
configuration and arbitrary reset, validity, window and payload histories.
The local boundary excludes a proof based only on inherited chain-valid. -/
theorem last_baseline_local_progress (c : Config) (hc : Legal c) (initial : Startup c)
    (input : Nat → Input c) (deadline : Nat) :
    ∃ t, deadline < t ∧ t ≤ deadline + c.accLen ∧
      lastBaselineBoundary c initial input t = true ∧
      (finalTap c initial input (t + 2)).valid = true := by
  have hb := baseline_count_positive c
  have hj : baselineCount c - 1 < baselineCount c := by omega
  obtain ⟨t, ht, hbound, hlocal, hvalid⟩ :=
    CasperLean.BaselineTap.local_progress (baselineConfig c (baselineCount c - 1))
      (baseline_legal c hc ⟨baselineCount c - 1, hj⟩) (initial.baseline (baselineCount c - 1))
      (fun k => baselineInput c (baselineCount c - 1)
        (tapTrace c initial input (baselineCount c - 1) k)) deadline
  refine ⟨t, ht, hbound, hlocal, ?_⟩
  change (tapTrace c initial input (baselineCount c) (t + 2)).valid = true
  rw [show baselineCount c = (baselineCount c - 1) + 1 by omega]
  exact hvalid

theorem final_tap_unbounded_production (c : Config) (hc : Legal c) (initial : Startup c)
    (input : Nat → Input c) (deadline : Nat) :
    ∃ t, deadline < t ∧ t ≤ deadline + c.accLen + 2 ∧
      (finalTap c initial input t).valid = true := by
  obtain ⟨t, ht, hb, _, hv⟩ := last_baseline_local_progress c hc initial input deadline
  exact ⟨t + 2, by omega, by omega, hv⟩

/-- The general descrambler receives the actual parent-produced bus and window.
A start derived from those input controls, followed by a finite quiet interval,
services the selected narrow word at its exact public clock. No desired output
or child-correctness premise occurs in the service conditions. -/
theorem general_public_delivery (c : Config) (hc : Legal c) (hgeneral : antennas c ≠ 4)
    (initial : Startup c) (input : Nat → Input c) (base word : Nat)
    (hword : word < CasperLean.Blocks.XengDescramble.readWords (generalConfig c))
    (hstart : CasperLean.Blocks.XengDescramble.Circuit.starts (generalConfig c)
      (generalInputs c initial input) base = true)
    (armed : CasperLean.Blocks.XengDescramble.Circuit.readArmed (generalConfig c)
      (generalInputs c initial input) (base + 1) = true)
    (hquiet : ∀ j, j < word * (CasperLean.Blocks.XengDescramble.gap (generalConfig c) + 1) +
      CasperLean.Blocks.XengDescramble.gap (generalConfig c) →
      CasperLean.Blocks.XengDescramble.Circuit.starts (generalConfig c)
        (generalInputs c initial input) (base + 1 + j) = false) :
    (CasperLean.Blocks.XengDescramble.Circuit.readTrace (generalConfig c)
      (generalInputs c initial input)
      (base + 1 + (word * (CasperLean.Blocks.XengDescramble.gap (generalConfig c) + 1) +
        CasperLean.Blocks.XengDescramble.gap (generalConfig c)))).element = word ∧
    (execute c initial input
      (base + 1 + (word * (CasperLean.Blocks.XengDescramble.gap (generalConfig c) + 1) +
        CasperLean.Blocks.XengDescramble.gap (generalConfig c)) + 1)).valid = true := by
  have h := CasperLean.Blocks.XengDescramble.public_delivery (generalConfig c)
    (general_legal c hc hgeneral) (generalInputs c initial input) base word hword hstart armed hquiet
  refine ⟨h.1, ?_⟩
  simpa only [execute, Output.valid, correlation, if_neg hgeneral, correlationValid] using h.2

/-- The input-side memory guards retain overwrite and mixed-port collision
behavior. Under those explicit guards the public engine delivers the named
stored event, not merely an unspecified valid word. -/
theorem general_public_event_delivery (c : Config) (hc : Legal c)
    (hgeneral : antennas c ≠ 4) (initial : Startup c) (input : Nat → Input c)
    (base address written elapsed : Nat)
    (haddress : address < CasperLean.Blocks.XengDescramble.readWords (generalConfig c))
    (hstart : CasperLean.Blocks.XengDescramble.Circuit.starts (generalConfig c)
      (generalInputs c initial input) base = true)
    (armed : CasperLean.Blocks.XengDescramble.Circuit.readArmed (generalConfig c)
      (generalInputs c initial input) (base + 1) = true)
    (hquiet : ∀ j, j < address * (CasperLean.Blocks.XengDescramble.gap (generalConfig c) + 1) +
      CasperLean.Blocks.XengDescramble.gap (generalConfig c) →
      CasperLean.Blocks.XengDescramble.Circuit.starts (generalConfig c)
        (generalInputs c initial input) (base + 1 + j) = false)
    (htime : written + 1 + elapsed = base + 1 +
      (address * (CasperLean.Blocks.XengDescramble.gap (generalConfig c) + 1) +
        CasperLean.Blocks.XengDescramble.gap (generalConfig c)))
    (hwrite : CasperLean.Blocks.XengDescramble.Circuit.hits (generalConfig c)
      (CasperLean.Blocks.XengDescramble.Circuit.requests (generalConfig c)
        (generalInputs c initial input) written) address = true)
    (hretain : ∀ j, j ≤ elapsed →
      CasperLean.Blocks.XengDescramble.Circuit.hits (generalConfig c)
        (CasperLean.Blocks.XengDescramble.Circuit.requests (generalConfig c)
          (generalInputs c initial input) (written + 1 + j)) address = false) :
    (execute c initial input (written + 1 + elapsed + 1)).valid = true ∧
    (match (execute c initial input (written + 1 + elapsed + 1)).acc with
      | .inl _ => False
      | .inr out => out.acc = .defined
          (CasperLean.Blocks.XengDescramble.Circuit.storedCell (generalConfig c) written
            (CasperLean.Blocks.XengDescramble.Circuit.requests (generalConfig c)
              (generalInputs c initial input) written) address)) := by
  have h := CasperLean.Blocks.XengDescramble.public_event_delivery (generalConfig c)
    (general_legal c hc hgeneral) (generalInputs c initial input)
    base address written elapsed haddress hstart armed hquiet htime hwrite hretain
  simpa only [execute, Output.valid, correlation, if_neg hgeneral, correlationValid] using h

/-- The four-antenna branch has two public pipeline registers. Its finite
restart service condition is applied to controls computed from the actual
engine inputs, with no requirement on clocks after the selected read. -/
theorem four_public_delivery (c : Config) (hfour : antennas c = 4)
    (initial : Startup c) (input : Nat → Input c) (base word : Nat)
    (hword : word < Blocks.XengDescramble4Ant.readWordCount (fourConfig c))
    (hstart : Blocks.XengDescramble4Ant.startTrace (fourConfig c)
      (fourInputs c initial input) base = true)
    (armed : Blocks.XengDescramble4Ant.readArmed (fourConfig c)
      (fourInputs c initial input) (base + 1) = true)
    (hquiet : ∀ r, base < r → r < base + 1 +
      (word * Blocks.XengDescramble4Ant.readPeriod (fourConfig c) + (fourConfig c).shipDelay) →
      Blocks.XengDescramble4Ant.startTrace (fourConfig c) (fourInputs c initial input) r = false) :
    (Blocks.XengDescramble4Ant.readTrace (fourConfig c) (fourInputs c initial input)
      (base + 1 + (word * Blocks.XengDescramble4Ant.readPeriod (fourConfig c) +
        (fourConfig c).shipDelay))).address = word ∧
    (execute c initial input
      (base + 1 + (word * Blocks.XengDescramble4Ant.readPeriod (fourConfig c) +
        (fourConfig c).shipDelay) + 2)).valid = true := by
  have h := Blocks.XengDescramble4Ant.finite_restart_event_identity (fourConfig c)
    (Blocks.XengDescramble4Ant.startTrace (fourConfig c) (fourInputs c initial input))
    base hstart word hword hquiet
  refine ⟨h.2, ?_⟩
  have hv := (Blocks.XengDescramble4Ant.public_latency_exact (fourConfig c)
    (Blocks.XengDescramble4Ant.sourceInitialMemory (fourConfig c)) (fourInputs c initial input)
    (base + 1 + (word * Blocks.XengDescramble4Ant.readPeriod (fourConfig c) +
      (fourConfig c).shipDelay))).2.1
  have hf : Blocks.XengDescramble4Ant.readFire (Blocks.XengDescramble4Ant.familyReadConfig (fourConfig c))
      (Blocks.XengDescramble4Ant.readTrace (fourConfig c) (fourInputs c initial input)
        (base + 1 + (word * Blocks.XengDescramble4Ant.readPeriod (fourConfig c) +
          (fourConfig c).shipDelay))) = true := h.1
  have arm := XengDescrambleGate.stays_armed _ _ _ (word *
    Blocks.XengDescramble4Ant.readPeriod (fourConfig c) + (fourConfig c).shipDelay) armed
  simpa only [execute, Output.valid, correlation, if_pos hfour, correlationValid,
    Blocks.XengDescramble4Ant.execute] using hv.trans (Bool.and_eq_true_iff.mpr ⟨hf, arm⟩)

def outputWriter {c : Config} (out : Output c) : Option Blocks.XengDescramble4Ant.Writer :=
  match out.acc with
  | .inl four => four.accOut.bind (fun sample => sample.writer)
  | .inr _ => none

/-- Exact parent provenance on every clock after the public pipeline, including
invalid clocks and collisions. The latest event is derived from the actual
parent-produced inputs; payload equality does not identify events. -/
theorem four_output_writer_history (c : Config) (hfour : antennas c = 4)
    (initial : Startup c) (input : Nat → Input c) (t : Nat) :
    outputWriter (execute c initial input (t + 2)) =
      if Blocks.XengDescramble4Ant.readable (fourConfig c) (fourInputs c initial input) t
      then Blocks.XengDescramble4Ant.expectedWriter (fourConfig c) (fourInputs c initial input)
        (Blocks.XengDescramble4Ant.readTrace (fourConfig c) (fourInputs c initial input) t).address t
      else none := by
  have h := Blocks.XengDescramble4Ant.complete_output_contract (fourConfig c)
    (Blocks.XengDescramble4Ant.sourceInitialMemory (fourConfig c)) (fourInputs c initial input) t
  simp only [outputWriter, execute, correlation, if_pos hfour, Blocks.XengDescramble4Ant.execute]
  cases hs : (Blocks.XengDescramble4Ant.executeWith (fourConfig c)
      (Blocks.XengDescramble4Ant.sourceInitialMemory (fourConfig c))
      (fourInputs c initial input) (t + 2)).accOut with
  | none =>
    have hr := h.1.mp hs
    simp [hr]
  | some sample =>
    have hw := (h.2.1 sample hs).1
    have hr : Blocks.XengDescramble4Ant.readable (fourConfig c) (fourInputs c initial input) t = true := by
      cases hr : Blocks.XengDescramble4Ant.readable (fourConfig c) (fourInputs c initial input) t
      · have hn := h.1.mpr hr
        rw [hs] at hn
        cases hn
      · rfl
    simpa only [Option.bind_some, hr, ite_true] using hw

/-- Total circuit models cover every four-antenna demux and both tap delay
implementations. The raw sync and window histories below are actual inputs,
not a chosen intermediate tap-valid stream. -/
def productiveConfig (demux : Blocks.XengDescramble4Ant.Demux) (bram : Bool) : Config :=
  ⟨4, 1, 4, 1, 1, 2, if bram then 1 else 0, [1], demux, by decide, by decide⟩

def productiveInput (demux : Blocks.XengDescramble4Ant.Demux) (bram : Bool)
    (t : Nat) : Input (productiveConfig demux bram) :=
  ⟨5, t == 0, true, SampleAndHold.bit false⟩

theorem productive_configuration_legal (demux : Blocks.XengDescramble4Ant.Demux) (bram : Bool) :
    Legal (productiveConfig demux bram) := by
  cases demux <;> cases bram <;> decide

/-- This is execution of the composed datapath from its concrete raw input
history in all four demux modes and both delay branches. At clock 27 a valid
read exposes the accumulator bus accepted at clock 13, with a nonconjugated
writer identity; initialized RAM has no writer tag. -/
theorem full_engine_productive_witness (demux : Blocks.XengDescramble4Ant.Demux) (bram : Bool) :
    (execute (productiveConfig demux bram) (zeroStartup (productiveConfig demux bram))
      (productiveInput demux bram) 27).valid = true ∧
    outputWriter (execute (productiveConfig demux bram) (zeroStartup (productiveConfig demux bram))
      (productiveInput demux bram) 27) = some ⟨13, false⟩ := by
  let c := productiveConfig demux bram
  let initial := zeroStartup c
  let input := productiveInput demux bram
  have hc : Legal c := productive_configuration_legal demux bram
  have hfour : antennas c = 4 := rfl
  have hi : fourInputs c initial input = specifiedFourInputs c initial input := by
    exact four_input_history c hc initial input
  constructor
  · change (execute c initial input (25 + 2)).valid = true
    have hv := (Blocks.XengDescramble4Ant.public_latency_exact (fourConfig c)
      (Blocks.XengDescramble4Ant.sourceInitialMemory (fourConfig c)) (fourInputs c initial input) 25).2.1
    have hf : Blocks.XengDescramble4Ant.readFire (Blocks.XengDescramble4Ant.familyReadConfig (fourConfig c))
        (Blocks.XengDescramble4Ant.readTrace (fourConfig c) (fourInputs c initial input) 25) = true := by
      rw [hi]
      cases demux <;> cases bram <;> decide
    have arm : Blocks.XengDescramble4Ant.readArmed (fourConfig c) (fourInputs c initial input) 25 = true := by
      rw [hi]
      apply XengDescrambleGate.after_start _ _ 24 0
      all_goals cases demux <;> cases bram <;> decide +kernel
    simpa only [execute, Output.valid, correlation, if_pos hfour, correlationValid,
      Blocks.XengDescramble4Ant.execute] using hv.trans (Bool.and_eq_true_iff.mpr ⟨hf, arm⟩)
  · change outputWriter (execute c initial input (25 + 2)) = _
    rw [four_output_writer_history c hfour, hi]
    cases demux <;> cases bram <;> decide

/-- Observe the physical signed components and the originating input clock
together, preserving unreadable and unwritten samples. -/
def fourWriterNumerators {c : Config} : CorrelationOutput c →
    Option (Option Blocks.XengDescramble4Ant.Writer × List Int)
  | .inl out => out.accOut.map (fun s => (s.writer, List.ofFn (fun k => (s.lanes k).toInt)))
  | .inr _ => none

open Blocks.XengDescramble4Ant in
theorem four_full_engine_nonzero_witness (bram : Bool) :
    let c := productiveConfig .one bram
    let out := execute c (zeroStartup c) (productiveInput .one bram) 43
    out.valid = true ∧ fourWriterNumerators out.acc =
      some (some ⟨29, false⟩, [4, 0, 4, 0, 4, 0, 4, 0]) := by
  let c := productiveConfig .one bram
  let input := productiveInput .one bram
  let i := specifiedFourInputs c (zeroStartup c) input
  have observation := (family_contract c (productive_configuration_legal .one bram)
    (zeroStartup c) input).fourOutputs (show antennas c = 4 from rfl) 43
  have controls : readable (fourConfig c) i 41 = true ∧
      (readTrace (fourConfig c) i 41).address = 0 ∧
      lastWrite (fourConfig c) i 0 41 = some 31 ∧
      readFire (familyReadConfig (fourConfig c)) (readTrace (fourConfig c) i 41) = true ∧
      Blocks.XengDescramble4Ant.lastTriangle (writeTrace (fourConfig c) i 31) = false := by
    cases bram <;> decide
  obtain ⟨hr, ha, hw, hv, ht⟩ := controls
  have sample : (Descrambler.fourSpec (fourConfig c) i 43).accOut =
      some (sampleCell (fourConfig c) (tracedCell (fourConfig c) i 31) 0) := by
    change (if readable (fourConfig c) i 41 then some (sampleCell _ (memorySpec _
      (sourceInitialMemory _) i ((readTrace (fourConfig c) i 41).address / (fourConfig c).demux.factor) 41)
      (readTrace (fourConfig c) i 41).address) else none) = _
    simp only [hr, ↓reduceIte, ha, Nat.zero_div, memorySpec, hw]
  have bus : (specifiedFinalTap c (zeroStartup c) input 29).acc = 0x2008020080 := by
    cases bram <;> decide
  have ho : alignedOrigin 31 = some 29 := rfl
  have hp : alignedInput (fourConfig c) i 31 = (i 29).acc := rfl
  change (execute c (zeroStartup c) input 43).valid = true ∧ _
  rw [Output.valid, observation]
  have arm : readArmed (fourConfig c) i 41 = true := by
    apply XengDescrambleGate.after_start _ _ 24 16
    all_goals cases bram <;> decide +kernel
  refine ⟨Bool.and_eq_true_iff.mpr ⟨hv, arm⟩, ?_⟩
  change ((Descrambler.fourSpec (fourConfig c) i 43).accOut.map
    (fun s => (s.writer, List.ofFn (fun k => (s.lanes k).toInt)))) = _
  simp only [sample, Option.map_some, sampleCell, tracedCell, ht, ho, hp]
  simp only [i, specifiedFourInputs, fourInput, bus] <;> cases bram <;> decide +kernel

/-- The general branch witnesses cover a non-power even antenna count, an odd
antenna count, and a power-of-two antenna count, in every demux and delay mode.
Short frames exercise the primitive domain independently of mask admission. -/
def generalProductiveConfig (ants : Nat) (demux : Blocks.XengDescramble4Ant.Demux)
    (bram : Bool) : Config :=
  ⟨ants, 1, 6, 1, 1, 2, if bram then 1 else 0, [1], demux, by decide, by decide⟩

def generalProductiveInput (ants : Nat) (demux : Blocks.XengDescramble4Ant.Demux)
    (bram : Bool) (t : Nat) : Input (generalProductiveConfig ants demux bram) :=
  ⟨5, t == 0, true, SampleAndHold.bit false⟩

def generalProductiveBase (ants : Nat) : Nat :=
  if ants = 6 then 42 else if ants = 7 then 47 else 52

def generalProductiveWritten (ants : Nat) : Nat := if ants = 8 then 21 else 19

def outputGeneralOrigin {c : Config} (out : Output c) :
    Option CasperLean.Blocks.XengDescramble.Circuit.Origin :=
  match out.acc with
  | .inl _ => none
  | .inr general =>
    match general.acc with
    | .defined cell => some cell.origin
    | .collision _ _ => none
    | .outOfRange _ => none

theorem general_productive_configuration_legal (ants : Nat)
    (hants : ants = 6 ∨ ants = 7 ∨ ants = 8)
    (demux : Blocks.XengDescramble4Ant.Demux) (bram : Bool) :
    Legal (generalProductiveConfig ants demux bram) := by
  rcases hants with rfl | rfl | rfl
  all_goals cases demux <;> cases bram <;> decide

/-- All service guards are established from the raw parent input history.
Retention includes the read clock itself, excluding both overwrite and
same-clock read/write collision. The finite quantifier ranges over clocks,
not over a pre-assumed desired output trace. -/
theorem general_productive_controls (ants : Nat)
    (hants : ants = 6 ∨ ants = 7 ∨ ants = 8)
    (demux : Blocks.XengDescramble4Ant.Demux) (bram : Bool) :
    let c := generalProductiveConfig ants demux bram
    let input := generalInputs c (zeroStartup c) (generalProductiveInput ants demux bram)
    CasperLean.Blocks.XengDescramble.gap (generalConfig c) = 0 ∧
    CasperLean.Blocks.XengDescramble.Circuit.starts (generalConfig c) input
      (generalProductiveBase ants) = true ∧
    CasperLean.Blocks.XengDescramble.Circuit.hits (generalConfig c)
      (CasperLean.Blocks.XengDescramble.Circuit.requests (generalConfig c) input
        (generalProductiveWritten ants)) 0 = true ∧
    (CasperLean.Blocks.XengDescramble.Circuit.requests (generalConfig c) input
      (generalProductiveWritten ants)).address = 0 ∧
    (CasperLean.Blocks.XengDescramble.Circuit.requests (generalConfig c) input
      (generalProductiveWritten ants)).conjugated = false ∧
    ∀ j : Fin (generalProductiveBase ants - generalProductiveWritten ants + 1),
      CasperLean.Blocks.XengDescramble.Circuit.hits (generalConfig c)
        (CasperLean.Blocks.XengDescramble.Circuit.requests (generalConfig c) input
          (generalProductiveWritten ants + 1 + j.val)) 0 = false := by
  dsimp only
  rw [general_input_history _ (general_productive_configuration_legal ants hants demux bram)]
  rcases hants with rfl | rfl | rfl
  all_goals cases demux <;> cases bram <;> decide

/-- A valid, defined public result with the named original input event is
produced in each general-branch witness class. N=7 retains the accepted odd
overwrite defect elsewhere; this theorem identifies one actually retained
event and does not strengthen that child's general no-loss boundary. -/
theorem general_full_engine_productive_witness (ants : Nat)
    (hants : ants = 6 ∨ ants = 7 ∨ ants = 8)
    (demux : Blocks.XengDescramble4Ant.Demux) (bram : Bool) :
    let c := generalProductiveConfig ants demux bram
    let input := generalProductiveInput ants demux bram
    (execute c (zeroStartup c) input (generalProductiveBase ants + 2)).valid = true ∧
    outputGeneralOrigin (execute c (zeroStartup c) input (generalProductiveBase ants + 2)) =
      some (.written (generalProductiveWritten ants) (some (generalProductiveWritten ants - 2))
        0 0 false) := by
  let c := generalProductiveConfig ants demux bram
  let initial := zeroStartup c
  let input := generalProductiveInput ants demux bram
  let base := generalProductiveBase ants
  let written := generalProductiveWritten ants
  have hc : Legal c := general_productive_configuration_legal ants hants demux bram
  have hb : 2 ≤ written ∧ written ≤ base ∧ antennas c ≠ 4 ∧
      0 < CasperLean.Blocks.XengDescramble.readWords (generalConfig c) := by
    rcases hants with rfl | rfl | rfl
    all_goals cases demux <;> cases bram <;> decide
  obtain ⟨hgap, hstart, hwrite, haddress, hconjugate, hretain⟩ :=
    general_productive_controls ants hants demux bram
  have htime : written + 1 + (base - written) = base + 1 +
      (0 * (CasperLean.Blocks.XengDescramble.gap (generalConfig c) + 1) +
        CasperLean.Blocks.XengDescramble.gap (generalConfig c)) := by
    rw [hgap]
    omega
  have hquiet : ∀ j, j < 0 * (CasperLean.Blocks.XengDescramble.gap (generalConfig c) + 1) +
      CasperLean.Blocks.XengDescramble.gap (generalConfig c) →
      CasperLean.Blocks.XengDescramble.Circuit.starts (generalConfig c)
        (generalInputs c initial input) (base + 1 + j) = false := by
    intro j hj
    rw [hgap] at hj
    omega
  have hretained : ∀ j, j ≤ base - written →
      CasperLean.Blocks.XengDescramble.Circuit.hits (generalConfig c)
        (CasperLean.Blocks.XengDescramble.Circuit.requests (generalConfig c)
          (generalInputs c initial input) (written + 1 + j)) 0 = false := by
    intro j hj
    exact hretain ⟨j, by omega⟩
  have arm : CasperLean.Blocks.XengDescramble.Circuit.readArmed (generalConfig c)
      (generalInputs c initial input) (base+1) = true := by
    rw [general_input_history _ hc]
    rcases hants with rfl | rfl | rfl
    all_goals cases demux <;> cases bram <;> decide
  have hp := general_public_event_delivery c hc hb.2.2.1 initial input base 0 written (base - written)
    hb.2.2.2 hstart arm hquiet htime hwrite hretained
  have he : written + 1 + (base - written) + 1 = base + 2 := by omega
  rw [he] at hp
  refine ⟨hp.1, ?_⟩
  have hd : (CasperLean.Blocks.XengDescramble.Circuit.run (generalConfig c)
      (generalInputs c initial input) (base + 2)).output.acc = .defined
      (CasperLean.Blocks.XengDescramble.Circuit.storedCell (generalConfig c) written
        (CasperLean.Blocks.XengDescramble.Circuit.requests (generalConfig c)
          (generalInputs c initial input) written) 0) := by
    simpa only [execute, correlation, if_neg hb.2.2.1] using hp.2
  have htag := (CasperLean.Blocks.XengDescramble.Circuit.request_input_identity (generalConfig c)
    (generalInputs c initial input) (written - 2)).1
  rw [show written - 2 + 2 = written by omega] at htag
  have haddress' : (CasperLean.Blocks.XengDescramble.Circuit.requests (generalConfig c)
      (generalInputs c initial input) written).address = 0 := haddress
  have hconjugate' : (CasperLean.Blocks.XengDescramble.Circuit.requests (generalConfig c)
      (generalInputs c initial input) written).conjugated = false := hconjugate
  change outputGeneralOrigin (execute c initial input (base + 2)) = _
  simp only [outputGeneralOrigin, execute, correlation, if_neg hb.2.2.1, hd,
    CasperLean.Blocks.XengDescramble.Circuit.storedCell,
    CasperLean.Blocks.XengDescramble.Circuit.chunk, Nat.zero_mod, htag, haddress', hconjugate']
  rfl

/-- Paced four-antenna read service: the positive-gap branch, in both tap
delay implementations, with one sync pulse and a continuous input window. -/
def pacedFourConfig (bram : Bool) : Config :=
  ⟨4, 1, 6, 1, 1, 2, if bram then 1 else 0, [1], .one, by decide, by decide⟩

def pacedFourInput (bram : Bool) (t : Nat) : Input (pacedFourConfig bram) :=
  ⟨5, t == 0, true, SampleAndHold.bit false⟩

theorem paced_four_productive_witness (bram : Bool) :
    let c := pacedFourConfig bram
    Legal c ∧ (fourConfig c).shipDelay = 1 ∧
    (execute c (zeroStartup c) (pacedFourInput bram) 34).valid = true ∧
    outputWriter (execute c (zeroStartup c) (pacedFourInput bram) 34) = some ⟨15, false⟩ := by
  let c := pacedFourConfig bram
  let initial := zeroStartup c
  let input := pacedFourInput bram
  have hc : Legal c := by cases bram <;> decide
  have hfour : antennas c = 4 := rfl
  have hi : fourInputs c initial input = specifiedFourInputs c initial input :=
    four_input_history c hc initial input
  have hdelay : (fourConfig c).shipDelay = 1 := by cases bram <;> decide
  refine ⟨hc, hdelay, ?_, ?_⟩
  · change (execute c initial input (32 + 2)).valid = true
    have hs : Blocks.XengDescramble4Ant.startTrace (fourConfig c)
        (fourInputs c initial input) 30 = true ∧
        Blocks.XengDescramble4Ant.startTrace (fourConfig c)
          (fourInputs c initial input) 31 = false := by
      rw [hi]
      cases bram <;> decide
    have hquiet : ∀ r, 30 < r → r < 30 + 1 +
        (0 * Blocks.XengDescramble4Ant.readPeriod (fourConfig c) + (fourConfig c).shipDelay) →
        Blocks.XengDescramble4Ant.startTrace (fourConfig c) (fourInputs c initial input) r = false := by
      intro r hl hr
      rw [hdelay] at hr
      have he : r = 31 := by omega
      subst r
      exact hs.2
    have arm : Blocks.XengDescramble4Ant.readArmed (fourConfig c) (fourInputs c initial input) 31 = true := by
      rw [hi]
      apply XengDescrambleGate.after_start _ _ 30 0
      all_goals cases bram <;> decide +kernel
    have hp := four_public_delivery c hfour initial input 30 0
      (Blocks.XengDescramble4Ant.read_word_count_positive (fourConfig c)) hs.1 arm hquiet
    simpa only [Nat.zero_mul, Nat.zero_add, hdelay] using hp.2
  · change outputWriter (execute c initial input (32 + 2)) = _
    rw [four_output_writer_history c hfour, hi]
    cases bram <;> decide

/-- A positive-gap general-branch configuration, including its non-power
antenna count. Neither the positive gap nor the BRAM selection is assumed to
produce output: the concrete input history and retained event are checked. -/
def pacedGeneralConfig (bram : Bool) : Config :=
  ⟨6, 1, 8, 1, 1, 2, if bram then 1 else 0, [1], .one, by decide, by decide⟩

def pacedGeneralInput (bram : Bool) (t : Nat) : Input (pacedGeneralConfig bram) :=
  ⟨5, t == 0, true, SampleAndHold.bit false⟩

theorem paced_general_productive_witness (bram : Bool) :
    let c := pacedGeneralConfig bram
    Legal c ∧ CasperLean.Blocks.XengDescramble.gap (generalConfig c) = 1 ∧
    (execute c (zeroStartup c) (pacedGeneralInput bram) 55).valid = true ∧
    outputGeneralOrigin (execute c (zeroStartup c) (pacedGeneralInput bram) 55) =
      some (.written 21 (some 19) 0 0 false) := by
  let c := pacedGeneralConfig bram
  let initial := zeroStartup c
  let input := pacedGeneralInput bram
  have hc : Legal c := by cases bram <;> decide
  have hgeneral : antennas c ≠ 4 := by cases bram <;> decide
  have hi : generalInputs c initial input = specifiedGeneralInputs c initial input :=
    general_input_history c hc initial input
  have hcontrols : CasperLean.Blocks.XengDescramble.gap (generalConfig c) = 1 ∧
      CasperLean.Blocks.XengDescramble.Circuit.starts (generalConfig c)
        (generalInputs c initial input) 52 = true ∧
      CasperLean.Blocks.XengDescramble.Circuit.starts (generalConfig c)
        (generalInputs c initial input) 53 = false ∧
      CasperLean.Blocks.XengDescramble.Circuit.hits (generalConfig c)
        (CasperLean.Blocks.XengDescramble.Circuit.requests (generalConfig c)
          (generalInputs c initial input) 21) 0 = true ∧
      (CasperLean.Blocks.XengDescramble.Circuit.requests (generalConfig c)
        (generalInputs c initial input) 21).address = 0 ∧
      (CasperLean.Blocks.XengDescramble.Circuit.requests (generalConfig c)
        (generalInputs c initial input) 21).conjugated = false ∧
      ∀ j : Fin 33, CasperLean.Blocks.XengDescramble.Circuit.hits (generalConfig c)
        (CasperLean.Blocks.XengDescramble.Circuit.requests (generalConfig c)
          (generalInputs c initial input) (22 + j.val)) 0 = false := by
    rw [hi]
    cases bram <;> decide
  obtain ⟨hgap, hstart, hquietClock, hwrite, haddress, hconjugate, hretain⟩ := hcontrols
  have hword : 0 < CasperLean.Blocks.XengDescramble.readWords (generalConfig c) := by
    cases bram <;> decide
  have hquiet : ∀ j, j < 0 * (CasperLean.Blocks.XengDescramble.gap (generalConfig c) + 1) +
      CasperLean.Blocks.XengDescramble.gap (generalConfig c) →
      CasperLean.Blocks.XengDescramble.Circuit.starts (generalConfig c)
        (generalInputs c initial input) (52 + 1 + j) = false := by
    intro j hj
    rw [hgap] at hj
    have hz : j = 0 := by omega
    subst j
    exact hquietClock
  have htime : 21 + 1 + 32 = 52 + 1 +
      (0 * (CasperLean.Blocks.XengDescramble.gap (generalConfig c) + 1) +
        CasperLean.Blocks.XengDescramble.gap (generalConfig c)) := by
    rw [hgap]
  have hretained : ∀ j, j ≤ 32 →
      CasperLean.Blocks.XengDescramble.Circuit.hits (generalConfig c)
        (CasperLean.Blocks.XengDescramble.Circuit.requests (generalConfig c)
          (generalInputs c initial input) (21 + 1 + j)) 0 = false := by
    intro j hj
    exact hretain ⟨j, by omega⟩
  have arm : CasperLean.Blocks.XengDescramble.Circuit.readArmed (generalConfig c)
      (generalInputs c initial input) 53 = true := by
    rw [hi]
    cases bram <;> decide +kernel
  have hp := general_public_event_delivery c hc hgeneral initial input 52 0 21 32
    hword hstart arm hquiet htime hwrite hretained
  refine ⟨hc, hgap, hp.1, ?_⟩
  have hd : (CasperLean.Blocks.XengDescramble.Circuit.run (generalConfig c)
      (generalInputs c initial input) 55).output.acc = .defined
      (CasperLean.Blocks.XengDescramble.Circuit.storedCell (generalConfig c) 21
        (CasperLean.Blocks.XengDescramble.Circuit.requests (generalConfig c)
          (generalInputs c initial input) 21) 0) := by
    simpa only [execute, correlation, if_neg hgeneral] using hp.2
  have htag : (CasperLean.Blocks.XengDescramble.Circuit.requests (generalConfig c)
      (generalInputs c initial input) 21).data.inputClock = some 19 :=
    (CasperLean.Blocks.XengDescramble.Circuit.request_input_identity (generalConfig c)
      (generalInputs c initial input) 19).1
  change outputGeneralOrigin (execute c initial input 55) = _
  simp only [outputGeneralOrigin, execute, correlation, if_neg hgeneral, hd,
    CasperLean.Blocks.XengDescramble.Circuit.storedCell,
    CasperLean.Blocks.XengDescramble.Circuit.chunk, Nat.zero_mod, htag, haddress, hconjugate]

/-- A defined general RAM observation binds the physical word and write tag. -/
def generalOriginWord {c : Config} : CorrelationOutput c →
    Option (CasperLean.Blocks.XengDescramble.Circuit.Origin × Nat)
  | .inl _ => none
  | .inr out =>
    match out.acc with
    | .defined cell => some (cell.origin, cell.bits.toNat)
    | _ => none

set_option maxHeartbeats 800000 in
open CasperLean.Blocks.XengDescramble in
theorem general_full_engine_nonzero_witness (bram : Bool) :
    let c := pacedGeneralConfig bram
    let out := execute c (zeroStartup c) (pacedGeneralInput bram) 77
    out.valid = true ∧ generalOriginWord out.acc =
      some (.written 51 (some 49) 11 0 false, 0x0800080008000800) := by
  let c := pacedGeneralConfig bram
  let input := pacedGeneralInput bram
  let i := specifiedGeneralInputs c (zeroStartup c) input
  have hc : Legal c := by cases bram <;> decide
  have hg : antennas c ≠ 4 := by cases bram <;> decide
  have hi : generalInputs c (zeroStartup c) input = i :=
    general_input_history c hc (zeroStartup c) input
  have controls : (Circuit.readTrace (generalConfig c) i 76).element = 11 ∧
      Circuit.hits (generalConfig c) (Circuit.requests (generalConfig c) i 76) 11 = false ∧
      Circuit.hits (generalConfig c) (Circuit.requests (generalConfig c) i 51) 11 = true ∧
      (Circuit.requests (generalConfig c) i 51).address = 11 ∧
      (Circuit.requests (generalConfig c) i 51).conjugated = false := by
    cases bram <;> decide +kernel
  obtain ⟨ha, hread, hw, haddr, ht⟩ := controls
  have last : Circuit.lastWrite (generalConfig c) i 76 11 = some 51 := by
    cases bram <;> decide +kernel
  have data : (Circuit.run (generalConfig c) i 77).output.acc =
      .defined (Circuit.storedCell (generalConfig c) 51 (Circuit.requests (generalConfig c) i 51) 11) := by
    simpa only [ha, hread, Bool.false_eq_true, ↓reduceIte, Circuit.expectedCell, last] using
      output_value_history (generalConfig c) (general_legal c hc hg) i 76
  have hv := (Circuit.output_contract (generalConfig c) i 76).valid
  have fire : (decide (gap (generalConfig c) ≤ (Circuit.readTrace (generalConfig c) i 76).delay) &&
      !(Circuit.readTrace (generalConfig c) i 76).done && Circuit.readArmed (generalConfig c) i 76) = true := by cases bram <;> decide +kernel
  have bus : (specifiedFinalTap c (zeroStartup c) input 49).acc = 0x200200200200 := by
    cases bram <;> decide
  have tag : (Circuit.requests (generalConfig c) i 51).data.inputClock = some 49 ∧
      (Circuit.requests (generalConfig c) i 51).data.payload = (i 49).acc :=
    Circuit.request_input_identity (generalConfig c) i 49
  change (execute c (zeroStartup c) input 77).valid = true ∧
    generalOriginWord (execute c (zeroStartup c) input 77).acc = _
  simp only [Output.valid, execute, correlation, if_neg hg, correlationValid, hi]
  refine ⟨hv.trans fire, ?_⟩
  simp only [generalOriginWord, data, Circuit.storedCell, tag.1, tag.2, haddr, ht]
  simp only [i, specifiedGeneralInputs, generalInput, bus] <;> cases bram <;> decide +kernel

/-- Both nonzero execution traces use configurations the new initializer
actually draws. Most of the old short-frame, high-demux cases are suitable
only for exercising the underlying primitive equations. -/
theorem productive_parent_draws (bram : Bool) :
    DrawLegal (productiveConfig .one bram) ∧ DrawLegal (pacedFourConfig bram) ∧
    DrawLegal (pacedGeneralConfig bram) := by
  cases bram <;> decide +kernel

theorem resolved_sync_delays (r : RawConfig) (c : Config) (h : resolve r = .resolved c) :
    0 ≤ (c.addLatency : Int) + c.multLatency - 1 ∧
    (c.addLatency : Int) + c.multLatency - 1 =
      (DualPolCmac.latency (AutoTap.childConfig (autoConfig c)) - 1 : Nat) ∧
    ∀ j : Fin (baselineCount c), (c.addLatency : Int) + c.multLatency - 1 =
      (DualPolCmac.latency (CasperLean.BaselineTap.childConfig (baselineConfig c j.val)) - 1 : Nat) := by
  have hl := resolved_is_legal r c h
  obtain ⟨_, hp, he⟩ := AutoTap.cmac_sync_delay_nonnegative _ (auto_legal c hl)
  exact ⟨hp, he, fun j => (CasperLean.BaselineTap.child_sync_delay_nonnegative _
    (baseline_legal c hl j)).2⟩

theorem four_period (c : Config) (h : antennas c = 4) :
    wordPeriod c = Blocks.XengDescramble4Ant.readPeriod (fourConfig c) := by
  have ha : 0 < (generalConfig c).antennas := by change 0 < antennas c; omega
  change CasperLean.Blocks.XengDescramble.Parent.period (generalConfig c) = _
  rw [CasperLean.Blocks.XengDescramble.Parent.period_eq _ ha]
  simp only [CasperLean.Blocks.XengDescramble.gap, CasperLean.Blocks.XengDescramble.taps,
    generalConfig, h]
  rfl

/-- Independently modeled child-side and caller-side checks agree, including
the special four-antenna pivot and the strict boundaries of the RAM lifetime. -/
theorem schedule_iff_child_preflight (c : Config) :
    ScheduleFits c ↔ CasperLean.Blocks.XengDescramble.Parent.preflight (generalConfig c) = none := by
  have ha : 0 < (generalConfig c).antennas := by
    change 0 < antennas c
    have := antenna_lower_bound c
    omega
  have entries : CasperLean.Blocks.XengDescramble.elements (generalConfig c) = elements c := by
    have h : antennas c * (antennas c + 1) = antennas c * (antennas c - 1) + antennas c * 2 := by
      rw [← Nat.mul_add]
      congr 1
      have := antenna_lower_bound c
      omega
    simp only [CasperLean.Blocks.XengDescramble.elements, generalConfig, elements, h]
    omega
  have tri : CasperLean.Blocks.XengDescramble.Parent.upper (generalConfig c) = lastTriangle c := by
    funext s
    change decide (s % tapCount c < tapCount c - 1 - s / tapCount c) = _
    apply Bool.eq_iff_iff.mpr
    simp only [lastTriangle, decide_eq_true_eq]
    omega
  have lower : CasperLean.Blocks.XengDescramble.Parent.lowerWrites (generalConfig c) = lowerWrites c := by
    rw [CasperLean.Blocks.XengDescramble.Parent.lowerWrites, tri]
    rfl
  have writes : CasperLean.Blocks.XengDescramble.Parent.writes (generalConfig c) = writeClocks c := by
    rw [CasperLean.Blocks.XengDescramble.Parent.writes, lower, CasperLean.Blocks.XengDescramble.Parent.upperWrites, tri]
    simp only [writeClocks, upperWrites, decide_not]
    rfl
  rw [CasperLean.Blocks.XengDescramble.Parent.preflight_iff _ ha, CasperLean.Blocks.XengDescramble.Parent.Safe, ← CasperLean.Blocks.XengDescramble.Parent.period_eq _ ha, lower, writes,
    CasperLean.Blocks.XengDescramble.readWords, entries]
  change ScheduleFits c ↔ tapCount c * c.demux.factor ≤ c.accLen ∧ readClocks c ≤ frameLength c ∧
    4 * (lowerWrites c).length = pivotQuarters c ∧ (writeClocks c).length = elements c ∧
    ∀ j < elements c, ∃ w, (writeClocks c)[j]? = some w ∧
      w < firstRead c j ∧ lastRead c j < w + frameLength c
  simp only [ScheduleFits, writeCountsFit, readsInLifetime, List.all_eq_true, decide_eq_true_eq]
  have len : (writeClocks c).length = (lowerWrites c).length + (upperWrites c).length := by
    rw [writeClocks, List.length_append, List.length_map]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨cap, ⟨lo, hi⟩, safe⟩
    refine ⟨cap, lo, by omega, ?_⟩
    intro j hj
    have hw := List.getElem?_eq_getElem (show j < (writeClocks c).length by omega)
    exact ⟨_, hw, safe (_, j) (List.mem_zipIdx_iff_getElem?.mpr hw)⟩
  · rintro ⟨cap, lo, eq, safe⟩
    refine ⟨cap, ⟨lo, by omega⟩, ?_⟩
    rintro ⟨w,j⟩ hj
    have hw : (writeClocks c)[j]? = some w := List.mem_zipIdx_iff_getElem?.mp hj
    obtain ⟨w', hw', h⟩ := safe j (by rw [← eq]; exact (List.getElem?_eq_some_iff.mp hw).choose)
    rw [hw] at hw'
    cases hw'
    exact h

end Casper.Xeng
