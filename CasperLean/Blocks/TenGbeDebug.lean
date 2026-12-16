import Std.Tactic

/-!
Source-shaped debug-counter circuits for `xps_library/IO/ten_gbe`.

The numeric machine and the independent event-identity history use different
representations. The history records the surviving clock indices in reverse
chronological order, so equal data values cannot conceal event duplication.
All counter results quantify over every finite prefix of an arbitrary infinite
input history. The model uses zero-initialized unsigned free-running primitives
with reset priority; binding those primitives to System Generator is external.

The parent initializer explicitly selects reset delay 1 for packet counters,
reset delay 2 for other counters, AND delay 1 before direct enable,
counter-output delay 2, and software-register io_delay 1. The regenerated
software-register Convert latency is not set by swreg_init, so it is a resolved
parameter. `none` marks the unobserved delay-fill prefix, not a hardware voltage.
-/
namespace Casper.Blocks.TenGbe

inductive CounterKind where
  | txPackets | txErrors | txOverflow | txFull | txValid
  | rxPackets | rxErrors | rxOverflow | rxBad | rxValid | rxEof
  deriving DecidableEq

def counterKinds : List CounterKind :=
  [.txPackets, .txErrors, .txOverflow, .txFull, .txValid,
   .rxPackets, .rxErrors, .rxOverflow, .rxBad, .rxValid, .rxEof]

theorem counterKinds_complete (k : CounterKind) : k ∈ counterKinds := by
  cases k <;> decide

structure DebugInput where
  debugReset : Bool := false
  txValid : Bool := false
  txEof : Bool := false
  txOverflow : Bool := false
  txAlmostFull : Bool := false
  rxValid : Bool := false
  rxEof : Bool := false
  rxOverflow : Bool := false
  rxBad : Bool := false
  rxAck : Bool := false

structure DebugConfig where
  width : Nat
  txFrameLength : Nat
  rxFrameLength : Nat
  convertLatency : Nat
  enabled : CounterKind → Bool

def counterModulus (width : Nat) : Nat := 2 ^ width

theorem counterModulus_pos (width : Nat) : 0 < counterModulus width := by
  induction width with
  | zero => decide
  | succ width ih =>
    simp only [counterModulus, Nat.pow_succ, Nat.mul_two] at *
    omega

theorem counterModulus_mono {a b : Nat} (h : a ≤ b) :
    counterModulus a ≤ counterModulus b := by
  induction b generalizing a with
  | zero =>
    have ha : a = 0 := by omega
    subst a
    exact Nat.le_refl _
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst a
      exact Nat.le_refl _
    · have hab : a ≤ b := by omega
      have hmono := ih hab
      have hpositive := counterModulus_pos b
      simp only [counterModulus, Nat.pow_succ, Nat.mul_two] at *
      omega

theorem counterModulus_at_least_two {width : Nat} (h : 0 < width) :
    2 ≤ counterModulus width := by
  have hmono := counterModulus_mono (a := 1) (b := width) (by omega)
  simpa [counterModulus] using hmono

/-- One resolved unsigned counter clock: reset dominates enable. -/
def counterTick (width state : Nat) (reset enable : Bool) : Nat :=
  if reset then 0 else if enable then (state + 1) % counterModulus width else state

def counterRun (width : Nat) (reset enable : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => counterTick width (counterRun width reset enable n) (reset n) (enable n)

/-- Independent specification: retain actual enabled cycle identities since reset. -/
def eventIds (reset enable : Nat → Bool) : Nat → List Nat
  | 0 => []
  | n + 1 =>
    if reset n then []
    else if enable n then n :: eventIds reset enable n
    else eventIds reset enable n

theorem counterRun_eq_eventIds (width : Nat) (reset enable : Nat → Bool) (n : Nat) :
    counterRun width reset enable n =
      (eventIds reset enable n).length % counterModulus width := by
  induction n with
  | zero => simp [counterRun, eventIds]
  | succ n ih =>
    cases hr : reset n <;> cases he : enable n <;>
      simp [counterRun, counterTick, eventIds, hr, he, ih, Nat.add_mod]

theorem counterRun_bound (width : Nat) (reset enable : Nat → Bool) (n : Nat) :
    counterRun width reset enable n < counterModulus width := by
  rw [counterRun_eq_eventIds]
  exact Nat.mod_lt _ (counterModulus_pos width)

theorem eventIds_mem (reset enable : Nat → Bool) (n t : Nat) :
    t ∈ eventIds reset enable n ↔
      t < n ∧ enable t = true ∧
      ∀ s, t ≤ s → s < n → reset s = false := by
  induction n with
  | zero => simp [eventIds]
  | succ n ih =>
    cases hr : reset n with
    | true =>
      simp only [eventIds, hr, ite_true, List.not_mem_nil, false_iff]
      intro h
      have hlast := h.2.2 n (by omega) (by omega)
      simp [hr] at hlast
    | false =>
      cases he : enable n with
      | false =>
        simp only [eventIds, hr, he, Bool.false_eq_true, ite_false]
        rw [ih]
        constructor
        · intro h
          refine ⟨by omega, h.2.1, ?_⟩
          intro s hts hsn
          by_cases hs : s < n
          · exact h.2.2 s hts hs
          · have hs' : s = n := by omega
            simpa [hs'] using hr
        · intro h
          have hne : t ≠ n := by
            intro ht
            subst t
            simp [he] at h
          exact ⟨by omega, h.2.1, fun s hts hsn => h.2.2 s hts (by omega)⟩
      | true =>
        simp only [eventIds, hr, he, Bool.false_eq_true,
          ite_false, ite_true, List.mem_cons, ih]
        constructor
        · intro h
          rcases h with ht | h
          · subst t
            refine ⟨by omega, he, ?_⟩
            intro s hns hsn
            have hs : s = n := by omega
            simpa [hs] using hr
          · refine ⟨by omega, h.2.1, ?_⟩
            intro s hts hsn
            by_cases hs : s < n
            · exact h.2.2 s hts hs
            · have hs' : s = n := by omega
              simpa [hs'] using hr
        · intro h
          by_cases ht : t = n
          · exact Or.inl ht
          · exact Or.inr ⟨by omega, h.2.1, fun s hts hsn => h.2.2 s hts (by omega)⟩

theorem eventIds_no_duplicates (reset enable : Nat → Bool) (n : Nat) :
    (eventIds reset enable n).Nodup := by
  induction n with
  | zero => simp [eventIds]
  | succ n ih =>
    cases hr : reset n <;> cases he : enable n <;>
      simp only [eventIds, hr, he, Bool.false_eq_true, ite_false, ite_true]
    · exact ih
    · apply List.nodup_cons.mpr
      refine ⟨?_, ih⟩
      intro hm
      have hlt := ((eventIds_mem reset enable n n).mp hm).1
      omega
    · simp
    · simp

theorem eventIds_ordered (reset enable : Nat → Bool) (n : Nat) :
    (eventIds reset enable n).Pairwise (fun a b => b < a) := by
  induction n with
  | zero => simp [eventIds]
  | succ n ih =>
    cases hr : reset n <;> cases he : enable n <;>
      simp only [eventIds, hr, he, Bool.false_eq_true, ite_false, ite_true]
    · exact ih
    · apply List.pairwise_cons.mpr
      exact ⟨fun t ht => ((eventIds_mem reset enable n t).mp ht).1, ih⟩
    · simp
    · simp

theorem counter_reset_priority (width : Nat) (reset enable : Nat → Bool) (n : Nat)
    (h : reset n = true) : counterRun width reset enable (n + 1) = 0 := by
  simp [counterRun, counterTick, h]

theorem counter_hold (width : Nat) (reset enable : Nat → Bool) (n : Nat)
    (hr : reset n = false) (he : enable n = false) :
    counterRun width reset enable (n + 1) = counterRun width reset enable n := by
  simp [counterRun, counterTick, hr, he]

theorem counter_increment (width : Nat) (reset enable : Nat → Bool) (n : Nat)
    (hr : reset n = false) (he : enable n = true) :
    counterRun width reset enable (n + 1) =
      (counterRun width reset enable n + 1) % counterModulus width := by
  simp [counterRun, counterTick, hr, he]

theorem counter_wrap (width : Nat) (reset enable : Nat → Bool) (n : Nat)
    (hr : reset n = false) (he : enable n = true)
    (hc : counterRun width reset enable n = counterModulus width - 1) :
    counterRun width reset enable (n + 1) = 0 := by
  rw [counter_increment width reset enable n hr he, hc]
  have hp := counterModulus_pos width
  have hsum : counterModulus width - 1 + 1 = counterModulus width := by omega
  simp [hsum]

theorem counter_progress_without_wrap (width : Nat) (reset enable : Nat → Bool) (n : Nat)
    (hr : reset n = false) (he : enable n = true)
    (hroom : counterRun width reset enable n + 1 < counterModulus width) :
    counterRun width reset enable n < counterRun width reset enable (n + 1) := by
  rw [counter_increment width reset enable n hr he, Nat.mod_eq_of_lt hroom]
  omega

theorem event_retained_on_service (reset enable : Nat → Bool) (n : Nat)
    (hr : reset n = false) (he : enable n = true) :
    n ∈ eventIds reset enable (n + 1) := by
  simp [eventIds, hr, he]

theorem counter_all_enabled (width : Nat) (reset enable : Nat → Bool) (n : Nat)
    (h : ∀ t, t < n → reset t = false ∧ enable t = true) :
    counterRun width reset enable n = n % counterModulus width := by
  induction n with
  | zero => simp [counterRun]
  | succ n ih =>
    have hn := h n (by omega)
    have hp := ih (fun t ht => h t (by omega))
    simp [counterRun, counterTick, hn.1, hn.2, hp, Nat.add_mod]

theorem counter_prefix_agreement (width : Nat) (r e r' e' : Nat → Bool) (n : Nat)
    (h : ∀ t, t < n → r t = r' t ∧ e t = e' t) :
    counterRun width r e n = counterRun width r' e' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn := h n (by omega)
    simp only [counterRun, hn.1, hn.2, ih (fun t ht => h t (by omega))]

theorem counter_productive_witness (width : Nat) (hwidth : 0 < width) :
    counterRun width (fun _ => false) (fun _ => true) 1 = 1 := by
  have hm := counterModulus_at_least_two hwidth
  simp [counterRun, counterTick, Nat.mod_eq_of_lt (show 1 < counterModulus width by omega)]

/-- A source Delay primitive with a Boolean zero-initialized fill convention. -/
def delayedBool (latency : Nat) (f : Nat → Bool) (t : Nat) : Bool :=
  if latency ≤ t then f (t - latency) else false

def packetGate (valid eof : Nat → Bool) : Nat → Bool
  | 0 => false
  | t + 1 => valid t && eof t

/-- Historical one-cycle history helper retained for downstream compatibility.
It is not connected to the repaired packet enable. -/
def packetPrevious (valid eof : Nat → Bool) : Nat → Bool
  | 0 => false
  | t + 1 => packetGate valid eof t

/-- The repaired source connects each delayed AND result directly to counter enable. -/
def packetEnable (valid eof : Nat → Bool) (t : Nat) : Bool :=
  packetGate valid eof t

/-- Independent event specification: every valid EOF at input k is selected at k+1. -/
def packetSelected (valid eof : Nat → Bool) : Nat → Bool
  | 0 => false
  | t + 1 => valid t && eof t

theorem packet_enable_contract (valid eof : Nat → Bool) (t : Nat) :
    packetEnable valid eof t = packetSelected valid eof t := by
  cases t <;> rfl

theorem packet_event_identity (valid eof : Nat → Bool) (k : Nat) :
    packetEnable valid eof (k + 1) = true ↔ valid k = true ∧ eof k = true := by
  simp [packetEnable, packetGate]

theorem packet_consecutive_eof_witness :
    packetEnable (fun _ => true) (fun _ => true) 0 = false ∧
    packetEnable (fun _ => true) (fun _ => true) 1 = true ∧
    packetEnable (fun _ => true) (fun _ => true) 2 = true := by decide

theorem packet_every_accepted_eof (valid eof : Nat → Bool) (k : Nat)
    (hv : valid k = true) (he : eof k = true) :
    packetEnable valid eof (k + 1) = true := by
  simp [packetEnable, packetGate, hv, he]

/-- The log retains each source clock separately, including adjacent EOF cycles. -/
theorem packet_retained_source_identity (valid eof reset : Nat → Bool) (n k : Nat) :
    k + 1 ∈ eventIds reset (packetEnable valid eof) n ↔
      k + 1 < n ∧ valid k = true ∧ eof k = true ∧
      ∀ s, k + 1 ≤ s → s < n → reset s = false := by
  simp only [eventIds_mem, packet_event_identity, and_assoc]

/-- RX service is the same-cycle conjunction of valid, EOF and Boolean gateway ACK. -/
def rxPacketEnable (valid eof ack : Nat → Bool) (t : Nat) : Bool :=
  packetEnable (fun k => valid k && ack k) eof t

theorem rx_packet_accepted_identity (valid eof ack : Nat → Bool) (k : Nat) :
    rxPacketEnable valid eof ack (k + 1) = true ↔
      valid k = true ∧ eof k = true ∧ ack k = true := by
  cases hv : valid k <;> cases he : eof k <;> cases ha : ack k <;>
    simp [rxPacketEnable, packetEnable, packetGate, hv, he, ha]

theorem rx_packet_rejected_without_ack (valid eof ack : Nat → Bool) (k : Nat)
    (ha : ack k = false) : rxPacketEnable valid eof ack (k + 1) = false := by
  simp [rxPacketEnable, packetEnable, packetGate, ha]

theorem rx_packet_retained_source_identity (valid eof ack reset : Nat → Bool) (n k : Nat) :
    k + 1 ∈ eventIds reset (rxPacketEnable valid eof ack) n ↔
      k + 1 < n ∧ valid k = true ∧ eof k = true ∧ ack k = true ∧
      ∀ s, k + 1 ≤ s → s < n → reset s = false := by
  simp only [eventIds_mem, rx_packet_accepted_identity, and_assoc]

theorem packet_productive_witness (width : Nat) (hwidth : 0 < width) :
    counterRun width (fun _ => false)
      (packetEnable (fun _ => true) (fun _ => true)) 2 = 1 := by
  have hm := counterModulus_at_least_two hwidth
  simp [counterRun, counterTick, packetEnable, packetGate,
    Nat.mod_eq_of_lt (show 1 < counterModulus width by omega)]

theorem consecutive_packets_count_twice :
    counterRun 8 (fun _ => false)
      (packetEnable (fun _ => true) (fun _ => true)) 3 = 2 := by decide

structure FrameInput where
  valid : Bool
  eof : Bool
  bad : Bool

/-- On positive lengths this is the integer form of ceil(log2(length))+1. -/
def sourceFrameWidth (length : Nat) : Nat :=
  if length ≤ 1 then 1 else Nat.log2 (length - 1) + 2

theorem sourceFrameWidth_one : sourceFrameWidth 1 = 1 := by decide

theorem sourceFrameWidth_644 : sourceFrameWidth 644 = 11 := by decide

theorem sourceFrameWidth_pos (length : Nat) : 0 < sourceFrameWidth length := by
  unfold sourceFrameWidth
  split <;> omega

/-- Integer logarithm bounds proved from core's recursive logarithm definition. -/
theorem debug_log2_bounds (n : Nat) :
    (0 < n → 2 ^ Nat.log2 n ≤ n) ∧ n < 2 ^ (Nat.log2 n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : 2 ≤ n
    · have hb := ih (n / 2) (Nat.log2_terminates n h)
      have heq : Nat.log2 n = Nat.log2 (n / 2) + 1 := by
        rw [Nat.log2_def, ite_eq_left h]
      constructor
      · intro hn
        have hlow := hb.1 (show 0 < n / 2 by omega)
        rw [heq]
        simp only [Nat.pow_succ, Nat.mul_two]
        omega
      · have hupper := hb.2
        rw [heq]
        simp only [Nat.pow_succ, Nat.mul_two] at *
        omega
    · have hs : n = 0 ∨ n = 1 := by omega
      rcases hs with hs | hs <;> subst n <;> decide

/-- This interval characterizes ceil(log2(length)) as width-1 for every length > 1. -/
theorem sourceFrameWidth_interval (length : Nat) (h : 1 < length) :
    2 ^ (sourceFrameWidth length - 2) < length ∧
      length ≤ 2 ^ (sourceFrameWidth length - 1) := by
  have hn : ¬length ≤ 1 := by omega
  have hb := debug_log2_bounds (length - 1)
  have hlo := hb.1 (show 0 < length - 1 by omega)
  have hup := hb.2
  have htwo : sourceFrameWidth length - 2 = Nat.log2 (length - 1) := by
    simp only [sourceFrameWidth, ite_eq_right hn]
    omega
  have hone : sourceFrameWidth length - 1 = Nat.log2 (length - 1) + 1 := by
    simp only [sourceFrameWidth, ite_eq_right hn]
    omega
  rw [htwo, hone]
  omega

theorem frame_constant_fits (length : Nat) (h : 0 < length) :
    length - 1 < counterModulus (sourceFrameWidth length) := by
  by_cases hsmall : length ≤ 1
  · have heq : length = 1 := by omega
    subst length
    decide
  · have hu := (sourceFrameWidth_interval length (by omega)).2
    have hm := counterModulus_mono
      (a := sourceFrameWidth length - 1) (b := sourceFrameWidth length) (by omega)
    simp only [counterModulus] at *
    omega

def frameReset (i : FrameInput) : Bool := (i.eof || i.bad) && i.valid

def frameWordCount (width : Nat) (input : Nat → FrameInput) (t : Nat) : Nat :=
  counterRun width (fun n => frameReset (input n)) (fun n => (input n).valid) t

def frameError (width length : Nat) (input : Nat → FrameInput) (t : Nat) : Bool :=
  frameReset (input t) && decide (frameWordCount width input t ≠ length - 1)

def frameErrorSpec (width length : Nat) (input : Nat → FrameInput) (t : Nat) : Bool :=
  ((input t).eof || (input t).bad) && (input t).valid &&
    decide ((eventIds
      (fun n => ((input n).eof || (input n).bad) && (input n).valid)
      (fun n => (input n).valid) t).length % counterModulus width ≠ length - 1)

theorem frame_error_contract (width length : Nat) (input : Nat → FrameInput) (t : Nat) :
    frameError width length input t = frameErrorSpec width length input t := by
  simp only [frameError, frameWordCount, counterRun_eq_eventIds, frameReset, frameErrorSpec]

theorem frame_error_identity (width length : Nat) (input : Nat → FrameInput) (t : Nat) :
    frameError width length input t = true ↔
      frameReset (input t) = true ∧
      (eventIds (fun n => frameReset (input n)) (fun n => (input n).valid) t).length %
        counterModulus width ≠ length - 1 := by
  simp [frameError, frameWordCount, counterRun_eq_eventIds]

theorem frame_invalid_eof_ignored (width length : Nat) (input : Nat → FrameInput) (t : Nat)
    (hv : (input t).valid = false) :
    frameError width length input t = false ∧
      frameWordCount width input (t + 1) = frameWordCount width input t := by
  simp [frameError, frameReset, hv, frameWordCount, counterRun, counterTick]

theorem frame_close_resets_word_count (width : Nat) (input : Nat → FrameInput) (t : Nat)
    (h : frameReset (input t) = true) : frameWordCount width input (t + 1) = 0 := by
  exact counter_reset_priority width _ _ t h

theorem frame_good_length (width length : Nat) (input : Nat → FrameInput) (t : Nat)
    (hcount : (eventIds (fun n => frameReset (input n)) (fun n => (input n).valid) t).length =
      length - 1)
    (hfits : length - 1 < counterModulus width) :
    frameError width length input t = false := by
  simp [frameError, frameWordCount, counterRun_eq_eventIds, hcount, Nat.mod_eq_of_lt hfits]

/-- Actual finite-width defect: overlength by one counter period aliases a good length. -/
theorem frame_modulo_alias (width length : Nat) (input : Nat → FrameInput) (t : Nat)
    (hcount : (eventIds (fun n => frameReset (input n)) (fun n => (input n).valid) t).length =
      length - 1 + counterModulus width)
    (hfits : length - 1 < counterModulus width) :
    frameError width length input t = false := by
  simp [frameError, frameWordCount, counterRun_eq_eventIds, hcount,
    Nat.mod_eq_of_lt hfits]

theorem frame_single_word_good :
    frameError 1 1 (fun _ => ⟨true, true, false⟩) 0 = false := by decide

theorem frame_single_word_error (width length : Nat) (h : 1 < length) :
    frameError width length (fun _ => ⟨true, true, false⟩) 0 = true := by
  have hne : 0 ≠ length - 1 := by omega
  simp [frameError, frameReset, frameWordCount, counterRun, hne]

/-- Six actual valid words alias expected length two in the source's two-bit payload counter. -/
theorem six_word_frame_alias_witness :
    let input : Nat → FrameInput := fun n => ⟨true, decide (n = 5), false⟩
    (eventIds (fun n => frameReset (input n)) (fun n => (input n).valid) 5).length = 5 ∧
      frameWordCount (sourceFrameWidth 2) input 5 = 1 ∧
      frameError (sourceFrameWidth 2) 2 input 5 = false := by decide

theorem one_word_length_two_word_error_witness :
    let input : Nat → FrameInput := fun n => ⟨true, decide (n = 1), false⟩
    frameError (sourceFrameWidth 1) 1 input 1 = true := by decide

def txFrameInput (input : Nat → DebugInput) (t : Nat) : FrameInput :=
  ⟨(input t).txValid, (input t).txEof, false⟩

def rxFrameInput (input : Nat → DebugInput) (t : Nat) : FrameInput :=
  ⟨(input t).rxValid, (input t).rxEof, false⟩

theorem tx_frame_bad_tied_false (input : Nat → DebugInput) (t : Nat) :
    (txFrameInput input t).bad = false := rfl

theorem rx_frame_bad_tied_false (input : Nat → DebugInput) (t : Nat) :
    (rxFrameInput input t).bad = false := rfl

theorem tx_payload_debug_reset_independent (width length : Nat)
    (input : Nat → DebugInput) (reset : Nat → Bool) (t : Nat) :
    frameError width length (txFrameInput (fun n => { input n with debugReset := reset n })) t =
      frameError width length (txFrameInput input) t := rfl

theorem rx_payload_debug_reset_independent (width length : Nat)
    (input : Nat → DebugInput) (reset : Nat → Bool) (t : Nat) :
    frameError width length (rxFrameInput (fun n => { input n with debugReset := reset n })) t =
      frameError width length (rxFrameInput input) t := rfl

theorem rx_payload_badframe_independent (width length : Nat)
    (input : Nat → DebugInput) (bad : Nat → Bool) (t : Nat) :
    frameError width length (rxFrameInput (fun n => { input n with rxBad := bad n })) t =
      frameError width length (rxFrameInput input) t := rfl

def counterEnable (cfg : DebugConfig) (input : Nat → DebugInput) (kind : CounterKind) : Nat → Bool :=
  match kind with
  | .txPackets => packetEnable (fun n => (input n).txValid) (fun n => (input n).txEof)
  | .rxPackets => rxPacketEnable (fun n => (input n).rxValid) (fun n => (input n).rxEof)
      (fun n => (input n).rxAck)
  | .txErrors => frameError (sourceFrameWidth cfg.txFrameLength) cfg.txFrameLength (txFrameInput input)
  | .rxErrors => frameError (sourceFrameWidth cfg.rxFrameLength) cfg.rxFrameLength (rxFrameInput input)
  | .txOverflow => fun n => (input n).txOverflow
  | .txFull => fun n => (input n).txAlmostFull
  | .txValid => fun n => (input n).txValid
  | .rxOverflow => fun n => (input n).rxOverflow
  | .rxBad => fun n => (input n).rxBad
  | .rxValid => fun n => (input n).rxValid
  | .rxEof => fun n => (input n).rxEof

def selectedSourceEvent (cfg : DebugConfig) (input : Nat → DebugInput) (kind : CounterKind) : Nat → Bool :=
  match kind with
  | .txPackets => packetSelected (fun n => (input n).txValid) (fun n => (input n).txEof)
  | .rxPackets => packetSelected (fun n => (input n).rxValid && (input n).rxAck)
      (fun n => (input n).rxEof)
  | .txErrors => frameErrorSpec (sourceFrameWidth cfg.txFrameLength) cfg.txFrameLength (txFrameInput input)
  | .rxErrors => frameErrorSpec (sourceFrameWidth cfg.rxFrameLength) cfg.rxFrameLength (rxFrameInput input)
  | .txOverflow => fun n => (input n).txOverflow
  | .txFull => fun n => (input n).txAlmostFull
  | .txValid => fun n => (input n).txValid
  | .rxOverflow => fun n => (input n).rxOverflow
  | .rxBad => fun n => (input n).rxBad
  | .rxValid => fun n => (input n).rxValid
  | .rxEof => fun n => (input n).rxEof

def counterReset (input : Nat → DebugInput) (kind : CounterKind) : Nat → Bool :=
  match kind with
  | .txPackets | .rxPackets => delayedBool 1 (fun n => (input n).debugReset)
  | _ => delayedBool 2 (fun n => (input n).debugReset)

def resetAtSource (input : Nat → DebugInput) (kind : CounterKind) : Nat → Bool :=
  match kind with
  | .txPackets | .rxPackets => fun t =>
    match t with | 0 => false | n + 1 => (input n).debugReset
  | _ => fun t =>
    match t with | 0 => false | 1 => false | n + 2 => (input n).debugReset

theorem counterEnable_contract (cfg : DebugConfig) (input : Nat → DebugInput)
    (kind : CounterKind) (t : Nat) :
    counterEnable cfg input kind t = selectedSourceEvent cfg input kind t := by
  cases kind <;> simp [counterEnable, selectedSourceEvent, rxPacketEnable, packet_enable_contract, frame_error_contract]

theorem counterReset_contract (input : Nat → DebugInput) (kind : CounterKind) (t : Nat) :
    counterReset input kind t = resetAtSource input kind t := by
  cases kind <;> cases t with
  | zero => simp [counterReset, resetAtSource, delayedBool]
  | succ t =>
    cases t <;> simp [counterReset, resetAtSource, delayedBool]

/-- Output delay 2, software-register delay 1, resolved conversion delay. -/
def processorObserve (width convertLatency : Nat) (reset enable : Nat → Bool) (t : Nat) : Option Nat :=
  if 3 + convertLatency ≤ t then
    some (counterRun width reset enable (t - (3 + convertLatency)) % counterModulus 32)
  else none

def debugValue (cfg : DebugConfig) (input : Nat → DebugInput) (kind : CounterKind) (t : Nat) : Option Nat :=
  if cfg.enabled kind then
    processorObserve cfg.width cfg.convertLatency (counterReset input kind) (counterEnable cfg input kind) t
  else none

/-- Public independent contract: source-selected event identities, then integer cardinality. -/
def debugContract (cfg : DebugConfig) (input : Nat → DebugInput) (kind : CounterKind) (t : Nat) : Option Nat :=
  if cfg.enabled kind then
    if 3 + cfg.convertLatency ≤ t then
      some ((eventIds (resetAtSource input kind) (selectedSourceEvent cfg input kind)
        (t - (3 + cfg.convertLatency))).length % counterModulus cfg.width % counterModulus 32)
    else none
  else none

theorem debug_contract (cfg : DebugConfig) (input : Nat → DebugInput) (kind : CounterKind) (t : Nat) :
    debugValue cfg input kind t = debugContract cfg input kind t := by
  have hr : counterReset input kind = resetAtSource input kind := by
    funext n
    exact counterReset_contract input kind n
  have he : counterEnable cfg input kind = selectedSourceEvent cfg input kind := by
    funext n
    exact counterEnable_contract cfg input kind n
  simp only [debugValue, processorObserve, debugContract, counterRun_eq_eventIds, hr, he]

theorem debug_disabled (cfg : DebugConfig) (input : Nat → DebugInput) (kind : CounterKind) (t : Nat)
    (h : cfg.enabled kind = false) : debugValue cfg input kind t = none := by
  simp [debugValue, h]

theorem debug_startup (cfg : DebugConfig) (input : Nat → DebugInput) (kind : CounterKind) (t : Nat)
    (h : t < 3 + cfg.convertLatency) : debugValue cfg input kind t = none := by
  have hn : ¬3 + cfg.convertLatency ≤ t := by omega
  simp [debugValue, processorObserve, hn]

theorem processor_exact_delivery (width convertLatency : Nat) (reset enable : Nat → Bool) (n : Nat) :
    processorObserve width convertLatency reset enable (n + (3 + convertLatency)) =
      some (counterRun width reset enable n % counterModulus 32) := by
  have h : 3 + convertLatency ≤ n + (3 + convertLatency) := by omega
  simp [processorObserve, h]

theorem processor_no_truncation (width convertLatency : Nat) (reset enable : Nat → Bool) (n : Nat)
    (hw : width ≤ 32) :
    processorObserve width convertLatency reset enable (n + (3 + convertLatency)) =
      some (counterRun width reset enable n) := by
  rw [processor_exact_delivery]
  have hbound := counterRun_bound width reset enable n
  have hmono := counterModulus_mono hw
  have hfit : counterRun width reset enable n < counterModulus 32 := by omega
  rw [Nat.mod_eq_of_lt hfit]

theorem debug_delivered_identity (cfg : DebugConfig) (input : Nat → DebugInput)
    (kind : CounterKind) (n : Nat) (he : cfg.enabled kind = true) :
    debugValue cfg input kind (n + (3 + cfg.convertLatency)) =
      some ((eventIds (resetAtSource input kind) (selectedSourceEvent cfg input kind) n).length %
        counterModulus cfg.width % counterModulus 32) := by
  rw [debug_contract]
  have h : 3 + cfg.convertLatency ≤ n + (3 + cfg.convertLatency) := by omega
  simp [debugContract, he, h]

def debugServiceWitnessInput : Nat → DebugInput
  | 0 =>
    {
      txValid := true
      txEof := true
      txOverflow := true
      txAlmostFull := true
      rxValid := true
      rxEof := true
      rxOverflow := true
      rxBad := true
      rxAck := true
    }
  | _ + 1 => {}

def debugServiceWitnessConfig (width convertLatency : Nat) : DebugConfig :=
  ⟨width, 2, 2, convertLatency, fun _ => true⟩

/-- Every counter class has an actual productive history, for every legal register width. -/
theorem debug_each_counter_productive (width convertLatency : Nat) (kind : CounterKind)
    (hpositive : 0 < width) (hwidth : width ≤ 32) :
    debugValue (debugServiceWitnessConfig width convertLatency) debugServiceWitnessInput kind
      (2 + (3 + convertLatency)) = some 1 := by
  change processorObserve width convertLatency (counterReset debugServiceWitnessInput kind)
    (counterEnable (debugServiceWitnessConfig width convertLatency) debugServiceWitnessInput kind)
    (2 + (3 + convertLatency)) = some 1
  rw [processor_no_truncation width convertLatency _ _ 2 hwidth]
  have hm := counterModulus_at_least_two hpositive
  have hmod : 1 % counterModulus width = 1 :=
    Nat.mod_eq_of_lt (show 1 < counterModulus width by omega)
  cases kind <;>
    simp [debugServiceWitnessConfig, counterEnable, counterReset, delayedBool,
      counterRun, counterTick, debugServiceWitnessInput, packetEnable, packetGate,
      rxPacketEnable, frameError, frameWordCount, frameReset, txFrameInput, rxFrameInput,
      hmod]

theorem debugReset_does_not_reset_payload_witness :
    let input : Nat → DebugInput := fun n =>
      if n = 0 then { txValid := true }
      else if n = 1 then { debugReset := true }
      else { txValid := true, txEof := true }
    frameWordCount 2 (txFrameInput input) 2 = 1 ∧
      frameError 2 2 (txFrameInput input) 2 = false := by decide

theorem packet_reset_alignment_witness :
    let input : Nat → DebugInput := fun _ => { debugReset := true, txValid := true, txEof := true }
    counterReset input .txPackets 1 = true ∧
      packetEnable (fun n => (input n).txValid) (fun n => (input n).txEof) 1 = true ∧
      counterRun 4 (counterReset input .txPackets)
        (packetEnable (fun n => (input n).txValid) (fun n => (input n).txEof)) 2 = 0 := by decide

theorem simple_reset_delay_witness :
    let input : Nat → DebugInput := fun n => { debugReset := decide (n = 0) }
    counterReset input .txValid 0 = false ∧ counterReset input .txValid 1 = false ∧
      counterReset input .txValid 2 = true := by decide

end Casper.Blocks.TenGbe
