import CasperLean.Blocks.FrameLenCheckerValues
import CasperLean.Blocks.FortyGbeContract
import CasperLean.Blocks.FortyGbeConfig

/-! Source-local executable debug circuitry. The integer counter interpreter is
bounded at every clock. Its independent specification retains the clock identities
of admitted events and only reduces the final event count modulo the word range.
Neither the Ethernet core nor a desired debug-counter result is assumed. -/
namespace Casper.Blocks.FortyGbe

def prior {α : Type} (initial : α) (u : Nat → α) : Nat → α
  | 0 => initial
  | t+1 => u t

theorem prior_history {α : Type} (initial : α) (u : Nat → α) (t : Nat) :
    prior initial u t = if t = 0 then initial else u (t-1) := by
  cases t <;> simp [prior]

/-- The source register has reset priority over enable, including simultaneous pulses. -/
def counterClock (w q : Nat) (rst en : Bool) : Nat :=
  if rst then 0 else if en then (q+1) % 2^w else q

def counterRun (w : Nat) (rst en : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t+1 => counterClock w (counterRun w rst en t) (rst t) (en t)

/-- Exact retained event identities, independently of word arithmetic. -/
def eventLog (rst en : Nat → Bool) : Nat → List Nat
  | 0 => []
  | t+1 => if rst t then [] else if en t then eventLog rst en t ++ [t]
      else eventLog rst en t

theorem counter_event_contract (w : Nat) (rst en : Nat → Bool) (t : Nat) :
    counterRun w rst en t = (eventLog rst en t).length % 2^w := by
  induction t with
  | zero => simp [counterRun,eventLog]
  | succ t ih =>
    simp only [counterRun,counterClock,eventLog]
    cases hr : rst t <;> cases he : en t <;>
      simp [hr,he,ih,List.length_append,Nat.add_mod]

theorem counter_width (w : Nat) (rst en : Nat → Bool) (t : Nat) :
    counterRun w rst en t < 2^w := by
  rw [counter_event_contract]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem counter_reset_priority (w q : Nat) (en : Bool) :
    counterClock w q true en = 0 := rfl

theorem counter_hold (w q : Nat) : counterClock w q false false = q := rfl

theorem event_log_bound (rst en : Nat → Bool) (n k : Nat)
    (h : k ∈ eventLog rst en n) : k < n := by
  induction n with
  | zero => simp [eventLog] at h
  | succ n ih =>
    cases hr : rst n <;> cases he : en n <;> simp [eventLog,hr,he] at h
    · exact Nat.lt_trans (ih h) (Nat.lt_succ_self n)
    · rcases h with h | h
      · exact Nat.lt_trans (ih h) (Nat.lt_succ_self n)
      · omega

theorem event_log_order (rst en : Nat → Bool) (n : Nat) :
    (eventLog rst en n).Pairwise (· < ·) := by
  induction n with
  | zero => simp [eventLog]
  | succ n ih =>
    cases hr : rst n <;> cases he : en n <;> simp [eventLog,hr,he]
    · exact ih
    · refine List.pairwise_append.mpr ⟨ih, by simp, ?_⟩
      intro a ha b hb
      rw [List.mem_singleton] at hb
      subst hb
      exact event_log_bound rst en _ a ha

theorem counter_service (w : Nat) (rst en : Nat → Bool) (t : Nat)
    (hr : rst t = false) (he : en t = true) :
    eventLog rst en (t+1) = eventLog rst en t ++ [t] ∧
    counterRun w rst en (t+1) = (counterRun w rst en t+1)%2^w := by
  simp [eventLog,counterRun,counterClock,hr,he]

/-- ceil(log2(n))+1, as the pinned frame_len_checker mask requests for n>0.
The n=0 extension is only a total Lean value; resolveConfig diagnoses that shape. -/
def frameWidth (n : Nat) : Nat := if n ≤ 1 then 1 else Nat.log2 (n-1)+2

def frameCount (n : Nat) (valid eof : Nat → Bool) : Nat → Nat :=
  counterRun (frameWidth n) (fun t => valid t && eof t) valid

def frameError (n : Nat) (valid eof : Nat → Bool) (t : Nat) : Bool :=
  (valid t && eof t) && FrameLenChecker.lengthMismatch (n-1) (frameCount n valid eof)
    valid (fun j => valid j && eof j) t

def frameErrorSpec (n : Nat) (valid eof : Nat → Bool) (t : Nat) : Bool :=
  (valid t && eof t) && decide ((eventLog (fun k => valid k && eof k) valid t).length ≠ n-1 ∨
    2^frameWidth n ≤ n-1)

theorem frame_error_contract (n : Nat) (valid eof : Nat → Bool) (t : Nat) :
    frameError n valid eof t = frameErrorSpec n valid eof t := by
  unfold frameError frameErrorSpec
  congr 1
  apply FrameLenChecker.lengthMismatch_contract (frameWidth n) _ _
    (fun j => (eventLog (fun k => valid k && eof k) valid j).length)
  · rfl
  · intro j
    cases h : valid j <;> cases he : eof j <;> simp [eventLog, h, he]
  · exact counter_event_contract _ _ _

theorem six_word_frame_rejected :
    frameError 2 (fun _ => true) (fun t => t == 5) 5 = true := by decide

theorem frame_invalid (n : Nat) (valid eof : Nat → Bool) (t : Nat)
    (h : valid t = false) : frameError n valid eof t = false := by
  simp [frameError,h]

/-- Repaired one-cycle AND: every valid EOF beat generates a count event. -/
def packetPulse (valid eof : Nat → Bool) (t : Nat) : Bool :=
  prior false (fun k => valid k && eof k) t

def packetPulseSpec (valid eof : Nat → Bool) (t : Nat) : Bool :=
  if t = 0 then false else valid (t-1) && eof (t-1)

theorem packet_pulse_contract (valid eof : Nat → Bool) (t : Nat) :
    packetPulse valid eof t = packetPulseSpec valid eof t := by
  cases t <;> simp [packetPulse, packetPulseSpec, prior]

/-- The raw acknowledgement follows the same pipeline latency as the RX data tap. -/
def delayedRxAck (c : RawConfig) (u : Nat → PublicInput) (t : Nat) : Bool :=
  Casper.SoftwareRegister.delay c.pipelineDelay.toNat false (fun k => (u k).rxAck) t

def delayedRxAckSpec (c : RawConfig) (u : Nat → PublicInput) (t : Nat) : Bool :=
  if c.pipelineDelay.toNat ≤ t then (u (t-c.pipelineDelay.toNat)).rxAck else false

theorem delayed_rx_ack_contract (c : RawConfig) (u : Nat → PublicInput) (t : Nat) :
    delayedRxAck c u t = delayedRxAckSpec c u t :=
  Casper.SoftwareRegister.delay_history _ _ _ _

/-- Each counter's enable is wired to the exact named source signal. -/
def debugEvent (c : RawConfig) (u : Nat → PublicInput) (g : Nat → GatewayInput)
    (k : CounterKind) (t : Nat) : Bool :=
  match k with
  | .txPacket => packetPulse (fun s => (u s).txValid) (fun s => (u s).txEof) t
  | .txError => frameError c.txFrameLen.toNat (fun s => (u s).txValid) (fun s => (u s).txEof) t
  | .txOverflow => (runRx c.pipelineDelay.toNat g t).txOverflow
  | .txFull => (runRx c.pipelineDelay.toNat g t).txAfull
  | .txValid => (u t).txValid
  | .rxPacket => packetPulse (fun s => (runRx c.pipelineDelay.toNat g s).rxValid && delayedRxAck c u s)
      (fun s => (runRx c.pipelineDelay.toNat g s).rxEof) t
  | .rxError => frameError c.rxFrameLen.toNat
      (fun s => (runRx c.pipelineDelay.toNat g s).rxValid)
      (fun s => (runRx c.pipelineDelay.toNat g s).rxEof) t
  | .rxOverflow => (runRx c.pipelineDelay.toNat g t).rxOverrun
  | .rxBad => (runRx c.pipelineDelay.toNat g t).rxBadFrame
  | .rxValid => (runRx c.pipelineDelay.toNat g t).rxValid
  | .rxEof => (runRx c.pipelineDelay.toNat g t).rxEof

/-- Independent signal equations use history indexing and event lists. -/
def debugEventSpec (c : RawConfig) (u : Nat → PublicInput) (g : Nat → GatewayInput)
    (k : CounterKind) (t : Nat) : Bool :=
  match k with
  | .txPacket => packetPulseSpec (fun s => (u s).txValid) (fun s => (u s).txEof) t
  | .txError => frameErrorSpec c.txFrameLen.toNat (fun s => (u s).txValid) (fun s => (u s).txEof) t
  | .txOverflow => (rxSpec c.pipelineDelay.toNat g t).txOverflow
  | .txFull => (rxSpec c.pipelineDelay.toNat g t).txAfull
  | .txValid => (u t).txValid
  | .rxPacket => packetPulseSpec (fun s => (rxSpec c.pipelineDelay.toNat g s).rxValid && delayedRxAckSpec c u s)
      (fun s => (rxSpec c.pipelineDelay.toNat g s).rxEof) t
  | .rxError => frameErrorSpec c.rxFrameLen.toNat
      (fun s => (rxSpec c.pipelineDelay.toNat g s).rxValid)
      (fun s => (rxSpec c.pipelineDelay.toNat g s).rxEof) t
  | .rxOverflow => (rxSpec c.pipelineDelay.toNat g t).rxOverrun
  | .rxBad => (rxSpec c.pipelineDelay.toNat g t).rxBadFrame
  | .rxValid => (rxSpec c.pipelineDelay.toNat g t).rxValid
  | .rxEof => (rxSpec c.pipelineDelay.toNat g t).rxEof

def debugReset (u : Nat → PublicInput) : Nat → Bool := prior false (fun s => (u s).debugRst)
def debugResetSpec (u : Nat → PublicInput) (t : Nat) : Bool :=
  if t = 0 then false else (u (t-1)).debugRst

/-- RX packet reset is delayed by the RX tap plus the one-clock AND.
Other counters retain their source one-clock reset delay. -/
def debugResetFor (c : RawConfig) (u : Nat → PublicInput) (k : CounterKind)
    (t : Nat) : Bool :=
  if k = .rxPacket then
    Casper.SoftwareRegister.delay (c.pipelineDelay.toNat+1) false (fun s => (u s).debugRst) t
  else debugReset u t

def debugResetSpecFor (c : RawConfig) (u : Nat → PublicInput) (k : CounterKind)
    (t : Nat) : Bool :=
  if k = .rxPacket then
    if c.pipelineDelay.toNat+1 ≤ t then (u (t-(c.pipelineDelay.toNat+1))).debugRst else false
  else debugResetSpec u t

theorem debug_reset_for_contract (c : RawConfig) (u : Nat → PublicInput)
    (k : CounterKind) (t : Nat) : debugResetFor c u k t = debugResetSpecFor c u k t := by
  by_cases h : k = .rxPacket
  · simp [debugResetFor, debugResetSpecFor, h, Casper.SoftwareRegister.delay_history]
  · simp [debugResetFor, debugResetSpecFor, h, debugReset, debugResetSpec, prior_history]

def debugCount (c : RawConfig) (u : Nat → PublicInput) (g : Nat → GatewayInput)
    (k : CounterKind) : Nat → Nat :=
  counterRun c.counterWidth.toNat (debugResetFor c u k) (debugEvent c u g k)

/-- Software-register io_delay=1 followed by the stored one-cycle conversion.
The source initializer leaves the conversion's latency to the vendor default;
this is the explicitly resolved stored-child binding, not a vendor theorem. -/
def debugCpu (c : RawConfig) (u : Nat → PublicInput) (g : Nat → GatewayInput)
    (k : CounterKind) (t : Nat) : Option Nat :=
  if counterEnabled c k then
    some (Casper.SoftwareRegister.delay 2 0 (fun s => debugCount c u g k s % 2^32) t)
  else none

def debugLog (c : RawConfig) (u : Nat → PublicInput) (g : Nat → GatewayInput)
    (k : CounterKind) : Nat → List Nat :=
  eventLog (debugResetSpecFor c u k) (debugEventSpec c u g k)

def debugCpuSpec (c : RawConfig) (u : Nat → PublicInput) (g : Nat → GatewayInput)
    (k : CounterKind) (t : Nat) : Option Nat :=
  if counterEnabled c k then
    some (if 2 ≤ t then (debugLog c u g k (t-2)).length % 2^c.counterWidth.toNat % 2^32 else 0)
  else none

theorem debug_event_contract (c : RawConfig) (u : Nat → PublicInput)
    (g : Nat → GatewayInput) (k : CounterKind) (t : Nat) :
    debugEvent c u g k t = debugEventSpec c u g k t := by
  cases k <;> simp [debugEvent,debugEventSpec,runRx_refines,
    packet_pulse_contract,frame_error_contract,delayed_rx_ack_contract]

theorem debug_state_contract (c : RawConfig) (u : Nat → PublicInput)
    (g : Nat → GatewayInput) (k : CounterKind) (t : Nat) :
    debugCount c u g k t = (debugLog c u g k t).length % 2^c.counterWidth.toNat := by
  have hr : debugResetFor c u k = debugResetSpecFor c u k := by
    funext s
    exact debug_reset_for_contract c u k s
  have he : debugEvent c u g k = debugEventSpec c u g k := by
    funext s
    exact debug_event_contract c u g k s
  show counterRun c.counterWidth.toNat (debugResetFor c u k) (debugEvent c u g k) t =
    (eventLog (debugResetSpecFor c u k) (debugEventSpec c u g k) t).length % 2^c.counterWidth.toNat
  rw [counter_event_contract, hr, he]

theorem debug_cpu_contract (c : RawConfig) (u : Nat → PublicInput)
    (g : Nat → GatewayInput) (k : CounterKind) (t : Nat) :
    debugCpu c u g k t = debugCpuSpec c u g k t := by
  simp [debugCpu,debugCpuSpec,Casper.SoftwareRegister.delay_history,debug_state_contract]

theorem debug_contract (c : RawConfig) (u : Nat → PublicInput)
    (g : Nat → GatewayInput) :
    (∀ k t, debugCount c u g k t = (debugLog c u g k t).length % 2^c.counterWidth.toNat) ∧
    (∀ k t, debugCpu c u g k t = debugCpuSpec c u g k t) ∧
    (∀ k t, (debugLog c u g k t).Pairwise (· < ·)) := by
  exact ⟨debug_state_contract c u g,debug_cpu_contract c u g,
    fun k t => event_log_order _ _ t⟩

theorem debug_reset_delay (u : Nat → PublicInput) (t : Nat) :
    debugReset u (t+1) = (u t).debugRst := rfl

/-- EOF cycles are deliberately counted even when public receive-valid is false. -/
theorem rx_eof_not_valid_gated (c : RawConfig) (u : Nat → PublicInput)
    (g : Nat → GatewayInput) (t : Nat)
    (h : (runRx c.pipelineDelay.toNat g t).rxEof = true) :
    debugEvent c u g .rxEof t = true := h

/-- Consecutive valid EOF beats each produce a count event, including a sustained run. -/
theorem packet_high_counts_each_clock (t : Nat) :
    packetPulse (fun _ => true) (fun _ => true) (t+1) = true := rfl

/-- A continuous run of terminal beats contributes every event to the bounded
counter, rather than one event for the entire high interval. -/
theorem packet_counter_continuous_count (w t : Nat) :
    counterRun w (fun _ => false)
      (packetPulse (fun _ => true) (fun _ => true)) (t+1) = t % 2^w := by
  induction t with
  | zero => simp [counterRun, counterClock, packetPulse, prior]
  | succ t ih =>
    change (counterRun w (fun _ => false)
      (packetPulse (fun _ => true) (fun _ => true)) (t+1) + 1) % 2^w = (t+1) % 2^w
    rw [ih]
    simp [Nat.add_mod]

theorem packet_event_exact (valid eof : Nat → Bool) (t : Nat) :
    packetPulse valid eof (t+1) = (valid t && eof t) := rfl

theorem packet_consecutive_events (valid eof : Nat → Bool) (t : Nat)
    (h0 : valid t = true ∧ eof t = true)
    (h1 : valid (t+1) = true ∧ eof (t+1) = true) :
    packetPulse valid eof (t+1) = true ∧ packetPulse valid eof (t+2) = true := by
  simp [packetPulse, prior, h0.1, h0.2, h1.1, h1.2]

/-- Source-clock acceptance, including the delayed raw ACK, survives the entire RX pipeline. -/
theorem rx_packet_event_exact (c : RawConfig) (u : Nat → PublicInput)
    (g : Nat → GatewayInput) (t : Nat) :
    debugEvent c u g .rxPacket (t+c.pipelineDelay.toNat+1) =
      (((g t).rxValid != 0) && (u t).rxAck && (g t).rxEof) := by
  simp [debugEvent, packetPulse, prior, rx_delivery, receiveSpec,
    delayedRxAck, Casper.SoftwareRegister.delay_history]

theorem rx_packet_ack_required (c : RawConfig) (u : Nat → PublicInput)
    (g : Nat → GatewayInput) (t : Nat) (ha : (u t).rxAck = false) :
    debugEvent c u g .rxPacket (t+c.pipelineDelay.toNat+1) = false := by
  simp [rx_packet_event_exact, ha]

theorem rx_packet_reset_aligned (c : RawConfig) (u : Nat → PublicInput) (t : Nat) :
    debugResetFor c u .rxPacket (t+c.pipelineDelay.toNat+1) = (u t).debugRst := by
  simp [debugResetFor, Casper.SoftwareRegister.delay_history, Nat.add_assoc]

/-- Each accepted RX beat extends the event log and increments the bounded counter.
The only reset premise concerns the same source clock as that accepted beat. -/
theorem rx_packet_count_service (c : RawConfig) (u : Nat → PublicInput)
    (g : Nat → GatewayInput) (t : Nat)
    (hv : (g t).rxValid ≠ 0) (he : (g t).rxEof = true)
    (ha : (u t).rxAck = true) (hr : (u t).debugRst = false) :
    debugCount c u g .rxPacket (t+c.pipelineDelay.toNat+2) =
      (debugCount c u g .rxPacket (t+c.pipelineDelay.toNat+1)+1) % 2^c.counterWidth.toNat := by
  have hev : debugEvent c u g .rxPacket (t+c.pipelineDelay.toNat+1) = true := by
    simp [rx_packet_event_exact, he, ha]
    exact hv
  have hreset : debugResetFor c u .rxPacket (t+c.pipelineDelay.toNat+1) = false := by
    simp [rx_packet_reset_aligned, hr]
  exact (counter_service c.counterWidth.toNat (debugResetFor c u .rxPacket)
    (debugEvent c u g .rxPacket) (t+c.pipelineDelay.toNat+1) hreset hev).2

/-- No TX acknowledgement or overflow gate exists in the forty_gbe packet-counter path. -/
theorem tx_packet_event_exact (c : RawConfig) (u : Nat → PublicInput)
    (g : Nat → GatewayInput) (t : Nat) :
    debugEvent c u g .txPacket (t+1) = ((u t).txValid && (u t).txEof) := rfl

theorem one_word_frame_witness : frameError 1 (fun _ => true) (fun _ => true) 0 = false := by decide
theorem wrong_length_witness : frameError 2 (fun _ => true) (fun _ => true) 0 = true := by decide
theorem debug_counter_wrap : counterRun 1 (fun _ => false) (fun _ => true) 2 = 0 := by decide

end Casper.Blocks.FortyGbe
