import CasperLean.Core.Ports
import CasperLean.Blocks.OneHundredGbeConfig
import CasperLean.Blocks.OneHundredGbeInterface
import CasperLean.Blocks.FrameLenCheckerComplete
import CasperLean.Blocks.SoftwareRegisterContract

/-!
Repaired 100 GbE instrumentation at xzackli/mlib_devel@399af2db.
The model covers all eleven counters, both complete 512-bit snapshot drives,
the nonzero RX-valid producer, packet acceptance, and source-aligned resets.

The accepted `frame_len_checker` child (`FrameLenCheckerComplete`) is imported
to preserve the baseline deferred-bug witness (`txerrctr_child_resolves`,
CASPER-014) with its exact original statement, alongside the explicit
finite-state recurrence and agreement lemmas.
The vendor/HDL and raw frontend boundaries remain separate from these proofs.
-/

namespace Casper.OneHundredGbe

universe u
variable {Debug : Type u}

/-- The mask's unsigned `Counter`: reset has priority, enable counts modulo `2 ^ width`. -/
def counterNext (width count : Nat) (reset enable : Bool) : Nat :=
  if reset then 0 else if enable then (count + 1) % 2 ^ width else count

/-- Counter output immediately before clock `time`; the output is the state. -/
def counterRun (width : Nat) (reset enable : Nat → Bool) : Nat → Nat
  | 0 => 0
  | time + 1 => counterNext width (counterRun width reset enable time) (reset time) (enable time)

/-- Unbounded number of enabled clocks since the latest reset clock; not a register. -/
def enabledSinceReset (reset enable : Nat → Bool) : Nat → Nat
  | 0 => 0
  | time + 1 =>
      if reset time then 0
      else enabledSinceReset reset enable time + (if enable time then 1 else 0)

/-- The finite-width counter is the residue of the unbounded event count. -/
theorem counterRun_closed (width : Nat) (reset enable : Nat → Bool) (time : Nat) :
    counterRun width reset enable time = enabledSinceReset reset enable time % 2 ^ width := by
  induction time with
  | zero => simp [counterRun, enabledSinceReset]
  | succ time ih =>
    simp only [counterRun, enabledSinceReset, counterNext]
    cases hr : reset time <;> cases he : enable time <;> simp [ih, Nat.mod_add_mod]

/-! ### One drawn debug counter -/

/-- The `<name>_del` Delay (latency 1) from `debug_rst` to the Counter reset port. -/
def delayedReset (resetInit : Bool) (debugReset : Nat → Bool) (time : Nat) : Bool :=
  Casper.SoftwareRegister.delay 1 resetInit debugReset time

theorem delayedReset_history (resetInit : Bool) (debugReset : Nat → Bool) (time : Nat) :
    delayedReset resetInit debugReset time =
      if 1 ≤ time then debugReset (time - 1) else resetInit :=
  Casper.SoftwareRegister.delay_history 1 resetInit debugReset time

/-- Counter value of one drawn debug counter, from `debug_rst` and its enable source. -/
def debugCount (width : Nat) (resetInit : Bool) (debugReset enable : Nat → Bool)
    (time : Nat) : Nat :=
  counterRun width (delayedReset resetInit debugReset) enable time

/-- Independent clock-indexed specification: reset seen one clock late, then a modular count. -/
def debugCountSpec (width : Nat) (resetInit : Bool) (debugReset enable : Nat → Bool)
    (time : Nat) : Nat :=
  enabledSinceReset (fun clock => if 1 ≤ clock then debugReset (clock - 1) else resetInit)
    enable time % 2 ^ width

theorem debugCount_contract (width : Nat) (resetInit : Bool) (debugReset enable : Nat → Bool)
    (time : Nat) :
    debugCount width resetInit debugReset enable time =
      debugCountSpec width resetInit debugReset enable time := by
  have hreset : delayedReset resetInit debugReset =
      fun clock => if 1 ≤ clock then debugReset (clock - 1) else resetInit :=
    funext (delayedReset_history resetInit debugReset)
  unfold debugCount debugCountSpec
  rw [hreset, counterRun_closed]

/-- A `debug_rst` pulse clears the counter two clocks later, whatever the enable. -/
theorem debugCount_reset (width : Nat) (resetInit : Bool) (debugReset enable : Nat → Bool)
    (clock : Nat) (h : debugReset clock = true) :
    debugCount width resetInit debugReset enable (clock + 1 + 1) = 0 := by
  have hd : delayedReset resetInit debugReset (clock + 1) = true := by
    rw [delayedReset_history, ite_eq_left (Nat.le_add_left 1 clock), Nat.add_sub_cancel]
    exact h
  unfold debugCount
  show counterNext width (counterRun width (delayedReset resetInit debugReset) enable (clock + 1))
      (delayedReset resetInit debugReset (clock + 1)) (enable (clock + 1)) = 0
  unfold counterNext
  rw [hd, ite_eq_left rfl]

/-! ### Processor register -/

/-- The counter word presented to `software_register` as its single field, low bit first. -/
def counterBits : Nat → Nat → Casper.SoftwareRegister.Bits
  | 0, _ => []
  | width + 1, count => decide (count % 2 = 1) :: counterBits width (count / 2)

theorem counterBits_length (width count : Nat) : (counterBits width count).length = width := by
  induction width generalizing count with
  | zero => rfl
  | succ width ih => simp [counterBits, ih]

theorem counterBits_unsigned (width count : Nat) :
    Casper.SoftwareRegister.unsigned (counterBits width count) = count % 2 ^ width := by
  induction width generalizing count with
  | zero => simp [counterBits, Casper.SoftwareRegister.unsigned, Nat.mod_one]
  | succ width ih =>
    have hpow : 2 ^ (width + 1) = 2 * 2 ^ width := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, Nat.mod_mul]
    simp only [counterBits, Casper.SoftwareRegister.unsigned, ih]
    rcases Nat.mod_two_eq_zero_or_one count with h | h <;>
      simp [h, Casper.SoftwareRegister.bitValue]

/-- Mask parameters of every debug register: `bitwidths` = `debug_ctr_width`,
`arith_types` 0, `io_delay` 1, `io_dir` To Processor and the literal `sim_port` `no`. -/
def counterRegisterParameters (width : Int) : Casper.SoftwareRegister.Resolved :=
  { Casper.SoftwareRegister.libraryDefaults with
    widths := [width], ioDelay := 1, simPort := some "no" }

/-- The accepted child's resolved configuration for a positive register width. -/
def counterRegisterConfig (width : Nat) : Casper.SoftwareRegister.Config :=
  { fields := [⟨"reg", width, 0, .unsigned⟩], direction := .toProcessor
    ioDelay := 1, simPort := true, showFormat := true
    samplePeriod := "1", initVal := "dec2hex(0)" }

theorem counterRegister_default_resolves :
    Casper.SoftwareRegister.resolve (counterRegisterParameters 16) =
      .ok (counterRegisterConfig 16) := by rfl

theorem counterRegister_minimum_resolves :
    Casper.SoftwareRegister.resolve (counterRegisterParameters 1) =
      .ok (counterRegisterConfig 1) := by rfl

theorem counterRegister_maximum_resolves :
    Casper.SoftwareRegister.resolve (counterRegisterParameters 32) =
      .ok (counterRegisterConfig 32) := by rfl

theorem counterRegister_oversized_rejected :
    Casper.SoftwareRegister.resolve (counterRegisterParameters 33) =
      .error (.mask (.totalWidth 33)) := by rfl

/-- One single-field frame per clock: the Counter output drives the register every clock. -/
def counterFrames (width : Nat) (count : Nat → Nat) (time : Nat) :
    Option Casper.SoftwareRegister.Frame :=
  some [counterBits width (count time)]

/-- The accepted register delivers the counter sample `sample` exactly two clocks later. -/
theorem counterRegister_delivery (width : Nat) (count : Nat → Nat) (sample : Nat) :
    (Casper.SoftwareRegister.runToAt (counterRegisterConfig width) (counterFrames width count)
        (sample + 2)).gateway =
      some ⟨some sample, Casper.SoftwareRegister.specificationWord [counterBits width (count sample)]⟩ := by
  have h := Casper.SoftwareRegister.to_event_delivery (counterRegisterConfig width)
    (counterFrames width count) sample [counterBits width (count sample)]
    (by simp [counterRegisterConfig]) rfl
  exact h

/-- Numerical processor view: a 32-bit word whose unsigned value is the counter residue. -/
theorem counterRegister_value (width : Nat) (hwidth : width ≤ 32) (count : Nat → Nat)
    (sample : Nat) :
    ∃ packet, (Casper.SoftwareRegister.runToAt (counterRegisterConfig width)
        (counterFrames width count) (sample + 2)).gateway = some packet ∧
      packet.origin = some sample ∧ packet.value.length = 32 ∧
      Casper.SoftwareRegister.unsigned packet.value = count sample % 2 ^ width := by
  refine ⟨_, counterRegister_delivery width count sample, rfl, ?_, ?_⟩
  · show (Casper.SoftwareRegister.pad32 (Casper.SoftwareRegister.packSpec _)).length = 32
    exact Casper.SoftwareRegister.pad32_length _
  · have hlen : (counterBits width (count sample)).length ≤ 32 := by
      rw [counterBits_length]
      exact hwidth
    have hpack : Casper.SoftwareRegister.packSpec [counterBits width (count sample)] =
        counterBits width (count sample) := by
      simp [Casper.SoftwareRegister.packSpec]
    show Casper.SoftwareRegister.unsigned (Casper.SoftwareRegister.pad32
      (Casper.SoftwareRegister.packSpec [counterBits width (count sample)])) = _
    rw [hpack, Casper.SoftwareRegister.pad32_exact_unsigned _ hlen, counterBits_unsigned]


/-! ### Core finite-state frame checker and preserved CASPER-014 -/

structure FrameInput where
  valid : Bool
  eof : Bool
  badFrame : Bool

/-- Exact integer form of ceil(log2(n))+1 for positive mask lengths. -/
def frameWidth (length : Nat) : Nat :=
  if length ≤ 1 then 1 else (length - 1).log2 + 2

def resolveFrameLength (length : Int) : Except String (Nat × Int) :=
  if length ≤ 0 then .error "frame_len_checker: mask logarithm has no finite real width"
  else .ok (frameWidth length.toNat, length - 1)

/-- Preserved baseline deferred-bug witness (CASPER-014): accepted
`frame_len_checker` child resolves for every positive mask length. -/
theorem txerrctr_child_resolves (frameLength : Int) (h : 0 < frameLength) :
    Casper.Blocks.FrameLenChecker.frameLenChecker frameLength =
      .ok (Casper.Blocks.FrameLenChecker.drawing
        (Casper.Blocks.FrameLenChecker.width frameLength.toNat) (frameLength - 1)) := by
  unfold Casper.Blocks.FrameLenChecker.frameLenChecker
  rw [ite_eq_right (show ¬ frameLength ≤ 0 by omega)]

theorem frameWidth_eq_frameLenChecker_width (n : Nat) :
    frameWidth n = Casper.Blocks.FrameLenChecker.width n := by
  unfold frameWidth Casper.Blocks.FrameLenChecker.width
  cases n with
  | zero => simp [Nat.clog]
  | succ m =>
    cases m with
    | zero => simp [Nat.clog]
    | succ k =>
      have hge : ¬ (k + 2 ≤ 1) := by omega
      simp only [hge, ↓reduceIte, Nat.add_sub_cancel]
      have hle : 2 ^ (k + 1).log2 ≤ k + 1 := Nat.log2_self_le (by omega)
      have hlt : k + 1 < 2 ^ ((k + 1).log2 + 1) := Nat.lt_log2_self
      have hc1 : Nat.clog 2 (k + 1 + 1) ≤ (k + 1).log2 + 1 :=
        (Nat.clog_le_iff_le_pow (by decide)).2 (by omega)
      have hc2 : (k + 1).log2 < Nat.clog 2 (k + 1 + 1) :=
        (Nat.lt_clog_iff_pow_lt (by decide)).2 (by omega)
      omega

/-- Exact agreement between the local core frame-length resolver and the
accepted `frame_len_checker` child across all integer mask inputs. -/
theorem resolveFrameLength_agrees_frameLenChecker (length : Int) :
    Casper.Blocks.FrameLenChecker.frameLenChecker length =
      (resolveFrameLength length).map
        (fun wt => Casper.Blocks.FrameLenChecker.drawing wt.1 wt.2) := by
  unfold Casper.Blocks.FrameLenChecker.frameLenChecker resolveFrameLength
  split <;> simp [frameWidth_eq_frameLenChecker_width, Except.map]

/-- Explicit core-model frame-limit resolution theorem. -/
theorem txerrctr_frame_limit_resolution (length : Int) (h : 0 < length) :
    resolveFrameLength length = .ok (frameWidth length.toNat, length - 1) := by
  simp [resolveFrameLength, show ¬length ≤ 0 by omega]

def frameTerminal (input : FrameInput) : Bool :=
  input.valid && (input.eof || input.badFrame)

def frameOpenWords (inputs : Nat → FrameInput) : Nat → Nat
  | 0 => 0
  | time + 1 => if frameTerminal (inputs time) then 0
      else frameOpenWords inputs time + (if (inputs time).valid then 1 else 0)

/-- Finite register recurrence: terminal reset precedes valid increment. -/
def frameCount (width : Nat) (inputs : Nat → FrameInput) : Nat → Nat
  | 0 => 0
  | time + 1 => counterNext width (frameCount width inputs time)
      (frameTerminal (inputs time)) (inputs time).valid

theorem frameCount_closed (width : Nat) (inputs : Nat → FrameInput) (time : Nat) :
    frameCount width inputs time = frameOpenWords inputs time % 2 ^ width := by
  induction time with
  | zero => simp [frameCount, frameOpenWords]
  | succ time ih =>
    simp only [frameCount, frameOpenWords, counterNext]
    cases frameTerminal (inputs time) <;> cases (inputs time).valid <;>
      simp [ih, Nat.mod_add_mod]

def frameLimit (width : Nat) (threshold : Int) : Nat :=
  min threshold.toNat (2 ^ width - 1)

def frameError (width : Nat) (threshold : Int) (inputs : Nat → FrameInput)
    (time : Nat) : Bool :=
  frameTerminal (inputs time) && decide (frameCount width inputs time ≠ frameLimit width threshold)

def frameErrorSpec (width : Nat) (threshold : Int) (inputs : Nat → FrameInput)
    (time : Nat) : Bool :=
  frameTerminal (inputs time) &&
    decide (frameOpenWords inputs time % 2 ^ width ≠ frameLimit width threshold)

/-- Exact all-history contract, preserving the modular comparison rather than ideal length. -/
theorem frame_error_contract (width : Nat) (threshold : Int)
    (inputs : Nat → FrameInput) (time : Nat) :
    frameError width threshold inputs time = frameErrorSpec width threshold inputs time := by
  simp [frameError, frameErrorSpec, frameCount_closed]

theorem frame_error_modulo_alias (width words periods : Nat) (threshold : Int) :
    decide ((words + periods * 2 ^ width) % 2 ^ width ≠ frameLimit width threshold) =
      decide (words % 2 ^ width ≠ frameLimit width threshold) := by
  simp [Nat.add_mod, Nat.mul_mod]

def frameWitnessInput (terminalClock time : Nat) : FrameInput :=
  ⟨true, decide (time = terminalClock), false⟩

theorem frameWitness_openWords (terminalClock time : Nat) (h : time ≤ terminalClock) :
    frameOpenWords (frameWitnessInput terminalClock) time = time := by
  induction time with
  | zero => rfl
  | succ time ih =>
    have hlt : time ≠ terminalClock := by omega
    simp [frameOpenWords, frameTerminal, frameWitnessInput, hlt, ih (by omega)]

/-- Any whole counter modulus of extra words is invisible at the terminal clock. -/
theorem frame_longer_alias (width length periods : Nat) (hpositive : 0 < length)
    (hfit : length < 2 ^ width) :
    frameError width (length - 1)
      (frameWitnessInput (length - 1 + periods * 2 ^ width))
      (length - 1 + periods * 2 ^ width) = false := by
  rw [frame_error_contract]
  have hlimit : frameLimit width ((length : Int) - 1) = length - 1 := by
    unfold frameLimit
    have hi : ((length : Int) - 1).toNat = length - 1 := by omega
    rw [hi, Nat.min_eq_left (by omega)]
  simp [frameErrorSpec, frameWitness_openWords _ _ (Nat.le_refl _),
    frameTerminal, frameWitnessInput, hlimit, Nat.add_mod, Nat.mul_mod,
    Nat.mod_eq_of_lt (show length - 1 < 2 ^ width by omega)]

/-- CASPER-014 persists: a six-word frame aliases the configured two-word frame. -/
theorem six_word_frame_alias_witness :
    frameWidth 2 = 2 ∧
    frameError (frameWidth 2) 1 (frameWitnessInput 5) 5 = false := by decide

/-! ### Packet acceptance and enable sources -/

/-- TX's raw tx_overflow gateway is active-high TREADY at this source pin. -/
def txAcceptedEof (input : WrapperInput Debug) (gateway : GatewayInput) : Bool :=
  input.txEndOfFrame && input.txValid && gateway.txOverflow

def txctrAnd (andInit : Bool) (inputs : Nat → WrapperInput Debug)
    (gateways : Nat → GatewayInput) (time : Nat) : Bool :=
  Casper.SoftwareRegister.delay 1 andInit
    (fun clock => txAcceptedEof (inputs clock) (gateways clock)) time

theorem txctrAnd_history (andInit : Bool) (inputs : Nat → WrapperInput Debug)
    (gateways : Nat → GatewayInput) (time : Nat) :
    txctrAnd andInit inputs gateways time =
      if 1 ≤ time then txAcceptedEof (inputs (time - 1)) (gateways (time - 1)) else andInit :=
  Casper.SoftwareRegister.delay_history 1 andInit
    (fun clock => txAcceptedEof (inputs clock) (gateways clock)) time

/-- The repaired enable is the registered accepted event, with no edge detector. -/
def txctrEnable (andInit : Bool) (inputs : Nat → WrapperInput Debug)
    (gateways : Nat → GatewayInput) (time : Nat) : Bool :=
  txctrAnd andInit inputs gateways time

/-- CASPER-022: every accepted EOF is delivered, including consecutive clocks. -/
theorem txctrEnable_steady (andInit : Bool) (inputs : Nat → WrapperInput Debug)
    (gateways : Nat → GatewayInput) (clock : Nat) :
    txctrEnable andInit inputs gateways (clock + 1) =
      ((inputs clock).txEndOfFrame && (inputs clock).txValid && (gateways clock).txOverflow) := by
  unfold txctrEnable
  rw [txctrAnd_history, ite_eq_left (Nat.le_add_left 1 clock), Nat.add_sub_cancel]
  rfl

theorem tx_packet_adjacent_events (andInit : Bool) (inputs : Nat → WrapperInput Debug)
    (gateways : Nat → GatewayInput) (clock : Nat)
    (hfirst : txAcceptedEof (inputs clock) (gateways clock) = true)
    (hnext : txAcceptedEof (inputs (clock + 1)) (gateways (clock + 1)) = true) :
    txctrEnable andInit inputs gateways (clock + 1) = true ∧
    txctrEnable andInit inputs gateways (clock + 2) = true := by
  constructor
  · simpa [txAcceptedEof] using (txctrEnable_steady andInit inputs gateways clock).trans hfirst
  · simpa [Nat.add_assoc, txAcceptedEof] using
      (txctrEnable_steady andInit inputs gateways (clock + 1)).trans hnext

def rxAcceptedEof (pipeline : GatewayInput) : Bool :=
  pipeline.rxEndOfFrame && rxDebugValid pipeline.rxValid

def rxctrEnable (andInit : Bool) (pipeline : Nat → GatewayInput) (time : Nat) : Bool :=
  Casper.SoftwareRegister.delay 1 andInit (fun clock => rxAcceptedEof (pipeline clock)) time

theorem rxctrEnable_steady (andInit : Bool) (pipeline : Nat → GatewayInput) (clock : Nat) :
    rxctrEnable andInit pipeline (clock + 1) =
      ((pipeline clock).rxEndOfFrame && rxDebugValid (pipeline clock).rxValid) := by
  rw [rxctrEnable, Casper.SoftwareRegister.delay_history,
    ite_eq_left (Nat.le_add_left 1 clock), Nat.add_sub_cancel]
  rfl

theorem rx_packet_adjacent_events (andInit : Bool) (pipeline : Nat → GatewayInput) (clock : Nat)
    (hfirst : rxAcceptedEof (pipeline clock) = true)
    (hnext : rxAcceptedEof (pipeline (clock + 1)) = true) :
    rxctrEnable andInit pipeline (clock + 1) = true ∧
    rxctrEnable andInit pipeline (clock + 2) = true := by
  constructor
  · exact (rxctrEnable_steady andInit pipeline clock).trans hfirst
  · simpa [Nat.add_assoc] using (rxctrEnable_steady andInit pipeline (clock + 1)).trans hnext

def txFrameInput (inputs : Nat → WrapperInput Debug) (time : Nat) : FrameInput :=
  ⟨(inputs time).txValid, (inputs time).txEndOfFrame, false⟩

def rxFrameInput (pipeline : Nat → GatewayInput) (time : Nat) : FrameInput :=
  ⟨rxDebugValid (pipeline time).rxValid, (pipeline time).rxEndOfFrame, false⟩

def txerrctrEnable (frameLength : Int) (inputs : Nat → WrapperInput Debug) (time : Nat) : Bool :=
  frameError (frameWidth frameLength.toNat) (frameLength - 1) (txFrameInput inputs) time

def rxerrctrEnable (frameLength : Int) (pipeline : Nat → GatewayInput) (time : Nat) : Bool :=
  frameError (frameWidth frameLength.toNat) (frameLength - 1) (rxFrameInput pipeline) time

theorem txerrctr_enable_contract (frameLength : Int) (inputs : Nat → WrapperInput Debug) (time : Nat) :
    txerrctrEnable frameLength inputs time =
      frameErrorSpec (frameWidth frameLength.toNat) (frameLength - 1) (txFrameInput inputs) time :=
  frame_error_contract _ _ _ _

theorem rxerrctr_enable_contract (frameLength : Int) (pipeline : Nat → GatewayInput) (time : Nat) :
    rxerrctrEnable frameLength pipeline time =
      frameErrorSpec (frameWidth frameLength.toNat) (frameLength - 1) (rxFrameInput pipeline) time :=
  frame_error_contract _ _ _ _

def allCounters : List DebugCounter :=
  [.txctr, .txerrctr, .txofctr, .txfullctr, .txvldctr,
    .rxctr, .rxerrctr, .rxofctr, .rxbadctr, .rxvldctr, .rxeofctr]

theorem allCounters_complete (counter : DebugCounter) : counter ∈ allCounters := by
  cases counter <;> decide

def counterProducible (_ : DebugCounter) : Bool := true
def producibleCounters : List DebugCounter := allCounters.filter counterProducible

theorem producibleCounters_eq : producibleCounters = allCounters := by decide

def counterSources : DebugCounter → List String
  | .txctr => ["tx_end_of_frame", "tx_valid", "xps_library_IO_onehundred_gbe_tx_overflow"]
  | .txerrctr => ["tx_valid", "tx_end_of_frame"]
  | .txofctr => ["pipeline_tx_overflow"]
  | .txfullctr => ["pipeline_tx_afull"]
  | .txvldctr => ["tx_valid"]
  | .rxctr => ["pipeline_rx_end_of_frame", "rx_debug_valid"]
  | .rxerrctr => ["rx_debug_valid", "pipeline_rx_end_of_frame"]
  | .rxofctr => ["pipeline_rx_overrun"]
  | .rxbadctr => ["pipeline_rx_bad_frame"]
  | .rxvldctr => ["rx_debug_valid"]
  | .rxeofctr => ["pipeline_rx_end_of_frame"]

theorem counter_source_presence (counter : DebugCounter) :
    (counterSources counter).all (fun name => decide (name ∈ rxValidityNodes [])) =
      counterProducible counter := by cases counter <;> decide

/-- Raw TX ready and pipelined RX debug are distinct inputs, exactly as in the mask. -/
def counterEnable (config : ResolvedConfig) (andInit : Bool) (inputs : Nat → WrapperInput Debug)
    (gateways pipeline : Nat → GatewayInput) : DebugCounter → Option (Nat → Bool)
  | .txctr => some (txctrEnable andInit inputs gateways)
  | .txerrctr => some (txerrctrEnable config.txFrameLength inputs)
  | .txofctr => some (fun time => (pipeline time).txOverflow)
  | .txfullctr => some (fun time => (pipeline time).txAfull)
  | .txvldctr => some (fun time => (inputs time).txValid)
  | .rxctr => some (rxctrEnable andInit pipeline)
  | .rxerrctr => some (rxerrctrEnable config.rxFrameLength pipeline)
  | .rxofctr => some (fun time => (pipeline time).rxOverrun)
  | .rxbadctr => some (fun time => (pipeline time).rxBadFrame)
  | .rxvldctr => some (fun time => rxDebugValid (pipeline time).rxValid)
  | .rxeofctr => some (fun time => (pipeline time).rxEndOfFrame)

theorem counterEnable_isSome (config : ResolvedConfig) (andInit : Bool)
    (inputs : Nat → WrapperInput Debug) (gateways pipeline : Nat → GatewayInput)
    (counter : DebugCounter) :
    (counterEnable config andInit inputs gateways pipeline counter).isSome = true := by
  cases counter <;> rfl

/-! ### Complete resolved build partition -/

inductive DebugBuild where
  | built
  | missingRxValidity
  | rejected
  deriving DecidableEq

def anyCounterEnabled (config : ResolvedConfig) : Bool :=
  allCounters.any (counterEnabled config.debug)

def txErrorLengthAccepted (config : ResolvedConfig) : Bool :=
  !counterEnabled config.debug .txerrctr || decide (0 < config.txFrameLength)

def rxErrorLengthAccepted (config : ResolvedConfig) : Bool :=
  !counterEnabled config.debug .rxerrctr || decide (0 < config.rxFrameLength)

def debugWidthAccepted (config : ResolvedConfig) : Bool :=
  !anyCounterEnabled config || decide (0 < config.debugWidth ∧ config.debugWidth ≤ 32)

def sourceGuardsAccepted (config : ResolvedConfig) : Bool :=
  parentWidthAccepted config.debugWidth && decide (0 ≤ config.inputLatency)

theorem sourceGuardsAccepted_iff (config : ResolvedConfig) :
    sourceGuardsAccepted config = true ↔ 0 < config.debugWidth ∧ 0 ≤ config.inputLatency := by
  simp [sourceGuardsAccepted, parentWidthAccepted]

def debugBuild (config : ResolvedConfig) : DebugBuild :=
  if !sourceGuardsAccepted config then .rejected
  else if txErrorLengthAccepted config && rxErrorLengthAccepted config && debugWidthAccepted config then .built
  else .rejected

theorem debugBuild_built_iff (config : ResolvedConfig) :
    debugBuild config = .built ↔ sourceGuardsAccepted config = true ∧
      (txErrorLengthAccepted config && rxErrorLengthAccepted config && debugWidthAccepted config) = true := by
  unfold debugBuild
  cases sourceGuardsAccepted config <;>
    cases txErrorLengthAccepted config && rxErrorLengthAccepted config && debugWidthAccepted config <;> simp

/-- The historical missing-source classification is unreachable at this pin. -/
theorem debugBuild_missing_iff (config : ResolvedConfig) :
    debugBuild config = .missingRxValidity ↔ False := by
  unfold debugBuild
  split <;> simp_all
  split <;> simp_all

theorem debugBuild_complete (config : ResolvedConfig) :
    debugBuild config = .built ∨ debugBuild config = .rejected := by
  unfold debugBuild
  split <;> simp_all

theorem nonpositive_parent_width_rejected (config : ResolvedConfig)
    (h : config.debugWidth ≤ 0) : debugBuild config = .rejected := by
  have hw : parentWidthAccepted config.debugWidth = false :=
    (parent_width_partition config.debugWidth).1.2 h
  unfold debugBuild sourceGuardsAccepted
  rw [hw]
  simp

theorem negative_latency_rejected (config : ResolvedConfig)
    (h : config.inputLatency < 0) : debugBuild config = .rejected := by
  have hl : decide (0 ≤ config.inputLatency) = false := decide_eq_false (by omega)
  unfold debugBuild sourceGuardsAccepted
  rw [hl]
  simp

theorem built_source_guards (config : ResolvedConfig) (hbuild : debugBuild config = .built) :
    0 < config.debugWidth ∧ 0 ≤ config.inputLatency :=
  (sourceGuardsAccepted_iff config).1 ((debugBuild_built_iff config).1 hbuild).1

def configLatency (config : ResolvedConfig) : Nat := config.inputLatency.toNat

theorem built_latency_resolves (config : ResolvedConfig) (hbuild : debugBuild config = .built) :
    resolveLatency config.inputLatency = .ok (configLatency config) ∧
      (configLatency config : Int) = config.inputLatency :=
  resolveLatency_nonnegative config.inputLatency (built_source_guards config hbuild).2

theorem buildable_selected_counter_drawn (config : ResolvedConfig) (andInit : Bool)
    (inputs : Nat → WrapperInput Debug) (gateways pipeline : Nat → GatewayInput)
    (_hbuild : debugBuild config = .built) (counter : DebugCounter)
    (_hselected : counterEnabled config.debug counter = true) :
    ∃ enable, counterEnable config andInit inputs gateways pipeline counter = some enable := by
  cases counter <;> exact ⟨_, rfl⟩

def cleanDeletes (inputsDriven : List Bool) (anyConnection : Bool) : Bool :=
  inputsDriven.any (fun driven => !driven) || !anyConnection

def portDrivenAfter : DrawResult → Bool
  | .connected => true
  | _ => false

/-- The repaired producer's links drive each selected consumer port. -/
theorem rx_validity_consumers_driven (config : ResolvedConfig) (target : String × Nat)
    (h : target ∈ rxValidityTargets config) :
    portDrivenAfter (drawLink (rxValidityNodes (rxValidityTargets config))
      ⟨"rx_debug_valid", 1, target.1, target.2⟩) = true := by
  rw [requested_rx_links_connected config target h]
  rfl

theorem default_debug_built : debugBuild defaultConfig = .built := by decide

def producibleDebugConfig : ResolvedConfig :=
  ⟨16, 0, ⟨fun _ => true, some (false, false)⟩,
    100, 100, .samples1024, .samples1024, true, true⟩

theorem producible_debug_witness :
    debugBuild producibleDebugConfig = .built ∧
    allCounters.filter (counterEnabled producibleDebugConfig.debug) = producibleCounters ∧
    snapshotExponent producibleDebugConfig.txSnapshot = some 10 ∧
    snapshotExponent producibleDebugConfig.rxSnapshot = some 10 := by decide

theorem enable_all_built : debugBuild enabledRxWitness = .built := by decide

theorem nonpositive_error_length_rejected :
    debugBuild ⟨16, 0, ⟨fun counter => decide (counter = .txerrctr), some (false, false)⟩,
      0, 100, .disabled, .disabled, false, false⟩ = .rejected := by decide

theorem nonpositive_rx_error_length_rejected :
    debugBuild ⟨16, 0, ⟨fun counter => decide (counter = .rxerrctr), some (false, false)⟩,
      100, 0, .disabled, .disabled, false, false⟩ = .rejected := by decide

theorem zero_width_no_counters_rejected :
    debugBuild ⟨0, 0, defaultDebug, 100, 100, .samples1024, .disabled, false, false⟩ = .rejected := by decide

theorem zero_width_rx_request_rejected :
    debugBuild { enabledRxWitness with debugWidth := 0 } = .rejected := by decide

theorem negative_latency_witness_rejected :
    debugBuild ⟨16, -1, defaultDebug, 100, 100, .samples1024, .disabled, false, false⟩ = .rejected := by decide

theorem oversized_debug_width_rejected :
    debugBuild ⟨33, 0, ⟨fun counter => decide (counter = .txofctr), some (false, false)⟩,
      100, 100, .disabled, .disabled, false, false⟩ = .rejected := by decide

/-! ### Source-aligned resets and processor-visible counter registers -/

def counterResetLatency (config : ResolvedConfig) (counter : DebugCounter) : Nat :=
  if counter = .rxctr then configLatency config + 1 else 1

def configuredDebugCount (config : ResolvedConfig) (counter : DebugCounter)
    (resetInit : Bool) (debugReset enable : Nat → Bool) (time : Nat) : Nat :=
  counterRun config.debugWidth.toNat
    (Casper.SoftwareRegister.delay (counterResetLatency config counter) resetInit debugReset) enable time

def configuredDebugCountSpec (config : ResolvedConfig) (counter : DebugCounter)
    (resetInit : Bool) (debugReset enable : Nat → Bool) (time : Nat) : Nat :=
  enabledSinceReset (fun clock => if counterResetLatency config counter ≤ clock then
    debugReset (clock - counterResetLatency config counter) else resetInit) enable time %
      2 ^ config.debugWidth.toNat

theorem configuredDebugCount_contract (config : ResolvedConfig) (counter : DebugCounter)
    (resetInit : Bool) (debugReset enable : Nat → Bool) (time : Nat) :
    configuredDebugCount config counter resetInit debugReset enable time =
      configuredDebugCountSpec config counter resetInit debugReset enable time := by
  have hdelay := funext (Casper.SoftwareRegister.delay_history
    (counterResetLatency config counter) resetInit debugReset)
  unfold configuredDebugCount configuredDebugCountSpec
  rw [hdelay, counterRun_closed]

theorem rx_packet_reset_alignment (config : ResolvedConfig) :
    counterResetLatency config .rxctr = configLatency config + 1 ∧
    counterResetLatency config .txctr = 1 := by simp [counterResetLatency]

theorem configuredDebugCount_reset (config : ResolvedConfig) (counter : DebugCounter)
    (resetInit : Bool) (debugReset enable : Nat → Bool) (clock : Nat)
    (h : debugReset clock = true) :
    configuredDebugCount config counter resetInit debugReset enable
      (clock + counterResetLatency config counter + 1) = 0 := by
  unfold configuredDebugCount
  simp only [counterRun, counterNext]
  rw [Casper.SoftwareRegister.delay_history,
    ite_eq_left (Nat.le_add_left _ _), Nat.add_sub_cancel, h]
  rfl

def counterRegisterOutput (config : ResolvedConfig) (resetInit andInit : Bool)
    (inputs : Nat → WrapperInput Bool) (gateways pipeline : Nat → GatewayInput)
    (counter : DebugCounter) (time : Nat) :
    Option (Option (Casper.SoftwareRegister.Packet Casper.SoftwareRegister.Bits)) :=
  if counterEnabled config.debug counter then
    (counterEnable config andInit inputs gateways pipeline counter).map fun enable =>
      (Casper.SoftwareRegister.runToAt (counterRegisterConfig config.debugWidth.toNat)
        (counterFrames config.debugWidth.toNat
          (configuredDebugCount config counter resetInit (fun clock => (inputs clock).debugRst) enable))
        time).gateway
  else none

theorem counterRegisterOutput_unselected (config : ResolvedConfig) (resetInit andInit : Bool)
    (inputs : Nat → WrapperInput Bool) (gateways pipeline : Nat → GatewayInput)
    (counter : DebugCounter) (time : Nat) (h : counterEnabled config.debug counter = false) :
    counterRegisterOutput config resetInit andInit inputs gateways pipeline counter time = none := by
  simp [counterRegisterOutput, h]

theorem counterRegisterOutput_drawn (config : ResolvedConfig) (resetInit andInit : Bool)
    (inputs : Nat → WrapperInput Bool) (gateways pipeline : Nat → GatewayInput)
    (counter : DebugCounter) (enable : Nat → Bool)
    (hselected : counterEnabled config.debug counter = true)
    (hsource : counterEnable config andInit inputs gateways pipeline counter = some enable) (time : Nat) :
    counterRegisterOutput config resetInit andInit inputs gateways pipeline counter time =
      some (Casper.SoftwareRegister.runToAt (counterRegisterConfig config.debugWidth.toNat)
        (counterFrames config.debugWidth.toNat
          (configuredDebugCount config counter resetInit (fun clock => (inputs clock).debugRst) enable))
        time).gateway := by
  unfold counterRegisterOutput
  rw [ite_eq_left hselected, hsource]
  rfl

theorem counterRegisterOutput_contract (config : ResolvedConfig) (resetInit andInit : Bool)
    (inputs : Nat → WrapperInput Bool) (gateways pipeline : Nat → GatewayInput)
    (counter : DebugCounter) (enable : Nat → Bool)
    (hselected : counterEnabled config.debug counter = true)
    (hsource : counterEnable config andInit inputs gateways pipeline counter = some enable) (sample : Nat) :
    counterRegisterOutput config resetInit andInit inputs gateways pipeline counter (sample + 2) =
      some (some ⟨some sample, Casper.SoftwareRegister.specificationWord
        [counterBits config.debugWidth.toNat
          (configuredDebugCountSpec config counter resetInit (fun clock => (inputs clock).debugRst)
            enable sample)]⟩) := by
  rw [counterRegisterOutput_drawn config resetInit andInit inputs gateways pipeline counter enable
    hselected hsource, counterRegister_delivery, configuredDebugCount_contract]

theorem counterRegisterOutput_value (config : ResolvedConfig) (resetInit andInit : Bool)
    (inputs : Nat → WrapperInput Bool) (gateways pipeline : Nat → GatewayInput)
    (counter : DebugCounter) (enable : Nat → Bool)
    (hselected : counterEnabled config.debug counter = true)
    (hsource : counterEnable config andInit inputs gateways pipeline counter = some enable)
    (hwidth : config.debugWidth.toNat ≤ 32) (sample : Nat) :
    ∃ packet, counterRegisterOutput config resetInit andInit inputs gateways pipeline counter
        (sample + 2) = some (some packet) ∧
      packet.origin = some sample ∧ packet.value.length = 32 ∧
      Casper.SoftwareRegister.unsigned packet.value =
        configuredDebugCountSpec config counter resetInit (fun clock => (inputs clock).debugRst)
          enable sample := by
  obtain ⟨packet, hpacket, horigin, hlength, hvalue⟩ :=
    counterRegister_value config.debugWidth.toNat hwidth
      (configuredDebugCount config counter resetInit (fun clock => (inputs clock).debugRst) enable) sample
  refine ⟨packet, ?_, horigin, hlength, ?_⟩
  · rw [counterRegisterOutput_drawn config resetInit andInit inputs gateways pipeline counter enable
      hselected hsource, hpacket]
  · rw [hvalue, configuredDebugCount_contract, configuredDebugCountSpec, Nat.mod_mod]

/-! ### Full-width TX and RX snapshot input drives -/

structure TxSnapshotDrive where
  linkUp : Bool
  ledTx : Bool
  txFull : Bool
  txOverflow : Bool
  valid : Bool
  endOfFrame : Bool
  destIp : BitVec 32
  writeEnable : Bool
  trigger : Bool
  dataHigh : BitVec 128
  dataNext : BitVec 128
  dataLowHigh : BitVec 128
  dataLow : BitVec 128

def payloadSlice (offset : Nat) (word : BitVec 512) : BitVec 128 :=
  BitVec.extractLsb' (512 - offset - 128) 128 word

/-- CASPER-144: all four banks reconstruct every possible 512-bit payload. -/
theorem payload_slices_full_width (word : BitVec 512) :
    (((payloadSlice 0 word ++ payloadSlice 128 word) ++ payloadSlice 256 word) ++
      payloadSlice 384 word) = word := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [payloadSlice, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  split
  · rename_i h
    simp [h]
  · rename_i h1
    split
    · rename_i h2
      have h3 : 128 + (i - 128) = i := by omega
      simp [h2, h3]
    · rename_i h2
      split
      · rename_i h3
        have h4 : 256 + (i - 128 - 128) = i := by omega
        simp [h3, h4]
      · rename_i h3
        have h4 : i - 128 - 128 - 128 < 128 := by omega
        have h5 : 384 + (i - 128 - 128 - 128) = i := by omega
        simp [h4, h5]

def txSnapshotSample (input : WrapperInput Debug) (pipeline : GatewayInput) : TxSnapshotDrive where
  linkUp := pipeline.ledUp
  ledTx := pipeline.ledTx
  txFull := pipeline.txAfull
  txOverflow := pipeline.txOverflow
  valid := input.txValid
  endOfFrame := input.txEndOfFrame
  destIp := input.txDestIp
  writeEnable := input.txValid
  trigger := input.txValid && input.txEndOfFrame
  dataHigh := payloadSlice 0 input.txData
  dataNext := payloadSlice 128 input.txData
  dataLowHigh := payloadSlice 256 input.txData
  dataLow := payloadSlice 384 input.txData

theorem txSnapshot_payload_exact (input : WrapperInput Debug) (pipeline : GatewayInput) :
    ((((txSnapshotSample input pipeline).dataHigh ++ (txSnapshotSample input pipeline).dataNext) ++
      (txSnapshotSample input pipeline).dataLowHigh) ++ (txSnapshotSample input pipeline).dataLow) = input.txData :=
  payload_slices_full_width input.txData

def txSnapshotDrive (initial : TxSnapshotDrive) (inputs : Nat → WrapperInput Debug)
    (pipeline : Nat → GatewayInput) (time : Nat) : TxSnapshotDrive :=
  Casper.SoftwareRegister.delay 1 initial (fun clock => txSnapshotSample (inputs clock) (pipeline clock)) time

theorem txSnapshotDrive_history (initial : TxSnapshotDrive) (inputs : Nat → WrapperInput Debug)
    (pipeline : Nat → GatewayInput) (time : Nat) :
    txSnapshotDrive initial inputs pipeline time =
      if 1 ≤ time then txSnapshotSample (inputs (time - 1)) (pipeline (time - 1)) else initial :=
  Casper.SoftwareRegister.delay_history 1 initial (fun clock => txSnapshotSample (inputs clock) (pipeline clock)) time

theorem txSnapshotDrive_startup (initial : TxSnapshotDrive) (inputs : Nat → WrapperInput Debug)
    (pipeline : Nat → GatewayInput) : txSnapshotDrive initial inputs pipeline 0 = initial := rfl

theorem txSnapshotDrive_delivery (initial : TxSnapshotDrive) (inputs : Nat → WrapperInput Debug)
    (pipeline : Nat → GatewayInput) (sample : Nat) :
    txSnapshotDrive initial inputs pipeline (sample + 1) = txSnapshotSample (inputs sample) (pipeline sample) := by
  rw [txSnapshotDrive_history, ite_eq_left (Nat.le_add_left 1 sample), Nat.add_sub_cancel]

theorem txSnapshot_pipeline_delivery (initial : TxSnapshotDrive)
    (inputs : Nat → WrapperInput Debug) (latency : Nat) (registers : RegisterState GatewayInput)
    (gateways : Nat → GatewayInput) (sample : Nat) :
    txSnapshotDrive initial inputs (receiveOutput latency registers gateways) (sample + latency + 1) =
      txSnapshotSample (inputs (sample + latency)) (gateways sample) := by
  rw [txSnapshotDrive_history, ite_eq_left (Nat.le_add_left 1 (sample + latency)),
    Nat.add_sub_cancel, receiveOutput_delivery]

def txSnapshotSources : List String :=
  ["tx_data", "pipeline_led_up", "pipeline_led_tx", "pipeline_tx_afull",
    "pipeline_tx_overflow", "tx_valid", "tx_end_of_frame", "tx_dest_ip"]

theorem txSnapshot_sources_present :
    txSnapshotSources.all (fun name => decide (name ∈ topNodeNames)) = true := by decide

structure RxSnapshotDrive where
  linkUp : Bool
  ledRx : Bool
  valid : Bool
  endOfFrame : Bool
  badFrame : Bool
  overrun : Bool
  sourceIp : Option (BitVec 32)
  destinationIp : Option (BitVec 32)
  writeEnable : Bool
  trigger : Bool
  dataHigh : BitVec 128
  dataNext : BitVec 128
  dataLowHigh : BitVec 128
  dataLow : BitVec 128

def rxSnapshotSample (config : ResolvedConfig) (pipeline : GatewayInput) : RxSnapshotDrive where
  linkUp := pipeline.ledUp
  ledRx := pipeline.ledRx
  valid := rxDebugValid pipeline.rxValid
  endOfFrame := pipeline.rxEndOfFrame
  badFrame := pipeline.rxBadFrame
  overrun := pipeline.rxOverrun
  sourceIp := if config.rxSourceIP then some pipeline.rxSourceIp else none
  destinationIp := if config.rxDestinationIP then some pipeline.rxDestIp else none
  writeEnable := rxDebugValid pipeline.rxValid
  trigger := rxDebugValid pipeline.rxValid && pipeline.rxEndOfFrame
  dataHigh := payloadSlice 0 pipeline.rxData
  dataNext := payloadSlice 128 pipeline.rxData
  dataLowHigh := payloadSlice 256 pipeline.rxData
  dataLow := payloadSlice 384 pipeline.rxData

theorem rxSnapshot_payload_exact (config : ResolvedConfig) (pipeline : GatewayInput) :
    ((((rxSnapshotSample config pipeline).dataHigh ++ (rxSnapshotSample config pipeline).dataNext) ++
      (rxSnapshotSample config pipeline).dataLowHigh) ++ (rxSnapshotSample config pipeline).dataLow) = pipeline.rxData :=
  payload_slices_full_width pipeline.rxData

theorem rxSnapshot_validity_contract (config : ResolvedConfig) (pipeline : GatewayInput) :
    (rxSnapshotSample config pipeline).valid = rxDebugValid pipeline.rxValid ∧
    (rxSnapshotSample config pipeline).writeEnable = rxDebugValid pipeline.rxValid ∧
    (rxSnapshotSample config pipeline).trigger = (rxDebugValid pipeline.rxValid && pipeline.rxEndOfFrame) :=
  ⟨rfl, rfl, rfl⟩

def rxSnapshotDrive (config : ResolvedConfig) (initial : RxSnapshotDrive)
    (pipeline : Nat → GatewayInput) (time : Nat) : RxSnapshotDrive :=
  Casper.SoftwareRegister.delay 1 initial (fun clock => rxSnapshotSample config (pipeline clock)) time

theorem rxSnapshotDrive_history (config : ResolvedConfig) (initial : RxSnapshotDrive)
    (pipeline : Nat → GatewayInput) (time : Nat) :
    rxSnapshotDrive config initial pipeline time =
      if 1 ≤ time then rxSnapshotSample config (pipeline (time - 1)) else initial :=
  Casper.SoftwareRegister.delay_history 1 initial (fun clock => rxSnapshotSample config (pipeline clock)) time

theorem rxSnapshot_pipeline_delivery (config : ResolvedConfig) (initial : RxSnapshotDrive)
    (latency : Nat) (registers : RegisterState GatewayInput) (gateways : Nat → GatewayInput) (sample : Nat) :
    rxSnapshotDrive config initial (receiveOutput latency registers gateways) (sample + latency + 1) =
      rxSnapshotSample config (gateways sample) := by
  rw [rxSnapshotDrive_history, ite_eq_left (Nat.le_add_left 1 (sample + latency)),
    Nat.add_sub_cancel, receiveOutput_delivery]

/-! ### Complete observation at the configured input-pipeline latency -/

structure DebugObservation where
  counters : DebugCounter → Option (Option (Casper.SoftwareRegister.Packet Casper.SoftwareRegister.Bits))
  txSnapshot : Option TxSnapshotDrive
  rxSnapshot : Option RxSnapshotDrive

def debugRun (config : ResolvedConfig) (resetInit andInit : Bool)
    (txInitial : TxSnapshotDrive) (rxInitial : RxSnapshotDrive) (registers : RegisterState GatewayInput)
    (gateways : Nat → GatewayInput) (inputs : Nat → WrapperInput Bool) (time : Nat) : Option DebugObservation :=
  if debugBuild config = .built then
    some ⟨fun counter => counterRegisterOutput config resetInit andInit inputs gateways
        (receiveOutput (configLatency config) registers gateways) counter time,
      if snapshotEnabled config.txSnapshot then
        some (txSnapshotDrive txInitial inputs (receiveOutput (configLatency config) registers gateways) time)
      else none,
      if snapshotEnabled config.rxSnapshot then
        some (rxSnapshotDrive config rxInitial (receiveOutput (configLatency config) registers gateways) time)
      else none⟩
  else none

theorem debugRun_built (config : ResolvedConfig) (resetInit andInit : Bool)
    (txInitial : TxSnapshotDrive) (rxInitial : RxSnapshotDrive) (registers : RegisterState GatewayInput)
    (gateways : Nat → GatewayInput) (inputs : Nat → WrapperInput Bool) (time : Nat)
    (hbuild : debugBuild config = .built) :
    debugRun config resetInit andInit txInitial rxInitial registers gateways inputs time =
      some ⟨fun counter => counterRegisterOutput config resetInit andInit inputs gateways
          (receiveOutput (configLatency config) registers gateways) counter time,
        if snapshotEnabled config.txSnapshot then
          some (txSnapshotDrive txInitial inputs (receiveOutput (configLatency config) registers gateways) time)
        else none,
        if snapshotEnabled config.rxSnapshot then
          some (rxSnapshotDrive config rxInitial (receiveOutput (configLatency config) registers gateways) time)
        else none⟩ := by
  unfold debugRun
  rw [ite_eq_left hbuild]

theorem debugRun_txSnapshot_delivery (config : ResolvedConfig) (resetInit andInit : Bool)
    (txInitial : TxSnapshotDrive) (rxInitial : RxSnapshotDrive) (registers : RegisterState GatewayInput)
    (gateways : Nat → GatewayInput) (inputs : Nat → WrapperInput Bool)
    (hbuild : debugBuild config = .built) (hsnap : snapshotEnabled config.txSnapshot = true) (sample : Nat) :
    ∃ observation, debugRun config resetInit andInit txInitial rxInitial registers gateways inputs
        (sample + configLatency config + 1) = some observation ∧
      observation.txSnapshot = some (txSnapshotSample (inputs (sample + configLatency config)) (gateways sample)) := by
  refine ⟨_, debugRun_built config resetInit andInit txInitial rxInitial registers gateways inputs
    (sample + configLatency config + 1) hbuild, ?_⟩
  dsimp only
  rw [ite_eq_left hsnap, txSnapshot_pipeline_delivery]

theorem debugRun_rxSnapshot_delivery (config : ResolvedConfig) (resetInit andInit : Bool)
    (txInitial : TxSnapshotDrive) (rxInitial : RxSnapshotDrive) (registers : RegisterState GatewayInput)
    (gateways : Nat → GatewayInput) (inputs : Nat → WrapperInput Bool)
    (hbuild : debugBuild config = .built) (hsnap : snapshotEnabled config.rxSnapshot = true) (sample : Nat) :
    ∃ observation, debugRun config resetInit andInit txInitial rxInitial registers gateways inputs
        (sample + configLatency config + 1) = some observation ∧
      observation.rxSnapshot = some (rxSnapshotSample config (gateways sample)) := by
  refine ⟨_, debugRun_built config resetInit andInit txInitial rxInitial registers gateways inputs
    (sample + configLatency config + 1) hbuild, ?_⟩
  dsimp only
  rw [ite_eq_left hsnap, rxSnapshot_pipeline_delivery]

theorem debugRun_source_rejected (config : ResolvedConfig) (resetInit andInit : Bool)
    (txInitial : TxSnapshotDrive) (rxInitial : RxSnapshotDrive) (registers : RegisterState GatewayInput)
    (gateways : Nat → GatewayInput) (inputs : Nat → WrapperInput Bool) (time : Nat)
    (h : config.debugWidth ≤ 0 ∨ config.inputLatency < 0) :
    debugRun config resetInit andInit txInitial rxInitial registers gateways inputs time = none := by
  have hrej : debugBuild config = .rejected := by
    rcases h with h | h
    · exact nonpositive_parent_width_rejected config h
    · exact negative_latency_rejected config h
  simp [debugRun, hrej]

/-! ### Complete generated graph, including optional instrumentation

The generated side uses the mask's drawing helpers. The required side is an
independent, expanded port-by-port inventory. Equality is proved for every menu
selection; removing a generated wire or a generated node breaks these proofs.
The static graph contract separately covers assertions, gateways, terminators,
all public ports and every incoming pipeline path.
-/

def counterName : DebugCounter → String
  | .txctr => "txctr"
  | .txerrctr => "txerrctr"
  | .txofctr => "txofctr"
  | .txfullctr => "txfullctr"
  | .txvldctr => "txvldctr"
  | .rxctr => "rxctr"
  | .rxerrctr => "rxerrctr"
  | .rxofctr => "rxofctr"
  | .rxbadctr => "rxbadctr"
  | .rxvldctr => "rxvldctr"
  | .rxeofctr => "rxeofctr"

def generatedCounterNodes (counter : DebugCounter) : List String :=
  let name := counterName counter
  [name ++ "_del", name, name ++ "_ctr"] ++
    match counter with
    | .txctr | .rxctr => [name ++ "_and"]
    | .txerrctr | .rxerrctr => [name ++ "_errchk", name ++ "_nobad"]
    | _ => []

def generatedCounterWires (counter : DebugCounter) : List SourceWire :=
  let name := counterName counter
  [⟨"debug_rst", 1, name ++ "_del", 1⟩,
   ⟨name ++ "_del", 1, name ++ "_ctr", 1⟩,
   ⟨name ++ "_ctr", 1, name, 1⟩] ++
  match counter with
  | .txctr | .rxctr =>
      ((counterSources counter).zipIdx.map fun pair =>
        ⟨pair.1, 1, name ++ "_and", pair.2 + 1⟩) ++
        [⟨name ++ "_and", 1, name ++ "_ctr", 2⟩]
  | .txerrctr | .rxerrctr =>
      ((counterSources counter).zipIdx.map fun pair =>
        ⟨pair.1, 1, name ++ "_errchk", pair.2 + 1⟩) ++
        [⟨name ++ "_nobad", 1, name ++ "_errchk", 3⟩,
         ⟨name ++ "_errchk", 1, name ++ "_ctr", 2⟩]
  | _ => (counterSources counter).map fun source => ⟨source, 1, name ++ "_ctr", 2⟩

def requiredCounterNodes : DebugCounter → List String
  | .txctr => ["txctr_del", "txctr", "txctr_ctr", "txctr_and"]
  | .txerrctr => ["txerrctr_del", "txerrctr", "txerrctr_ctr", "txerrctr_errchk", "txerrctr_nobad"]
  | .txofctr => ["txofctr_del", "txofctr", "txofctr_ctr"]
  | .txfullctr => ["txfullctr_del", "txfullctr", "txfullctr_ctr"]
  | .txvldctr => ["txvldctr_del", "txvldctr", "txvldctr_ctr"]
  | .rxctr => ["rxctr_del", "rxctr", "rxctr_ctr", "rxctr_and"]
  | .rxerrctr => ["rxerrctr_del", "rxerrctr", "rxerrctr_ctr", "rxerrctr_errchk", "rxerrctr_nobad"]
  | .rxofctr => ["rxofctr_del", "rxofctr", "rxofctr_ctr"]
  | .rxbadctr => ["rxbadctr_del", "rxbadctr", "rxbadctr_ctr"]
  | .rxvldctr => ["rxvldctr_del", "rxvldctr", "rxvldctr_ctr"]
  | .rxeofctr => ["rxeofctr_del", "rxeofctr", "rxeofctr_ctr"]

def requiredCounterWires : DebugCounter → List SourceWire
  | .txctr => [
    ⟨"debug_rst", 1, "txctr_del", 1⟩,
    ⟨"txctr_del", 1, "txctr_ctr", 1⟩,
    ⟨"txctr_ctr", 1, "txctr", 1⟩,
    ⟨"tx_end_of_frame", 1, "txctr_and", 1⟩,
    ⟨"tx_valid", 1, "txctr_and", 2⟩,
    ⟨"xps_library_IO_onehundred_gbe_tx_overflow", 1, "txctr_and", 3⟩,
    ⟨"txctr_and", 1, "txctr_ctr", 2⟩]
  | .txerrctr => [
    ⟨"debug_rst", 1, "txerrctr_del", 1⟩,
    ⟨"txerrctr_del", 1, "txerrctr_ctr", 1⟩,
    ⟨"txerrctr_ctr", 1, "txerrctr", 1⟩,
    ⟨"tx_valid", 1, "txerrctr_errchk", 1⟩,
    ⟨"tx_end_of_frame", 1, "txerrctr_errchk", 2⟩,
    ⟨"txerrctr_nobad", 1, "txerrctr_errchk", 3⟩,
    ⟨"txerrctr_errchk", 1, "txerrctr_ctr", 2⟩]
  | .txofctr => [
    ⟨"debug_rst", 1, "txofctr_del", 1⟩,
    ⟨"txofctr_del", 1, "txofctr_ctr", 1⟩,
    ⟨"txofctr_ctr", 1, "txofctr", 1⟩,
    ⟨"pipeline_tx_overflow", 1, "txofctr_ctr", 2⟩]
  | .txfullctr => [
    ⟨"debug_rst", 1, "txfullctr_del", 1⟩,
    ⟨"txfullctr_del", 1, "txfullctr_ctr", 1⟩,
    ⟨"txfullctr_ctr", 1, "txfullctr", 1⟩,
    ⟨"pipeline_tx_afull", 1, "txfullctr_ctr", 2⟩]
  | .txvldctr => [
    ⟨"debug_rst", 1, "txvldctr_del", 1⟩,
    ⟨"txvldctr_del", 1, "txvldctr_ctr", 1⟩,
    ⟨"txvldctr_ctr", 1, "txvldctr", 1⟩,
    ⟨"tx_valid", 1, "txvldctr_ctr", 2⟩]
  | .rxctr => [
    ⟨"debug_rst", 1, "rxctr_del", 1⟩,
    ⟨"rxctr_del", 1, "rxctr_ctr", 1⟩,
    ⟨"rxctr_ctr", 1, "rxctr", 1⟩,
    ⟨"pipeline_rx_end_of_frame", 1, "rxctr_and", 1⟩,
    ⟨"rx_debug_valid", 1, "rxctr_and", 2⟩,
    ⟨"rxctr_and", 1, "rxctr_ctr", 2⟩]
  | .rxerrctr => [
    ⟨"debug_rst", 1, "rxerrctr_del", 1⟩,
    ⟨"rxerrctr_del", 1, "rxerrctr_ctr", 1⟩,
    ⟨"rxerrctr_ctr", 1, "rxerrctr", 1⟩,
    ⟨"rx_debug_valid", 1, "rxerrctr_errchk", 1⟩,
    ⟨"pipeline_rx_end_of_frame", 1, "rxerrctr_errchk", 2⟩,
    ⟨"rxerrctr_nobad", 1, "rxerrctr_errchk", 3⟩,
    ⟨"rxerrctr_errchk", 1, "rxerrctr_ctr", 2⟩]
  | .rxofctr => [
    ⟨"debug_rst", 1, "rxofctr_del", 1⟩,
    ⟨"rxofctr_del", 1, "rxofctr_ctr", 1⟩,
    ⟨"rxofctr_ctr", 1, "rxofctr", 1⟩,
    ⟨"pipeline_rx_overrun", 1, "rxofctr_ctr", 2⟩]
  | .rxbadctr => [
    ⟨"debug_rst", 1, "rxbadctr_del", 1⟩,
    ⟨"rxbadctr_del", 1, "rxbadctr_ctr", 1⟩,
    ⟨"rxbadctr_ctr", 1, "rxbadctr", 1⟩,
    ⟨"pipeline_rx_bad_frame", 1, "rxbadctr_ctr", 2⟩]
  | .rxvldctr => [
    ⟨"debug_rst", 1, "rxvldctr_del", 1⟩,
    ⟨"rxvldctr_del", 1, "rxvldctr_ctr", 1⟩,
    ⟨"rxvldctr_ctr", 1, "rxvldctr", 1⟩,
    ⟨"rx_debug_valid", 1, "rxvldctr_ctr", 2⟩]
  | .rxeofctr => [
    ⟨"debug_rst", 1, "rxeofctr_del", 1⟩,
    ⟨"rxeofctr_del", 1, "rxeofctr_ctr", 1⟩,
    ⟨"rxeofctr_ctr", 1, "rxeofctr", 1⟩,
    ⟨"pipeline_rx_end_of_frame", 1, "rxeofctr_ctr", 2⟩]

theorem counter_graph_contract (counter : DebugCounter) :
    generatedCounterNodes counter = requiredCounterNodes counter ∧
    generatedCounterWires counter = requiredCounterWires counter := by
  cases counter <;> constructor <;> rfl

def snapshotBankNames (rx : Bool) : List String :=
  if rx then ["rxs1", "rxs2", "rxs4", "rxs5"] else ["txs1", "txs2", "txs3", "txs4"]

def snapshotMetadataSources (rx sourceIP destinationIP : Bool) : List String :=
  if rx then
    ["pipeline_led_up", "pipeline_led_rx", "rx_debug_valid"] ++
    (if sourceIP != destinationIP then
      [if sourceIP then "pipeline_rx_source_ip" else "pipeline_rx_dest_ip"] else []) ++
    ["pipeline_rx_end_of_frame", "pipeline_rx_bad_frame", "pipeline_rx_overrun", "rx_debug_valid"]
  else ["pipeline_led_up", "pipeline_led_tx", "pipeline_tx_afull", "pipeline_tx_overflow",
    "tx_valid", "tx_end_of_frame", "tx_dest_ip", "tx_valid"]

def generatedSnapshotNodes (rx sourceIP destinationIP : Bool) : List String :=
  let stem := if rx then "rxs" else "txs"
  [stem ++ "0", stem ++ "_exp_del", stem ++ "_exp", stem ++ "nap_and"] ++
    snapshotBankNames rx ++
    ((snapshotMetadataSources rx sourceIP destinationIP).zipIdx.map fun pair =>
      stem ++ "_" ++ toString (pair.2 + 1) ++ "_del") ++
    (if rx && sourceIP && destinationIP then ["rxs3", "rxs3_del0", "rxs3_del1"] else [])

def generatedSnapshotWires (rx sourceIP destinationIP : Bool) : List SourceWire :=
  let stem := if rx then "rxs" else "txs"
  let sources := snapshotMetadataSources rx sourceIP destinationIP
  let we := stem ++ "_" ++ toString sources.length ++ "_del"
  [⟨if rx then "pipeline_rx_data" else "tx_data", 1, stem ++ "_exp_del", 1⟩,
   ⟨stem ++ "_exp_del", 1, stem ++ "_exp", 1⟩] ++
  (sources.zipIdx.flatMap fun pair =>
    let name := stem ++ "_" ++ toString (pair.2 + 1) ++ "_del"
    [⟨pair.1, 1, name, 1⟩, ⟨name, 1, stem ++ "0", pair.2 + 1⟩]) ++
  [⟨if rx then "rx_debug_valid" else "tx_valid", 1, stem ++ "nap_and", 1⟩,
   ⟨if rx then "pipeline_rx_end_of_frame" else "tx_end_of_frame", 1, stem ++ "nap_and", 2⟩,
   ⟨stem ++ "nap_and", 1, stem ++ "0", sources.length + 1⟩] ++
  ((snapshotBankNames rx).zipIdx.flatMap fun pair =>
    [⟨stem ++ "_exp", pair.2 + 1, pair.1, 1⟩,
     ⟨we, 1, pair.1, 2⟩, ⟨stem ++ "nap_and", 1, pair.1, 3⟩,
     ⟨stem ++ "0", 1, pair.1, 4⟩]) ++
  (if rx && sourceIP && destinationIP then
    [⟨"pipeline_rx_source_ip", 1, "rxs3_del0", 1⟩,
     ⟨"rxs3_del0", 1, "rxs3", 1⟩,
     ⟨"pipeline_rx_dest_ip", 1, "rxs3_del1", 1⟩,
     ⟨"rxs3_del1", 1, "rxs3", 2⟩,
     ⟨we, 1, "rxs3", 3⟩, ⟨"rxsnap_and", 1, "rxs3", 4⟩,
     ⟨"rxs0", 1, "rxs3", 5⟩] else [])

def requiredSnapshotNodes : Bool → Bool → Bool → List String
  | false, _, _ => ["txs0", "txs_exp_del", "txs_exp", "txsnap_and", "txs1", "txs2", "txs3", "txs4", "txs_1_del", "txs_2_del", "txs_3_del", "txs_4_del", "txs_5_del", "txs_6_del", "txs_7_del", "txs_8_del"]
  | true, false, false => ["rxs0", "rxs_exp_del", "rxs_exp", "rxsnap_and", "rxs1", "rxs2", "rxs4", "rxs5", "rxs_1_del", "rxs_2_del", "rxs_3_del", "rxs_4_del", "rxs_5_del", "rxs_6_del", "rxs_7_del"]
  | true, false, true => ["rxs0", "rxs_exp_del", "rxs_exp", "rxsnap_and", "rxs1", "rxs2", "rxs4", "rxs5", "rxs_1_del", "rxs_2_del", "rxs_3_del", "rxs_4_del", "rxs_5_del", "rxs_6_del", "rxs_7_del", "rxs_8_del"]
  | true, true, false => ["rxs0", "rxs_exp_del", "rxs_exp", "rxsnap_and", "rxs1", "rxs2", "rxs4", "rxs5", "rxs_1_del", "rxs_2_del", "rxs_3_del", "rxs_4_del", "rxs_5_del", "rxs_6_del", "rxs_7_del", "rxs_8_del"]
  | true, true, true => ["rxs0", "rxs_exp_del", "rxs_exp", "rxsnap_and", "rxs1", "rxs2", "rxs4", "rxs5", "rxs_1_del", "rxs_2_del", "rxs_3_del", "rxs_4_del", "rxs_5_del", "rxs_6_del", "rxs_7_del", "rxs3", "rxs3_del0", "rxs3_del1"]

def requiredSnapshotWires : Bool → Bool → Bool → List SourceWire
  | false, _, _ => [
    ⟨"tx_data", 1, "txs_exp_del", 1⟩,
    ⟨"txs_exp_del", 1, "txs_exp", 1⟩,
    ⟨"pipeline_led_up", 1, "txs_1_del", 1⟩,
    ⟨"txs_1_del", 1, "txs0", 1⟩,
    ⟨"pipeline_led_tx", 1, "txs_2_del", 1⟩,
    ⟨"txs_2_del", 1, "txs0", 2⟩,
    ⟨"pipeline_tx_afull", 1, "txs_3_del", 1⟩,
    ⟨"txs_3_del", 1, "txs0", 3⟩,
    ⟨"pipeline_tx_overflow", 1, "txs_4_del", 1⟩,
    ⟨"txs_4_del", 1, "txs0", 4⟩,
    ⟨"tx_valid", 1, "txs_5_del", 1⟩,
    ⟨"txs_5_del", 1, "txs0", 5⟩,
    ⟨"tx_end_of_frame", 1, "txs_6_del", 1⟩,
    ⟨"txs_6_del", 1, "txs0", 6⟩,
    ⟨"tx_dest_ip", 1, "txs_7_del", 1⟩,
    ⟨"txs_7_del", 1, "txs0", 7⟩,
    ⟨"tx_valid", 1, "txs_8_del", 1⟩,
    ⟨"txs_8_del", 1, "txs0", 8⟩,
    ⟨"tx_valid", 1, "txsnap_and", 1⟩,
    ⟨"tx_end_of_frame", 1, "txsnap_and", 2⟩,
    ⟨"txsnap_and", 1, "txs0", 9⟩,
    ⟨"txs_exp", 1, "txs1", 1⟩,
    ⟨"txs_8_del", 1, "txs1", 2⟩,
    ⟨"txsnap_and", 1, "txs1", 3⟩,
    ⟨"txs0", 1, "txs1", 4⟩,
    ⟨"txs_exp", 2, "txs2", 1⟩,
    ⟨"txs_8_del", 1, "txs2", 2⟩,
    ⟨"txsnap_and", 1, "txs2", 3⟩,
    ⟨"txs0", 1, "txs2", 4⟩,
    ⟨"txs_exp", 3, "txs3", 1⟩,
    ⟨"txs_8_del", 1, "txs3", 2⟩,
    ⟨"txsnap_and", 1, "txs3", 3⟩,
    ⟨"txs0", 1, "txs3", 4⟩,
    ⟨"txs_exp", 4, "txs4", 1⟩,
    ⟨"txs_8_del", 1, "txs4", 2⟩,
    ⟨"txsnap_and", 1, "txs4", 3⟩,
    ⟨"txs0", 1, "txs4", 4⟩]
  | true, false, false => [
    ⟨"pipeline_rx_data", 1, "rxs_exp_del", 1⟩,
    ⟨"rxs_exp_del", 1, "rxs_exp", 1⟩,
    ⟨"pipeline_led_up", 1, "rxs_1_del", 1⟩,
    ⟨"rxs_1_del", 1, "rxs0", 1⟩,
    ⟨"pipeline_led_rx", 1, "rxs_2_del", 1⟩,
    ⟨"rxs_2_del", 1, "rxs0", 2⟩,
    ⟨"rx_debug_valid", 1, "rxs_3_del", 1⟩,
    ⟨"rxs_3_del", 1, "rxs0", 3⟩,
    ⟨"pipeline_rx_end_of_frame", 1, "rxs_4_del", 1⟩,
    ⟨"rxs_4_del", 1, "rxs0", 4⟩,
    ⟨"pipeline_rx_bad_frame", 1, "rxs_5_del", 1⟩,
    ⟨"rxs_5_del", 1, "rxs0", 5⟩,
    ⟨"pipeline_rx_overrun", 1, "rxs_6_del", 1⟩,
    ⟨"rxs_6_del", 1, "rxs0", 6⟩,
    ⟨"rx_debug_valid", 1, "rxs_7_del", 1⟩,
    ⟨"rxs_7_del", 1, "rxs0", 7⟩,
    ⟨"rx_debug_valid", 1, "rxsnap_and", 1⟩,
    ⟨"pipeline_rx_end_of_frame", 1, "rxsnap_and", 2⟩,
    ⟨"rxsnap_and", 1, "rxs0", 8⟩,
    ⟨"rxs_exp", 1, "rxs1", 1⟩,
    ⟨"rxs_7_del", 1, "rxs1", 2⟩,
    ⟨"rxsnap_and", 1, "rxs1", 3⟩,
    ⟨"rxs0", 1, "rxs1", 4⟩,
    ⟨"rxs_exp", 2, "rxs2", 1⟩,
    ⟨"rxs_7_del", 1, "rxs2", 2⟩,
    ⟨"rxsnap_and", 1, "rxs2", 3⟩,
    ⟨"rxs0", 1, "rxs2", 4⟩,
    ⟨"rxs_exp", 3, "rxs4", 1⟩,
    ⟨"rxs_7_del", 1, "rxs4", 2⟩,
    ⟨"rxsnap_and", 1, "rxs4", 3⟩,
    ⟨"rxs0", 1, "rxs4", 4⟩,
    ⟨"rxs_exp", 4, "rxs5", 1⟩,
    ⟨"rxs_7_del", 1, "rxs5", 2⟩,
    ⟨"rxsnap_and", 1, "rxs5", 3⟩,
    ⟨"rxs0", 1, "rxs5", 4⟩]
  | true, false, true => [
    ⟨"pipeline_rx_data", 1, "rxs_exp_del", 1⟩,
    ⟨"rxs_exp_del", 1, "rxs_exp", 1⟩,
    ⟨"pipeline_led_up", 1, "rxs_1_del", 1⟩,
    ⟨"rxs_1_del", 1, "rxs0", 1⟩,
    ⟨"pipeline_led_rx", 1, "rxs_2_del", 1⟩,
    ⟨"rxs_2_del", 1, "rxs0", 2⟩,
    ⟨"rx_debug_valid", 1, "rxs_3_del", 1⟩,
    ⟨"rxs_3_del", 1, "rxs0", 3⟩,
    ⟨"pipeline_rx_dest_ip", 1, "rxs_4_del", 1⟩,
    ⟨"rxs_4_del", 1, "rxs0", 4⟩,
    ⟨"pipeline_rx_end_of_frame", 1, "rxs_5_del", 1⟩,
    ⟨"rxs_5_del", 1, "rxs0", 5⟩,
    ⟨"pipeline_rx_bad_frame", 1, "rxs_6_del", 1⟩,
    ⟨"rxs_6_del", 1, "rxs0", 6⟩,
    ⟨"pipeline_rx_overrun", 1, "rxs_7_del", 1⟩,
    ⟨"rxs_7_del", 1, "rxs0", 7⟩,
    ⟨"rx_debug_valid", 1, "rxs_8_del", 1⟩,
    ⟨"rxs_8_del", 1, "rxs0", 8⟩,
    ⟨"rx_debug_valid", 1, "rxsnap_and", 1⟩,
    ⟨"pipeline_rx_end_of_frame", 1, "rxsnap_and", 2⟩,
    ⟨"rxsnap_and", 1, "rxs0", 9⟩,
    ⟨"rxs_exp", 1, "rxs1", 1⟩,
    ⟨"rxs_8_del", 1, "rxs1", 2⟩,
    ⟨"rxsnap_and", 1, "rxs1", 3⟩,
    ⟨"rxs0", 1, "rxs1", 4⟩,
    ⟨"rxs_exp", 2, "rxs2", 1⟩,
    ⟨"rxs_8_del", 1, "rxs2", 2⟩,
    ⟨"rxsnap_and", 1, "rxs2", 3⟩,
    ⟨"rxs0", 1, "rxs2", 4⟩,
    ⟨"rxs_exp", 3, "rxs4", 1⟩,
    ⟨"rxs_8_del", 1, "rxs4", 2⟩,
    ⟨"rxsnap_and", 1, "rxs4", 3⟩,
    ⟨"rxs0", 1, "rxs4", 4⟩,
    ⟨"rxs_exp", 4, "rxs5", 1⟩,
    ⟨"rxs_8_del", 1, "rxs5", 2⟩,
    ⟨"rxsnap_and", 1, "rxs5", 3⟩,
    ⟨"rxs0", 1, "rxs5", 4⟩]
  | true, true, false => [
    ⟨"pipeline_rx_data", 1, "rxs_exp_del", 1⟩,
    ⟨"rxs_exp_del", 1, "rxs_exp", 1⟩,
    ⟨"pipeline_led_up", 1, "rxs_1_del", 1⟩,
    ⟨"rxs_1_del", 1, "rxs0", 1⟩,
    ⟨"pipeline_led_rx", 1, "rxs_2_del", 1⟩,
    ⟨"rxs_2_del", 1, "rxs0", 2⟩,
    ⟨"rx_debug_valid", 1, "rxs_3_del", 1⟩,
    ⟨"rxs_3_del", 1, "rxs0", 3⟩,
    ⟨"pipeline_rx_source_ip", 1, "rxs_4_del", 1⟩,
    ⟨"rxs_4_del", 1, "rxs0", 4⟩,
    ⟨"pipeline_rx_end_of_frame", 1, "rxs_5_del", 1⟩,
    ⟨"rxs_5_del", 1, "rxs0", 5⟩,
    ⟨"pipeline_rx_bad_frame", 1, "rxs_6_del", 1⟩,
    ⟨"rxs_6_del", 1, "rxs0", 6⟩,
    ⟨"pipeline_rx_overrun", 1, "rxs_7_del", 1⟩,
    ⟨"rxs_7_del", 1, "rxs0", 7⟩,
    ⟨"rx_debug_valid", 1, "rxs_8_del", 1⟩,
    ⟨"rxs_8_del", 1, "rxs0", 8⟩,
    ⟨"rx_debug_valid", 1, "rxsnap_and", 1⟩,
    ⟨"pipeline_rx_end_of_frame", 1, "rxsnap_and", 2⟩,
    ⟨"rxsnap_and", 1, "rxs0", 9⟩,
    ⟨"rxs_exp", 1, "rxs1", 1⟩,
    ⟨"rxs_8_del", 1, "rxs1", 2⟩,
    ⟨"rxsnap_and", 1, "rxs1", 3⟩,
    ⟨"rxs0", 1, "rxs1", 4⟩,
    ⟨"rxs_exp", 2, "rxs2", 1⟩,
    ⟨"rxs_8_del", 1, "rxs2", 2⟩,
    ⟨"rxsnap_and", 1, "rxs2", 3⟩,
    ⟨"rxs0", 1, "rxs2", 4⟩,
    ⟨"rxs_exp", 3, "rxs4", 1⟩,
    ⟨"rxs_8_del", 1, "rxs4", 2⟩,
    ⟨"rxsnap_and", 1, "rxs4", 3⟩,
    ⟨"rxs0", 1, "rxs4", 4⟩,
    ⟨"rxs_exp", 4, "rxs5", 1⟩,
    ⟨"rxs_8_del", 1, "rxs5", 2⟩,
    ⟨"rxsnap_and", 1, "rxs5", 3⟩,
    ⟨"rxs0", 1, "rxs5", 4⟩]
  | true, true, true => [
    ⟨"pipeline_rx_data", 1, "rxs_exp_del", 1⟩,
    ⟨"rxs_exp_del", 1, "rxs_exp", 1⟩,
    ⟨"pipeline_led_up", 1, "rxs_1_del", 1⟩,
    ⟨"rxs_1_del", 1, "rxs0", 1⟩,
    ⟨"pipeline_led_rx", 1, "rxs_2_del", 1⟩,
    ⟨"rxs_2_del", 1, "rxs0", 2⟩,
    ⟨"rx_debug_valid", 1, "rxs_3_del", 1⟩,
    ⟨"rxs_3_del", 1, "rxs0", 3⟩,
    ⟨"pipeline_rx_end_of_frame", 1, "rxs_4_del", 1⟩,
    ⟨"rxs_4_del", 1, "rxs0", 4⟩,
    ⟨"pipeline_rx_bad_frame", 1, "rxs_5_del", 1⟩,
    ⟨"rxs_5_del", 1, "rxs0", 5⟩,
    ⟨"pipeline_rx_overrun", 1, "rxs_6_del", 1⟩,
    ⟨"rxs_6_del", 1, "rxs0", 6⟩,
    ⟨"rx_debug_valid", 1, "rxs_7_del", 1⟩,
    ⟨"rxs_7_del", 1, "rxs0", 7⟩,
    ⟨"rx_debug_valid", 1, "rxsnap_and", 1⟩,
    ⟨"pipeline_rx_end_of_frame", 1, "rxsnap_and", 2⟩,
    ⟨"rxsnap_and", 1, "rxs0", 8⟩,
    ⟨"rxs_exp", 1, "rxs1", 1⟩,
    ⟨"rxs_7_del", 1, "rxs1", 2⟩,
    ⟨"rxsnap_and", 1, "rxs1", 3⟩,
    ⟨"rxs0", 1, "rxs1", 4⟩,
    ⟨"rxs_exp", 2, "rxs2", 1⟩,
    ⟨"rxs_7_del", 1, "rxs2", 2⟩,
    ⟨"rxsnap_and", 1, "rxs2", 3⟩,
    ⟨"rxs0", 1, "rxs2", 4⟩,
    ⟨"rxs_exp", 3, "rxs4", 1⟩,
    ⟨"rxs_7_del", 1, "rxs4", 2⟩,
    ⟨"rxsnap_and", 1, "rxs4", 3⟩,
    ⟨"rxs0", 1, "rxs4", 4⟩,
    ⟨"rxs_exp", 4, "rxs5", 1⟩,
    ⟨"rxs_7_del", 1, "rxs5", 2⟩,
    ⟨"rxsnap_and", 1, "rxs5", 3⟩,
    ⟨"rxs0", 1, "rxs5", 4⟩,
    ⟨"pipeline_rx_source_ip", 1, "rxs3_del0", 1⟩,
    ⟨"rxs3_del0", 1, "rxs3", 1⟩,
    ⟨"pipeline_rx_dest_ip", 1, "rxs3_del1", 1⟩,
    ⟨"rxs3_del1", 1, "rxs3", 2⟩,
    ⟨"rxs_7_del", 1, "rxs3", 3⟩,
    ⟨"rxsnap_and", 1, "rxs3", 4⟩,
    ⟨"rxs0", 1, "rxs3", 5⟩]


theorem snapshot_graph_contract (rx sourceIP destinationIP : Bool) :
    generatedSnapshotNodes rx sourceIP destinationIP = requiredSnapshotNodes rx sourceIP destinationIP ∧
    generatedSnapshotWires rx sourceIP destinationIP = requiredSnapshotWires rx sourceIP destinationIP := by
  cases rx <;> cases sourceIP <;> cases destinationIP <;> constructor <;> rfl

theorem snapshot_graph_no_disconnected_nodes (rx sourceIP destinationIP : Bool) :
    (requiredSnapshotNodes rx sourceIP destinationIP).all (fun name =>
      (requiredSnapshotWires rx sourceIP destinationIP).any fun wire =>
        wire.source == name || wire.destination == name) = true := by
  cases rx <;> cases sourceIP <;> cases destinationIP <;> decide

def generatedDebugNodes (config : ResolvedConfig) : List String :=
  (allCounters.flatMap fun counter =>
    if counterEnabled config.debug counter then generatedCounterNodes counter else []) ++
  (if needsRxValidity config then ["rx_debug_zero", "rx_debug_valid"] else []) ++
  (if snapshotEnabled config.txSnapshot then generatedSnapshotNodes false false false else []) ++
  (if snapshotEnabled config.rxSnapshot then
    generatedSnapshotNodes true config.rxSourceIP config.rxDestinationIP else [])

def requiredDebugNodes (config : ResolvedConfig) : List String :=
  (allCounters.flatMap fun counter =>
    if counterEnabled config.debug counter then requiredCounterNodes counter else []) ++
  (if needsRxValidity config then ["rx_debug_zero", "rx_debug_valid"] else []) ++
  (if snapshotEnabled config.txSnapshot then requiredSnapshotNodes false false false else []) ++
  (if snapshotEnabled config.rxSnapshot then
    requiredSnapshotNodes true config.rxSourceIP config.rxDestinationIP else [])

def generatedDebugWires (config : ResolvedConfig) : List SourceWire :=
  (allCounters.flatMap fun counter =>
    if counterEnabled config.debug counter then generatedCounterWires counter else []) ++
  (if needsRxValidity config then rxValidityProducerWires else []) ++
  (if snapshotEnabled config.txSnapshot then generatedSnapshotWires false false false else []) ++
  (if snapshotEnabled config.rxSnapshot then
    generatedSnapshotWires true config.rxSourceIP config.rxDestinationIP else [])

def requiredDebugWires (config : ResolvedConfig) : List SourceWire :=
  (allCounters.flatMap fun counter =>
    if counterEnabled config.debug counter then requiredCounterWires counter else []) ++
  (if needsRxValidity config then
    [⟨"pipeline_rx_valid", 1, "rx_debug_valid", 1⟩,
     ⟨"rx_debug_zero", 1, "rx_debug_valid", 2⟩] else []) ++
  (if snapshotEnabled config.txSnapshot then requiredSnapshotWires false false false else []) ++
  (if snapshotEnabled config.rxSnapshot then
    requiredSnapshotWires true config.rxSourceIP config.rxDestinationIP else [])

/-- No omitted output, register, validity, reset, payload, trigger, arm, or metadata path. -/
theorem generated_debug_graph_contract (config : ResolvedConfig) :
    generatedDebugNodes config = requiredDebugNodes config ∧
    generatedDebugWires config = requiredDebugWires config := by
  have hn : generatedCounterNodes = requiredCounterNodes :=
    funext fun counter => (counter_graph_contract counter).1
  have hw : generatedCounterWires = requiredCounterWires :=
    funext fun counter => (counter_graph_contract counter).2
  have hsn : generatedSnapshotNodes = requiredSnapshotNodes :=
    funext fun rx => funext fun src => funext fun dst => (snapshot_graph_contract rx src dst).1
  have hsw : generatedSnapshotWires = requiredSnapshotWires :=
    funext fun rx => funext fun src => funext fun dst => (snapshot_graph_contract rx src dst).2
  simp [generatedDebugNodes, requiredDebugNodes, generatedDebugWires, requiredDebugWires,
    rxValidityProducerWires, hn, hw, hsn, hsw]

/-- Full static and optional generated-graph obligations, for arbitrary legal menu choices. -/
theorem full_generated_graph_contract (config : ResolvedConfig) :
    topNodeNames.length = 95 ∧ topWires.length = 71 ∧
    requiredStaticWires.all topWires.contains = true ∧
    topWires.all requiredStaticWires.contains = true ∧
    generatedDebugNodes config = requiredDebugNodes config ∧
    generatedDebugWires config = requiredDebugWires config := by
  have h := full_static_graph_contract
  exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    (generated_debug_graph_contract config).1, (generated_debug_graph_contract config).2⟩

end Casper.OneHundredGbe

namespace Casper.OneHundredGbe
namespace Simulink
open Casper.Simulink

inductive InPin where
  | rst | txData | txValid | txDestIp | txDestPort | txEndOfFrame | rxAck | rxOverrunAck | debugRst
  | txByteEnable

inductive OutPin where
  | ledUp | ledRx | ledTx | txAfull | txOverflow | rxData | rxValid | rxSourceIp | rxSourcePort
  | rxEndOfFrame | rxBadFrame | rxOverrun | rxDestIp | rxDestPort

def inputs : Ports :=
  ⟨InPin, fun
    | .txData => unsignedTy 512
    | .txDestIp => unsignedTy 32
    | .txDestPort => unsignedTy 16
    | .txByteEnable => packed 64
    | _ => flagTy, true⟩

def outputs : Ports :=
  ⟨OutPin, fun
    | .rxData => unsignedTy 512
    | .rxValid => packed 4
    | .rxSourceIp | .rxDestIp => unsignedTy 32
    | .rxSourcePort | .rxDestPort => unsignedTy 16
    | _ => flagTy, true⟩

def readPins (x : PortFrame inputs) : WrapperInput Bool :=
  ⟨(x.data .rst).getLsbD 0, x.data .txData, (x.data .txValid).getLsbD 0, x.data .txDestIp,
    x.data .txDestPort, (x.data .txEndOfFrame).getLsbD 0, (x.data .rxAck).getLsbD 0,
    (x.data .rxOverrunAck).getLsbD 0, (x.data .debugRst).getLsbD 0, x.data .txByteEnable⟩

def frame (pulse : Bool) (o : GatewayInput) : PortFrame outputs where
  data
    | .ledUp => BitVec.ofBool o.ledUp
    | .ledRx => BitVec.ofBool o.ledRx
    | .ledTx => BitVec.ofBool o.ledTx
    | .txAfull => BitVec.ofBool o.txAfull
    | .txOverflow => BitVec.ofBool o.txOverflow
    | .rxData => o.rxData
    | .rxValid => o.rxValid
    | .rxSourceIp => o.rxSourceIp
    | .rxSourcePort => o.rxSourcePort
    | .rxEndOfFrame => BitVec.ofBool o.rxEndOfFrame
    | .rxBadFrame => BitVec.ofBool o.rxBadFrame
    | .rxOverrun => BitVec.ofBool o.rxOverrun
    | .rxDestIp => o.rxDestIp
    | .rxDestPort => o.rxDestPort
  pulse := pulse

/-- Clock the marker through the same receive registers, initially low. -/
def marker (c : ResolvedConfig) (x : Stream inputs) (t : Nat) :=
  receiveOutput c.inputLatency.toNat (fun _ => false) (pulses x) t

def block (c : ResolvedConfig) (initial : RegisterState GatewayInput) (g : Nat → GatewayInput) :
    SimulinkBlock inputs outputs :=
  ⟨fun x t => frame (marker c x t) (wrapperRun c.inputLatency.toNat initial g (readPins ∘ x) t).userOutputs⟩

theorem spec (c : ResolvedConfig) (initial : RegisterState GatewayInput) (g : Nat → GatewayInput) :
    Spec (block c initial g) (fun x t =>
      frame (marker c x t) (wrapperSpec c.inputLatency.toNat initial g (readPins ∘ x) t).userOutputs) ∧
    (debugBuild c = .built ∨ debugBuild c = .rejected) := by
  refine ⟨fun x => ?_, debugBuild_complete c⟩
  funext t
  exact congrArg (fun o => frame (marker c x t) o.userOutputs)
    (fixedWrapper_contract c.inputLatency.toNat initial g (readPins ∘ x) t)

theorem sync (c : ResolvedConfig) (initial : RegisterState GatewayInput) (g : Nat → GatewayInput) :
    SyncContract (block c initial g) c.inputLatency.toNat := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  funext t
  change marker c x t = _
  rw [marker, receiveOutput_contract, receiveSpec, shift]
  split <;> split <;> first | rfl | omega

end Simulink
end Casper.OneHundredGbe
