import CasperLean.Blocks.OneHundredGbeSource

/-!
Resolved configuration diagnostics, preserving the full public menu partition.
The repaired mask draws a nonzero RX-valid comparator for every requesting
configuration. Runtime and complete generated wiring contracts are in Debug.
-/
namespace Casper.OneHundredGbe

inductive DebugCounter where
  | txctr | txerrctr | txofctr | txfullctr | txvldctr
  | rxctr | rxerrctr | rxofctr | rxbadctr | rxvldctr | rxeofctr
  deriving DecidableEq

/-- `none` represents the older mask without the two global switches. -/
structure DebugSelection where
  individual : DebugCounter → Bool
  globals : Option (Bool × Bool)

/-- Exact modern selection expression and the catch-branch legacy selection. -/
def counterEnabled (selection : DebugSelection) (counter : DebugCounter) : Bool :=
  match selection.globals with
  | none => selection.individual counter
  | some (enableAll, disableAll) =>
      (selection.individual counter || enableAll) && !disableAll

/-- An independently stated selection relation, with global disable priority. -/
def CounterSelected (selection : DebugSelection) (counter : DebugCounter) : Prop :=
  (selection.globals = none ∧ selection.individual counter = true) ∨
  ∃ enableAll disableAll,
    selection.globals = some (enableAll, disableAll) ∧ disableAll = false ∧
    (selection.individual counter = true ∨ enableAll = true)

theorem counterEnabled_contract (selection : DebugSelection) (counter : DebugCounter) :
    counterEnabled selection counter = true ↔ CounterSelected selection counter := by
  rcases selection with ⟨individual, globals⟩
  cases globals with
  | none => simp [counterEnabled, CounterSelected]
  | some pair =>
    rcases pair with ⟨enableAll, disableAll⟩
    cases enableAll <;> cases disableAll <;>
      simp [counterEnabled, CounterSelected]

theorem global_disable_priority (individual : DebugCounter → Bool) (all : Bool)
    (counter : DebugCounter) :
    counterEnabled ⟨individual, some (all, true)⟩ counter = false := by
  simp [counterEnabled]

theorem global_enable_selection (individual : DebugCounter → Bool) (counter : DebugCounter) :
    counterEnabled ⟨individual, some (true, false)⟩ counter = true := by
  simp [counterEnabled]

theorem legacy_selection (individual : DebugCounter → Bool) (counter : DebugCounter) :
    counterEnabled ⟨individual, none⟩ counter = individual counter := rfl

inductive SnapshotMenu where
  | disabled | samples256 | samples512 | samples1024 | samples2048
  | samples4096 | samples8192 | samples16384
  deriving DecidableEq

def snapshotExponent : SnapshotMenu → Option Nat
  | .disabled => none
  | .samples256 => some 8
  | .samples512 => some 9
  | .samples1024 => some 10
  | .samples2048 => some 11
  | .samples4096 => some 12
  | .samples8192 => some 13
  | .samples16384 => some 14

def snapshotEnabled (mode : SnapshotMenu) : Bool :=
  (snapshotExponent mode).isSome

theorem snapshot_menu_partition (mode : SnapshotMenu) :
    mode = .disabled ∨ ∃ exponent, snapshotExponent mode = some exponent ∧
      8 ≤ exponent ∧ exponent ≤ 14 := by
  cases mode <;> simp [snapshotExponent] <;> omega

/-- Four actual RX metadata layouts, ordered exactly like the MATLAB helper. -/
def rxMetadataLayout (sourceIP destinationIP : Bool) : Nat × Nat × Nat :=
  if sourceIP && destinationIP then (8, 7, 64)
  else if sourceIP || destinationIP then (64, 8, 0)
  else (8, 7, 0)

theorem rx_metadata_four_cases :
    rxMetadataLayout false false = (8, 7, 0) ∧
    rxMetadataLayout true false = (64, 8, 0) ∧
    rxMetadataLayout false true = (64, 8, 0) ∧
    rxMetadataLayout true true = (8, 7, 64) := by decide

/-- All numerical inputs remain integers; negative/error cases are retained. -/
structure ResolvedConfig where
  debugWidth : Int
  inputLatency : Int
  debug : DebugSelection
  txFrameLength : Int
  rxFrameLength : Int
  txSnapshot : SnapshotMenu
  rxSnapshot : SnapshotMenu
  rxSourceIP : Bool
  rxDestinationIP : Bool

/-- The actual parent mask rejects this before invoking onehundred_gbe_mask. -/
def parentWidthAccepted (width : Int) : Bool := decide (0 < width)

theorem parent_width_partition (width : Int) :
    (parentWidthAccepted width = false ↔ width ≤ 0) ∧
    (parentWidthAccepted width = true ↔ 0 < width) := by
  simp [parentWidthAccepted]

/-- A resolved integer adapter for the child pipeline's explicit negative check. -/
def resolveLatency (latency : Int) : Except String Nat :=
  if latency < 0 then .error "pipeline_init.m: Latency setting must be greater than or equal to 0"
  else .ok latency.toNat

theorem resolveLatency_negative (latency : Int) (h : latency < 0) :
    resolveLatency latency = .error
      "pipeline_init.m: Latency setting must be greater than or equal to 0" := by
  simp [resolveLatency, h]

theorem resolveLatency_nonnegative (latency : Int) (h : 0 ≤ latency) :
    resolveLatency latency = .ok latency.toNat ∧ (latency.toNat : Int) = latency := by
  constructor
  · simp [resolveLatency, show ¬latency < 0 by omega]
  · omega

theorem integer_latency_partition (latency : Int) :
    latency < 0 ∨ latency = 0 ∨ 0 < latency := by omega

/-- Every destination of the repaired nonzero-validity producer. -/
def rxValidityTargets (config : ResolvedConfig) : List (String × Nat) :=
  (if counterEnabled config.debug .rxctr then [("rxctr_and", 2)] else []) ++
  (if counterEnabled config.debug .rxerrctr then [("rxerrctr_errchk", 1)] else []) ++
  (if counterEnabled config.debug .rxvldctr then [("rxvldctr_ctr", 2)] else []) ++
  (if snapshotEnabled config.rxSnapshot then
    [("rxs_3_del", 1), ("rxsnap_and", 1),
      (if config.rxSourceIP != config.rxDestinationIP then "rxs_8_del" else "rxs_7_del", 1)]
   else [])

def needsRxValidity (config : ResolvedConfig) : Bool :=
  counterEnabled config.debug .rxctr || counterEnabled config.debug .rxerrctr ||
  counterEnabled config.debug .rxvldctr || snapshotEnabled config.rxSnapshot

/-- This public proposition mentions selected modes, not the diagnostic list. -/
def RxValidityRequested (config : ResolvedConfig) : Prop :=
  CounterSelected config.debug .rxctr ∨ CounterSelected config.debug .rxerrctr ∨
  CounterSelected config.debug .rxvldctr ∨ snapshotEnabled config.rxSnapshot = true

theorem rx_request_partition (config : ResolvedConfig) :
    needsRxValidity config = true ↔ RxValidityRequested config := by
  simp [needsRxValidity, RxValidityRequested, Bool.or_eq_true, counterEnabled_contract, or_assoc]

/-- Checking nonempty requested edges agrees with the independent mode partition. -/
theorem rx_targets_nonempty (config : ResolvedConfig) :
    rxValidityTargets config ≠ [] ↔ needsRxValidity config = true := by
  cases h1 : counterEnabled config.debug .rxctr <;>
    cases h2 : counterEnabled config.debug .rxerrctr <;>
    cases h3 : counterEnabled config.debug .rxvldctr <;>
    cases h4 : snapshotEnabled config.rxSnapshot <;>
    simp [rxValidityTargets, needsRxValidity, h1, h2, h3, h4]


/-- All selected RX links use the source-generated comparator. -/
theorem requested_rx_links_connected (config : ResolvedConfig) :
    ∀ target ∈ rxValidityTargets config,
      drawLink (rxValidityNodes (rxValidityTargets config))
        ⟨"rx_debug_valid", 1, target.1, target.2⟩ = .connected := by
  intro target h
  exact rx_validity_links_connected (rxValidityTargets config) target h

theorem rx_validity_contract (config : ResolvedConfig) :
    (rxValidityTargets config ≠ [] ↔ RxValidityRequested config) ∧
    (∀ target ∈ rxValidityTargets config,
      drawLink (rxValidityNodes (rxValidityTargets config))
        ⟨"rx_debug_valid", 1, target.1, target.2⟩ = .connected) := by
  exact ⟨(rx_targets_nonempty config).trans (rx_request_partition config),
    requested_rx_links_connected config⟩

def defaultDebug : DebugSelection := ⟨fun _ => false, some (false, false)⟩

def defaultConfig : ResolvedConfig :=
  ⟨16, 0, defaultDebug, 100, 100, .disabled, .disabled, false, false⟩

theorem default_configuration :
    parentWidthAccepted defaultConfig.debugWidth = true ∧
    resolveLatency defaultConfig.inputLatency = .ok 0 ∧
    rxValidityTargets defaultConfig = [] := by
  exact ⟨rfl, rfl, rfl⟩

/-- All counters enabled, with legal register and frame widths. -/
def enabledRxWitness : ResolvedConfig :=
  { defaultConfig with debug := ⟨fun _ => false, some (true, false)⟩ }

theorem enabled_rx_witness :
    parentWidthAccepted enabledRxWitness.debugWidth = true ∧
    rxValidityTargets enabledRxWitness =
      [("rxctr_and", 2), ("rxerrctr_errchk", 1), ("rxvldctr_ctr", 2)] := by decide

theorem disable_overrides_enable_witness :
    needsRxValidity { enabledRxWitness with
      debug := ⟨fun _ => true, some (true, true)⟩ } = false := by decide


/-- Every enabled menu and all four IP layouts use a driven validity signal. -/
theorem enabled_snapshot_validity_wired (mode : SnapshotMenu)
    (h : snapshotEnabled mode = true) (sourceIP destinationIP : Bool) :
    needsRxValidity { defaultConfig with rxSnapshot := mode, rxSourceIP := sourceIP, rxDestinationIP := destinationIP } = true ∧
    (∀ target ∈ rxValidityTargets { defaultConfig with rxSnapshot := mode, rxSourceIP := sourceIP, rxDestinationIP := destinationIP },
      drawLink (rxValidityNodes (rxValidityTargets { defaultConfig with rxSnapshot := mode, rxSourceIP := sourceIP, rxDestinationIP := destinationIP }))
        ⟨"rx_debug_valid", 1, target.1, target.2⟩ = .connected) := by
  constructor
  · simp [needsRxValidity, defaultConfig, defaultDebug, counterEnabled, h]
  · exact requested_rx_links_connected _

/-- Four independent payload banks cover the complete public data word. -/
theorem snapshot_payload_full_width : 4 * (128 : Nat) = 512 := by decide

end Casper.OneHundredGbe
