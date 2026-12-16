import Std

/-!
Resolved scalar configuration of the pinned xps_library/IO/forty_gbe mask.
All 45 stored parameters are retained. Integer expression evaluation, frontend
mutation, and vendor execution remain external correspondence boundaries.
-/ 
namespace Casper.Blocks.FortyGbe

inductive SnapLength where
  | off | s256 | s512 | s1024 | s2048 | s4096 | s8192 | s16384
  deriving DecidableEq

def SnapLength.exponent : SnapLength → Option Nat
  | .off => none
  | .s256 => some 8
  | .s512 => some 9
  | .s1024 => some 10
  | .s2048 => some 11
  | .s4096 => some 12
  | .s8192 => some 13
  | .s16384 => some 14

def SnapLength.samples (s : SnapLength) : Nat :=
  match s.exponent with
  | none => 0
  | some n => 2^n

def SnapLength.sourceValue : SnapLength → String
  | .off => "0 - no snap"
  | .s256 => "256"
  | .s512 => "512"
  | .s1024 => "1024"
  | .s2048 => "2048"
  | .s4096 => "4096"
  | .s8192 => "8192"
  | .s16384 => "16384"

theorem snapshot_length_partition (s : SnapLength) :
    s = .off ∨ s = .s256 ∨ s = .s512 ∨ s = .s1024 ∨
    s = .s2048 ∨ s = .s4096 ∨ s = .s8192 ∨ s = .s16384 := by
  cases s <;> simp

theorem snapshot_off_iff (s : SnapLength) : s.exponent = none ↔ s = .off := by
  cases s <;> simp [SnapLength.exponent]

theorem snapshot_positive (s : SnapLength) :
    s ≠ .off → 0 < s.samples := by
  cases s <;> simp [SnapLength.samples, SnapLength.exponent]

inductive CounterKind where
  | txPacket | txError | txOverflow | txFull | txValid
  | rxPacket | rxError | rxOverflow | rxBad | rxValid | rxEof
  deriving DecidableEq

def allCounterKinds : List CounterKind :=
  [.txPacket, .txError, .txOverflow, .txFull, .txValid,
   .rxPacket, .rxError, .rxOverflow, .rxBad, .rxValid, .rxEof]

def CounterKind.sourceName : CounterKind → String
  | .txPacket => "txctr"
  | .txError => "txerrctr"
  | .txOverflow => "txofctr"
  | .txFull => "txfullctr"
  | .txValid => "txvldctr"
  | .rxPacket => "rxctr"
  | .rxError => "rxerrctr"
  | .rxOverflow => "rxofctr"
  | .rxBad => "rxbadctr"
  | .rxValid => "rxvldctr"
  | .rxEof => "rxeofctr"

theorem counter_inventory : allCounterKinds.length = 11 := by decide

/-- Exact stored mask defaults; hidden toolflow settings remain explicit. -/
structure RawConfig where
  flavour : String := "cx4"
  slot : Int := 1
  portR1 : Int := 0
  portR2Cx4 : Int := 0
  portR2Sfpp : Int := 0
  port : Int := 0
  rxDistRam : Bool := true
  largeFrames : Bool := false
  pipelineDelay : Int := 0
  showParam : Bool := false
  preEmphR2 : String := "0.74"
  preEmph : Int := 3
  postEmphR2 : String := "0.18"
  rxEqMixR2 : Int := 7
  swingR2 : Int := 940
  swing : Int := 800
  fabEnable : Bool := true
  fabMac : Int := 0x123456780000
  fabIp : Int := 3232236820
  fabUdp : Int := 10000
  fabGateway : Int := 1
  cpuRxEnable : Bool := true
  cpuTxEnable : Bool := true
  ttl : Int := 255
  promiscMode : Bool := false
  counterWidth : Int := 16
  debugEnableAll : Bool := true
  debugDisableAll : Bool := false
  txPacket : Bool := false
  txError : Bool := false
  txFrameLen : Int := 100
  txOverflow : Bool := false
  txFull : Bool := false
  txValid : Bool := false
  txSnap : SnapLength := .s1024
  rxPacket : Bool := false
  rxError : Bool := false
  rxFrameLen : Int := 100
  rxOverflow : Bool := false
  rxBad : Bool := false
  rxValid : Bool := false
  rxEof : Bool := false
  rxSnap : SnapLength := .s1024
  rxSourceIp : Bool := true
  rxDestIp : Bool := true

def maskDefaults : RawConfig := {}

def maskParameterNames : List String :=
  ["flavour", "slot", "port_r1", "port_r2_cx4", "port_r2_sfpp", "port",
   "rx_dist_ram", "large_frames", "input_pipeline_delay", "show_param",
   "pre_emph_r2", "pre_emph", "post_emph_r2", "rxeqmix_r2", "swing_r2", "swing",
   "fab_en", "fab_mac", "fab_ip", "fab_udp", "fab_gate", "cpu_rx_en", "cpu_tx_en",
   "ttl", "promisc_mode", "debug_ctr_width", "debug_en_all", "debug_dis_all",
   "txctr", "txerrctr", "txerrctr_len", "txofctr", "txfullctr", "txvldctr",
   "txsnaplen", "rxctr", "rxerrctr", "rxerrctr_len", "rxofctr", "rxbadctr",
   "rxvldctr", "rxeofctr", "rxsnaplen", "rxsrcip", "rxdstip"]

theorem mask_parameter_count : maskParameterNames.length = 45 := by decide

def alwaysVisible : List String :=
  ["rx_dist_ram", "large_frames", "show_param", "input_pipeline_delay", "port",
   "debug_ctr_width", "debug_dis_all", "debug_en_all", "txctr", "txerrctr",
   "txofctr", "txfullctr", "txvldctr", "txsnaplen", "rxctr", "rxerrctr",
   "rxofctr", "rxbadctr", "rxvldctr", "rxeofctr", "rxsnaplen", "rxsrcip", "rxdstip"]

def implementationVisible : List String :=
  ["fab_en", "fab_mac", "fab_ip", "fab_udp", "fab_gate", "cpu_rx_en",
   "cpu_tx_en", "ttl", "promisc_mode"]

/-- A non-singleton XSG list emits a warning and returns without updating visibility. -/
def visibilityUpdate (xsgCount : Nat) (c : RawConfig) : Option (List String) :=
  if xsgCount = 1 then
    some (alwaysVisible ++ if c.showParam then implementationVisible else [])
  else none

theorem visibility_warning_iff (n : Nat) (c : RawConfig) :
    visibilityUpdate n c = none ↔ n ≠ 1 := by
  by_cases h : n = 1 <;> simp [visibilityUpdate, h]

def individualCounterEnabled (c : RawConfig) : CounterKind → Bool
  | .txPacket => c.txPacket
  | .txError => c.txError
  | .txOverflow => c.txOverflow
  | .txFull => c.txFull
  | .txValid => c.txValid
  | .rxPacket => c.rxPacket
  | .rxError => c.rxError
  | .rxOverflow => c.rxOverflow
  | .rxBad => c.rxBad
  | .rxValid => c.rxValid
  | .rxEof => c.rxEof

def counterEnabled (c : RawConfig) (k : CounterKind) : Bool :=
  (individualCounterEnabled c k || c.debugEnableAll) && !c.debugDisableAll

def anyCounterEnabled (c : RawConfig) : Bool :=
  allCounterKinds.any (counterEnabled c)

theorem counter_global_disable (c : RawConfig) (k : CounterKind) :
    counterEnabled {c with debugDisableAll := true} k = false := by
  simp [counterEnabled]

theorem counter_global_enable (c : RawConfig) (k : CounterKind) :
    counterEnabled {c with debugEnableAll := true, debugDisableAll := false} k = true := by
  simp [counterEnabled]

theorem default_all_counters (k : CounterKind) :
    counterEnabled maskDefaults k = true := by
  cases k <;> rfl

theorem disabled_all_counters (c : RawConfig) :
    anyCounterEnabled {c with debugDisableAll := true} = false := by
  simp [anyCounterEnabled, allCounterKinds, counterEnabled]

/-- The UI callback clears the opposite global flag only when switched on. -/
def enableAllCallback (c : RawConfig) (value : Bool) : RawConfig :=
  { c with
    debugEnableAll := value
    debugDisableAll := if value then false else c.debugDisableAll }

def disableAllCallback (c : RawConfig) (value : Bool) : RawConfig :=
  { c with
    debugDisableAll := value
    debugEnableAll := if value then false else c.debugEnableAll }

theorem enable_callback_clears_disable (c : RawConfig) :
    (enableAllCallback c true).debugDisableAll = false := rfl

theorem disable_callback_clears_enable (c : RawConfig) :
    (disableAllCallback c true).debugEnableAll = false := rfl

inductive RxIpMode where
  | neither | destination | source | both
  deriving DecidableEq

def rxIpMode (c : RawConfig) : RxIpMode :=
  if c.rxSourceIp then
    if c.rxDestIp then .both else .source
  else
    if c.rxDestIp then .destination else .neither

theorem rx_ip_partition (c : RawConfig) :
    rxIpMode c = .neither ∨ rxIpMode c = .destination ∨
    rxIpMode c = .source ∨ rxIpMode c = .both := by
  cases rxIpMode c <;> simp

/-- Helper fallback values are distinct from stored mask defaults. -/
def legacyCounterWidth (value : Option Int) : Int := value.getD 16
def legacyRxSourceIp (value : Option Bool) : Bool := value.getD true
def legacyRxDestIp (value : Option Bool) : Bool := value.getD false
def legacyPipelineDelay (value : Option Int) : Int := value.getD 0

theorem legacy_fallbacks :
    legacyCounterWidth none = 16 ∧ legacyRxSourceIp none = true ∧
    legacyRxDestIp none = false ∧ legacyPipelineDelay none = 0 := by
  decide

/-- The parent mask rejects this width before invoking its drawing helper. -/
def maskCounterWidthCheck (width : Int) : Option String :=
  if width ≤ 0 then some "Debug counters cannot be <= zero." else none

/-- The pipeline child explicitly rejects a negative register count. -/
def pipelineLatencyCheck (latency : Int) : Option String :=
  if latency < 0 then some "pipeline_init.m: Latency setting must be greater than or equal to 0" else none

/-- The software-register child limits the total active field width to 32. -/
def activeCounterWidthCheck (c : RawConfig) : Bool :=
  !(anyCounterEnabled c) || decide (c.counterWidth ≤ 32)

theorem mask_width_rejection_iff (width : Int) :
    maskCounterWidthCheck width ≠ none ↔ width ≤ 0 := by
  by_cases h : width ≤ 0 <;> simp [maskCounterWidthCheck, h]

theorem pipeline_rejection_iff (latency : Int) :
    pipelineLatencyCheck latency ≠ none ↔ latency < 0 := by
  by_cases h : latency < 0 <;> simp [pipelineLatencyCheck, h]

/-- Shape requirements apply to active children only. Widths above 32 remain
legal for the parent when every debug counter is absent. -/
def ResolvedDomain (c : RawConfig) : Prop :=
  0 < c.counterWidth ∧ 0 ≤ c.pipelineDelay ∧
  (anyCounterEnabled c = true → c.counterWidth ≤ 32) ∧
  (counterEnabled c .txError = true → 0 < c.txFrameLen) ∧
  (counterEnabled c .rxError = true → 0 < c.rxFrameLen)

instance resolvedDomainDecidable (c : RawConfig) : Decidable (ResolvedDomain c) :=
  inferInstanceAs (Decidable
    (0 < c.counterWidth ∧ 0 ≤ c.pipelineDelay ∧
    (anyCounterEnabled c = true → c.counterWidth ≤ 32) ∧
    (counterEnabled c .txError = true → 0 < c.txFrameLen) ∧
    (counterEnabled c .rxError = true → 0 < c.rxFrameLen)))

inductive ConfigIssue where
  | nonpositiveCounterWidth
  | activeCounterWiderThanRegister
  | negativePipelineDelay
  | activeTxFrameWithoutFiniteWidth
  | activeRxFrameWithoutFiniteWidth
  deriving DecidableEq

/-- Domain-diagnostic order, not an assertion about child-callback scheduling. -/
def configIssue (c : RawConfig) : Option ConfigIssue :=
  if c.counterWidth ≤ 0 then some .nonpositiveCounterWidth
  else if anyCounterEnabled c = true ∧ 32 < c.counterWidth then
    some .activeCounterWiderThanRegister
  else if c.pipelineDelay < 0 then some .negativePipelineDelay
  else if counterEnabled c .txError = true ∧ c.txFrameLen ≤ 0 then
    some .activeTxFrameWithoutFiniteWidth
  else if counterEnabled c .rxError = true ∧ c.rxFrameLen ≤ 0 then
    some .activeRxFrameWithoutFiniteWidth
  else none

theorem configIssue_of_domain (c : RawConfig) (h : ResolvedDomain c) :
    configIssue c = none := by
  rcases h with ⟨hw, hp, hb, ht, hr⟩
  have h0 : ¬ c.counterWidth ≤ 0 := by omega
  have h1 : ¬ (anyCounterEnabled c = true ∧ 32 < c.counterWidth) := by
    intro h
    have := hb h.1
    omega
  have h2 : ¬ c.pipelineDelay < 0 := by omega
  have h3 : ¬ (counterEnabled c .txError = true ∧ c.txFrameLen ≤ 0) := by
    intro h
    have := ht h.1
    omega
  have h4 : ¬ (counterEnabled c .rxError = true ∧ c.rxFrameLen ≤ 0) := by
    intro h
    have := hr h.1
    omega
  simp [configIssue, h0, h1, h2, h3, h4]

structure ResolvedConfig where
  raw : RawConfig
  domain : ResolvedDomain raw

def ResolvedConfig.pipelineDelay (c : ResolvedConfig) : Nat := c.raw.pipelineDelay.toNat
def ResolvedConfig.counterWidth (c : ResolvedConfig) : Nat := c.raw.counterWidth.toNat
def ResolvedConfig.txFrameLen (c : ResolvedConfig) : Nat := c.raw.txFrameLen.toNat
def ResolvedConfig.rxFrameLen (c : ResolvedConfig) : Nat := c.raw.rxFrameLen.toNat

def resolveConfig (c : RawConfig) : Option ResolvedConfig :=
  if h : ResolvedDomain c then some ⟨c, h⟩ else none

theorem resolveConfig_none_iff (c : RawConfig) :
    resolveConfig c = none ↔ ¬ ResolvedDomain c := by
  by_cases h : ResolvedDomain c <;> simp [resolveConfig, h]

theorem resolveConfig_preserves_raw (c : RawConfig) (r : ResolvedConfig)
    (h : resolveConfig c = some r) : r.raw = c := by
  unfold resolveConfig at h
  split at h
  · cases h
    rfl
  · cases h

theorem configuration_partition (c : RawConfig) :
    (∃ r : ResolvedConfig, resolveConfig c = some r ∧ r.raw = c) ∨
    (resolveConfig c = none ∧ ¬ ResolvedDomain c) := by
  by_cases h : ResolvedDomain c
  · exact Or.inl ⟨⟨c, h⟩, by simp [resolveConfig, h], rfl⟩
  · exact Or.inr ⟨by simp [resolveConfig, h], h⟩

theorem mask_defaults_domain : ResolvedDomain maskDefaults := by decide

def resolvedDefaults : ResolvedConfig := ⟨maskDefaults, mask_defaults_domain⟩

theorem mask_defaults_resolve : resolveConfig maskDefaults = some resolvedDefaults := by
  simp [resolveConfig, resolvedDefaults, mask_defaults_domain]

theorem resolved_natural_dimensions (c : ResolvedConfig) :
    (c.pipelineDelay : Int) = c.raw.pipelineDelay ∧
    (c.counterWidth : Int) = c.raw.counterWidth := by
  have hp := c.domain.2.1
  have hw := c.domain.1
  simp only [ResolvedConfig.pipelineDelay, ResolvedConfig.counterWidth]
  constructor <;> omega

theorem resolved_counter_positive (c : ResolvedConfig) : 0 < c.counterWidth := by
  have h := c.domain.1
  simp only [ResolvedConfig.counterWidth]
  omega

/-- An active error counter always has a positive resolved source frame length. -/
theorem resolved_error_lengths (c : ResolvedConfig) :
    (counterEnabled c.raw .txError = true → 0 < c.txFrameLen) ∧
    (counterEnabled c.raw .rxError = true → 0 < c.rxFrameLen) := by
  constructor
  · intro ht
    have := c.domain.2.2.2.1 ht
    simp only [ResolvedConfig.txFrameLen]
    omega
  · intro hr
    have := c.domain.2.2.2.2 hr
    simp only [ResolvedConfig.rxFrameLen]
    omega

/-- Every positive counter width is meaningful when all instrumentation counters
are removed; nonpositive unused frame lengths are not silently rejected. -/
theorem disabled_counter_shape_witness (width latency : Nat) :
    ResolvedDomain { maskDefaults with
      counterWidth := Int.ofNat (width + 1), pipelineDelay := Int.ofNat latency,
      debugDisableAll := true, txFrameLen := 0, rxFrameLen := -1 } := by
  simp [ResolvedDomain, anyCounterEnabled, allCounterKinds, counterEnabled]

structure PortUse where
  path : String
  port : Int

/-- Ordered search over the resolved top-level find_system list. The source
skips its own path before comparing selected ports. -/
def scanPortConflict (selfPath : String) (selectedPort : Int) : List PortUse → Option String
  | [] => none
  | b :: bs =>
    if b.path = selfPath then scanPortConflict selfPath selectedPort bs
    else if b.port = selectedPort then some b.path
    else scanPortConflict selfPath selectedPort bs

/-- The actual InitFcn only scans when find_system returned more than one block. -/
def portConflict (selfPath : String) (selectedPort : Int) (blocks : List PortUse) : Option String :=
  if 1 < blocks.length then scanPortConflict selfPath selectedPort blocks else none

theorem scanPortConflict_none_iff (selfPath : String) (selectedPort : Int)
    (blocks : List PortUse) :
    scanPortConflict selfPath selectedPort blocks = none ↔
    ∀ b ∈ blocks, b.path = selfPath ∨ b.port ≠ selectedPort := by
  induction blocks with
  | nil => simp [scanPortConflict]
  | cons b bs ih =>
    by_cases hs : b.path = selfPath
    · simp [scanPortConflict, hs, ih]
    · by_cases hp : b.port = selectedPort
      · simp [scanPortConflict, hs, hp]
      · simp [scanPortConflict, hs, hp, ih]

/-- A conflict-free prefix is skipped, so the first later duplicate wins,
irrespective of the suffix. This includes arbitrary resolved integer ports. -/
theorem scanPortConflict_first (selfPath otherPath : String) (selectedPort : Int)
    (different : otherPath ≠ selfPath) (earlier suffix : List PortUse) :
    (∀ b ∈ earlier, b.path = selfPath ∨ b.port ≠ selectedPort) →
    scanPortConflict selfPath selectedPort
      (earlier ++ ⟨otherPath, selectedPort⟩ :: suffix) = some otherPath := by
  induction earlier with
  | nil =>
    intro _
    simp [scanPortConflict, different]
  | cons b bs ih =>
    intro clear
    have hb := clear b (by simp)
    have ht : ∀ x ∈ bs, x.path = selfPath ∨ x.port ≠ selectedPort := by
      intro x hx
      exact clear x (by simp [hx])
    rcases hb with hs | hp
    · simp [scanPortConflict, hs, ih ht]
    · by_cases hs : b.path = selfPath <;> simp [scanPortConflict, hs, hp, ih ht]

theorem portConflict_none_iff (selfPath : String) (selectedPort : Int)
    (blocks : List PortUse) :
    portConflict selfPath selectedPort blocks = none ↔
    blocks.length ≤ 1 ∨ ∀ b ∈ blocks, b.path = selfPath ∨ b.port ≠ selectedPort := by
  by_cases h : 1 < blocks.length
  · have hn : ¬ blocks.length ≤ 1 := by omega
    simp [portConflict, h, hn, scanPortConflict_none_iff]
  · have hn : blocks.length ≤ 1 := by omega
    simp [portConflict, h, hn]

theorem duplicate_port_witness (selfPath otherPath : String) (p : Int)
    (different : otherPath ≠ selfPath) :
    portConflict selfPath p [⟨selfPath, p⟩, ⟨otherPath, p⟩] = some otherPath := by
  simp [portConflict, scanPortConflict, different]

theorem distinct_port_witness (selfPath otherPath : String) (p q : Int)
    (differentPort : q ≠ p) :
    portConflict selfPath p [⟨selfPath, p⟩, ⟨otherPath, q⟩] = none := by
  by_cases hs : otherPath = selfPath <;>
    simp [portConflict, scanPortConflict, hs, differentPort]

/-- Pinned Python factory branches; synthesis and HDL execution are external. -/
inductive ToolflowPlatform where
  | skarab | generic
  deriving DecidableEq

structure ToolflowPlan where
  raw : RawConfig
  platform : ToolflowPlatform
  wishboneBytes : Nat
  wishboneRequestedOffset : Int
  fabricNetmask : Nat
  useCpuRxParameter : Option Bool
  useCpuTxParameter : Option Bool

def toolflowPlan (platform : ToolflowPlatform) (c : RawConfig) : ToolflowPlan where
  raw := c
  platform := platform
  wishboneBytes := 0x16000
  wishboneRequestedOffset := if platform = .skarab then 0x16000 * c.port else -1
  fabricNetmask := 0xFFFFFF00
  useCpuRxParameter := if platform = .skarab then none else some c.cpuRxEnable
  useCpuTxParameter := if platform = .skarab then none else some c.cpuTxEnable

theorem toolflow_preserves_raw (p : ToolflowPlatform) (c : RawConfig) :
    (toolflowPlan p c).raw = c := rfl

theorem toolflow_cpu_partition (c : RawConfig) :
    (toolflowPlan .skarab c).useCpuRxParameter = none ∧
    (toolflowPlan .skarab c).useCpuTxParameter = none ∧
    (toolflowPlan .generic c).useCpuRxParameter = some c.cpuRxEnable ∧
    (toolflowPlan .generic c).useCpuTxParameter = some c.cpuTxEnable := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- ASCII letters and digits are the only preserved gateway-name characters. -/
def gatewayAlnum (c : Char) : Bool :=
  (48 ≤ c.toNat && c.toNat ≤ 57) || (65 ≤ c.toNat && c.toNat ≤ 90) ||
    (97 ≤ c.toNat && c.toNat ≤ 122)

/-- MATLAB first replaces punctuation with underscores. Existing underscores are
left unchanged, so the same map covers them before run compression. -/
def maskGatewayChar (c : Char) : Char := if gatewayAlnum c then c else '_'

/-- Collapse mapped underscore runs and trim both ends. A pending separator is
emitted only between two nonempty alphanumeric parts. -/
def maskNameFold (started pending : Bool) : List Char → List Char
  | [] => []
  | c :: cs => if c == '_' then maskNameFold started true cs else
      (if started && pending then ['_', c] else [c]) ++ maskNameFold true false cs

/-- Independent direct scan for Python's re.sub('[^A-Za-z0-9]+','_',raw).strip('_'). -/
def jasperNameFold (started pending : Bool) : List Char → List Char
  | [] => []
  | c :: cs => if gatewayAlnum c then
      (if started && pending then ['_', c] else [c]) ++ jasperNameFold true false cs
    else jasperNameFold started true cs

theorem gateway_name_fold_agreement (cs : List Char) (started pending : Bool) :
    maskNameFold started pending (cs.map maskGatewayChar) =
      jasperNameFold started pending cs := by
  induction cs generalizing started pending with
  | nil => rfl
  | cons c cs ih =>
    by_cases h : gatewayAlnum c = true
    · have hn : (c == '_') = false := by
        by_cases hc : c = '_'
        · subst c
          simp [gatewayAlnum] at h
        · simp [hc]
      simp [List.map, maskGatewayChar, maskNameFold, jasperNameFold, h, hn, ih]
    · simp [List.map, maskGatewayChar, maskNameFold, jasperNameFold, h, ih]

def maskGatewayName (path suffix : String) : String :=
  String.ofList (maskNameFold false false ((path ++ "_" ++ suffix).toList.map maskGatewayChar))

def jasperGatewayName (path suffix : String) : String :=
  String.ofList (jasperNameFold false false (path ++ "_" ++ suffix).toList)

/-- Every path/suffix pair agrees, including repeated underscores and punctuation.
This is naming agreement, not injectivity of the sanitizer or a collision-free model claim. -/
theorem gateway_name_agreement (path suffix : String) :
    maskGatewayName path suffix = jasperGatewayName path suffix := by
  simp only [maskGatewayName, jasperGatewayName, gateway_name_fold_agreement]

theorem gateway_repeated_underscore_witness :
    maskGatewayName "design/net__x_" "rx_valid" = "design_net_x_rx_valid" ∧
    jasperGatewayName "design/net__x_" "rx_valid" = "design_net_x_rx_valid" := by
  decide +kernel

end Casper.Blocks.FortyGbe
