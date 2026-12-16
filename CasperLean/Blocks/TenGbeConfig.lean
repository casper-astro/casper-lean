import Init

/-! Resolved configuration and source construction order for the pinned ten_gbe
wrapper. MATLAB expression evaluation and vendor checkbox normalization are
frontend boundaries. The spaced snapshot child reference requested by
`tengbe_mask.m` is resolved by the exact entry of the pinned
`casper_library_scopes.slx` `simulink/forwardingTable.xml`
(`bitfield snapshot` to `bitfield_snapshot`). That Simulink `add_block`
applies library forwarding tables is an explicit vendor correspondence
boundary; the forwarding data itself is pinned and checked. -/
namespace Casper.Blocks.TenGbe

inductive SnapshotLength where
  | off | depth256 | depth512 | depth1024 | depth2048 | depth4096 | depth8192 | depth16384
  deriving DecidableEq

def SnapshotLength.samples : SnapshotLength → Nat
  | .off => 0 | .depth256 => 256 | .depth512 => 512 | .depth1024 => 1024
  | .depth2048 => 2048 | .depth4096 => 4096 | .depth8192 => 8192 | .depth16384 => 16384

theorem snapshot_length_partition (s : SnapshotLength) :
    s.samples ∈ [0, 256, 512, 1024, 2048, 4096, 8192, 16384] := by
  cases s <;> decide

theorem snapshot_zero_iff_off (s : SnapshotLength) : s.samples = 0 ↔ s = .off := by
  cases s <;> simp [SnapshotLength.samples]

/-- `snap_nsamples` passed to the forwarded child:
`num2str(log2(str2double(snaplen)))` at tengbe_mask.m 375 and 434. -/
def SnapshotLength.nsamples : SnapshotLength → Nat
  | .off => 0 | .depth256 => 8 | .depth512 => 9 | .depth1024 => 10
  | .depth2048 => 11 | .depth4096 => 12 | .depth8192 => 13 | .depth16384 => 14

/-- `snap_nsamples` is the exact base-two logarithm of every enabled length. -/
theorem snapshot_nsamples_exact (s : SnapshotLength) (h : s ≠ .off) :
    2 ^ s.nsamples = s.samples := by
  cases s
  · exact absurd rfl h
  all_goals rfl

theorem snapshot_nsamples_table :
    [SnapshotLength.depth256, .depth512, .depth1024, .depth2048, .depth4096,
      .depth8192, .depth16384].map SnapshotLength.nsamples = [8, 9, 10, 11, 12, 13, 14] ∧
    [SnapshotLength.depth256, .depth512, .depth1024, .depth2048, .depth4096,
      .depth8192, .depth16384].map SnapshotLength.samples =
      [256, 512, 1024, 2048, 4096, 8192, 16384] := ⟨rfl, rfl⟩

/-- Every stored mask field is retained. Expression-valued external metadata is
kept as source text; only represented integer dimensions have been resolved. -/
structure RawConfig where
  flavour : String := "sfp+"
  slot : Int := 0
  port_r1 : Int := 0
  port_r2_cx4 : Int := 0
  port_r2_sfpp : Int := 0
  rx_dist_ram : Bool := false
  large_frames : Bool := false
  show_param : Bool := false
  pre_emph_r2 : String := "1.07"
  pre_emph : String := "3"
  post_emph_r2 : String := "0.18"
  rxeqmix_r2 : String := "7"
  swing_r2 : String := "940"
  swing : String := "800"
  fab_en : Bool := true
  fab_mac : String := "hex2dec('123456780000')"
  fab_ip : String := "192*(2^24) + 168*(2^16) + 5*(2^8) + 20*(2^0)"
  fab_udp : String := "10000"
  fab_gate : String := "1"
  cpu_rx_en : Bool := true
  cpu_tx_en : Bool := true
  ttl : String := "hex2dec('FF')"
  promisc_mode : Bool := false
  debug_ctr_width : Int := 16
  txctr : Bool := false
  txerrctr : Bool := false
  txerrctr_len : Int := 100
  txofctr : Bool := false
  txfullctr : Bool := false
  txvldctr : Bool := false
  txsnaplen : SnapshotLength := .off
  rxctr : Bool := false
  rxerrctr : Bool := false
  rxerrctr_len : Int := 100
  rxofctr : Bool := false
  rxbadctr : Bool := false
  rxvldctr : Bool := false
  rxeofctr : Bool := false
  rxsnaplen : SnapshotLength := .off

def defaultConfig : RawConfig := {}

def maskParameterNames : List String :=
  ["flavour", "slot", "port_r1", "port_r2_cx4", "port_r2_sfpp", "rx_dist_ram",
   "large_frames", "show_param", "pre_emph_r2", "pre_emph", "post_emph_r2",
   "rxeqmix_r2", "swing_r2", "swing", "fab_en", "fab_mac", "fab_ip", "fab_udp",
   "fab_gate", "cpu_rx_en", "cpu_tx_en", "ttl", "promisc_mode", "debug_ctr_width",
   "txctr", "txerrctr", "txerrctr_len", "txofctr", "txfullctr", "txvldctr",
   "txsnaplen", "rxctr", "rxerrctr", "rxerrctr_len", "rxofctr", "rxbadctr",
   "rxvldctr", "rxeofctr", "rxsnaplen"]

theorem all_mask_parameters : maskParameterNames.length = 39 := by decide

def anyCounter (r : RawConfig) : Bool :=
  r.txctr || r.txerrctr || r.txofctr || r.txfullctr || r.txvldctr ||
  r.rxctr || r.rxerrctr || r.rxofctr || r.rxbadctr || r.rxvldctr || r.rxeofctr

def publicInputCount (r : RawConfig) : Nat := if anyCounter r then 9 else 8

theorem debug_reset_port_exact (r : RawConfig) :
    publicInputCount r = 9 ↔ anyCounter r = true := by
  cases h : anyCounter r <;> simp [publicInputCount, h]

theorem no_debug_reset_port_exact (r : RawConfig) :
    publicInputCount r = 8 ↔ anyCounter r = false := by
  cases h : anyCounter r <;> simp [publicInputCount, h]

structure CounterRequest where
  name : String
  enabled : Bool
  frameLength : Option Int

/-- Request ordering is the order of calls at tengbe_mask.m 305--347. -/
def counterRequests (r : RawConfig) : List CounterRequest :=
  [⟨"txctr", r.txctr, none⟩, ⟨"txerrctr", r.txerrctr, some r.txerrctr_len⟩,
   ⟨"txofctr", r.txofctr, none⟩, ⟨"txfullctr", r.txfullctr, none⟩,
   ⟨"txvldctr", r.txvldctr, none⟩, ⟨"rxctr", r.rxctr, none⟩,
   ⟨"rxerrctr", r.rxerrctr, some r.rxerrctr_len⟩,
   ⟨"rxofctr", r.rxofctr, none⟩, ⟨"rxbadctr", r.rxbadctr, none⟩,
   ⟨"rxvldctr", r.rxvldctr, none⟩, ⟨"rxeofctr", r.rxeofctr, none⟩]

theorem all_counter_requests (r : RawConfig) : (counterRequests r).length = 11 := rfl

inductive SnapshotSide where
  | rx | tx
  deriving DecidableEq

inductive ConfigIssue where
  | nonpositiveDebugWidth (actual : Int)
  | unresolvedFrameWidth (counter : String) (frameLength : Int)
  | oversizedDebugRegister (counter : String) (actual : Int)
  deriving DecidableEq

/-- One `<Entry>` of a Simulink library forwarding table. -/
structure ForwardingEntry where
  oldBlock : String
  newBlock : String

/-- The complete pinned `simulink/forwardingTable.xml` member of
`casper_library/casper_library_scopes.slx`. -/
def scopesForwardingTable : List ForwardingEntry :=
  [⟨"casper_library_scopes/bitfield snapshot", "casper_library_scopes/bitfield_snapshot"⟩]

/-- The complete pinned scopes-library root block inventory. -/
def scopesLibraryBlocks : List String :=
  ["casper_library_scopes/bitfield_snapshot", "casper_library_scopes/snapshot"]

/-- First-match forwarding lookup; unforwarded references are unchanged. -/
def forwardReference : List ForwardingEntry → String → String
  | [], ref => ref
  | e :: es, ref => if e.oldBlock = ref then e.newBlock else forwardReference es ref

/-- Literal child reference at tengbe_mask.m 379 and 438. -/
def requestedSnapshotReference : String := "casper_library_scopes/bitfield snapshot"

def forwardedSnapshotReference : String :=
  forwardReference scopesForwardingTable requestedSnapshotReference

/-- The literal spaced name is not a root block, and the pinned forwarding table
maps it to the existing `bitfield_snapshot` block. Whether Simulink `add_block`
follows this table is the vendor link-resolution boundary. -/
theorem snapshot_forwarding_table :
    requestedSnapshotReference ∉ scopesLibraryBlocks ∧
    forwardedSnapshotReference = "casper_library_scopes/bitfield_snapshot" ∧
    forwardedSnapshotReference ∈ scopesLibraryBlocks := by
  decide

/-- Goto tags of the stored ten_gbe graph that feed debug and snapshot children. -/
inductive GotoTag where
  | gtxValid | gtxData | gtxDestIp | gtxDestPort | gtxEof | gtxAfull | gtxOverflow
  | grxAck | grxOverrunAck | grxData | grxValid | grxSrcIp | grxSrcPort | grxEof
  | grxBadframe | grxOverrun | grxLedUp | grxLedRx | grxLedTx

def GotoTag.name : GotoTag → String
  | .gtxValid => "gtx_valid" | .gtxData => "gtx_data" | .gtxDestIp => "gtx_dest_ip"
  | .gtxDestPort => "gtx_dest_port" | .gtxEof => "gtx_eof" | .gtxAfull => "gtx_afull"
  | .gtxOverflow => "gtx_overflow" | .grxAck => "grx_ack"
  | .grxOverrunAck => "grx_overrun_ack" | .grxData => "grx_data"
  | .grxValid => "grx_valid" | .grxSrcIp => "grx_src_ip" | .grxSrcPort => "grx_src_port"
  | .grxEof => "grx_eof" | .grxBadframe => "grx_badframe" | .grxOverrun => "grx_overrun"
  | .grxLedUp => "grx_led_up" | .grxLedRx => "grx_led_rx" | .grxLedTx => "grx_led_tx"

/-- One `io_names`/`io_widths`/`io_bps`/`io_types` column, with the From tag
wired to the corresponding child input port. Type codes follow
bitfield_maskcheck: 0 unsigned, 1 signed, 2 Boolean. -/
structure SnapshotField where
  name : String
  width : Nat
  binaryPoint : Nat
  typeCode : Nat
  source : GotoTag

def fieldTotal : List SnapshotField → Nat
  | [] => 0
  | f :: fs => f.width + fieldTotal fs

/-- Exact `reuse_block(cursys, snapname, 'casper_library_scopes/bitfield snapshot', ...)`
arguments, plus the `we` and `rxsnap_and`/`txsnap_and` From tags. -/
structure SnapshotRequest where
  instanceName : String
  requested : String
  resolved : String
  fields : List SnapshotField
  writeEnable : GotoTag
  triggerA : GotoTag
  triggerB : GotoTag
  storage : String
  dramDimm : String
  dramClock : String
  nsamples : Nat
  dataWidth : Nat
  offset : Bool
  circap : Bool
  value : Bool
  useDsp48 : Bool
  delay : Nat
  extraNames : List String
  extraWidths : List Nat
  extraBps : List Nat
  extraTypes : List Nat

/-- tengbe_mask.m 355--362, 368--371 and 391--398: `rxs_fr0..7` to ports 1..8. -/
def rxSnapshotFields : List SnapshotField :=
  [⟨"led_up", 1, 0, 2, .grxLedUp⟩, ⟨"led_rx", 1, 0, 2, .grxLedRx⟩,
   ⟨"data_in", 64, 0, 0, .grxData⟩, ⟨"valid_in", 1, 0, 2, .grxValid⟩,
   ⟨"ip_in", 32, 0, 0, .grxSrcIp⟩, ⟨"eof_in", 1, 0, 2, .grxEof⟩,
   ⟨"bad_frame", 1, 0, 2, .grxBadframe⟩, ⟨"overrun", 1, 0, 2, .grxOverrun⟩]

/-- tengbe_mask.m 414--421, 427--430 and 450--457: `txs_fr0..7` to ports 1..8. The TX snapshot reads
the `grx_led_up`/`grx_led_tx` tags, exactly as written. -/
def txSnapshotFields : List SnapshotField :=
  [⟨"link_up", 1, 0, 2, .grxLedUp⟩, ⟨"led_tx", 1, 0, 2, .grxLedTx⟩,
   ⟨"tx_full", 1, 0, 2, .gtxAfull⟩, ⟨"tx_over", 1, 0, 2, .gtxOverflow⟩,
   ⟨"valid", 1, 0, 2, .gtxValid⟩, ⟨"eof", 1, 0, 2, .gtxEof⟩,
   ⟨"data", 64, 0, 0, .gtxData⟩, ⟨"ip", 32, 0, 0, .gtxDestIp⟩]

def snapshotRequestFor (name : String) (fields : List SnapshotField)
    (we a b : GotoTag) (s : SnapshotLength) : SnapshotRequest where
  instanceName := name
  requested := requestedSnapshotReference
  resolved := forwardedSnapshotReference
  fields := fields
  writeEnable := we
  triggerA := a
  triggerB := b
  storage := "bram"
  dramDimm := "2"
  dramClock := "250"
  nsamples := s.nsamples
  dataWidth := 128
  offset := false
  circap := false
  value := false
  useDsp48 := true
  delay := 5
  extraNames := ["notused"]
  extraWidths := [32]
  extraBps := [0]
  extraTypes := [0]

def rxSnapshotRequest (s : SnapshotLength) : SnapshotRequest :=
  snapshotRequestFor "rxs" rxSnapshotFields .grxValid .grxValid .grxEof s

def txSnapshotRequest (s : SnapshotLength) : SnapshotRequest :=
  snapshotRequestFor "txs" txSnapshotFields .gtxValid .gtxValid .gtxEof s

def snapshotRequest : SnapshotSide → SnapshotLength → SnapshotRequest
  | .rx, s => rxSnapshotRequest s
  | .tx, s => txSnapshotRequest s

/-- A snapshot child is requested exactly when its length is not `0 - no snap`. -/
def requestedSnapshot (side : SnapshotSide) (s : SnapshotLength) : Option SnapshotRequest :=
  if s = .off then none else some (snapshotRequest side s)

/-- `bitfield_maskcheck` for `blktype = 2` with `snap_value = off`: type codes in
0..2, one width/bp/type per name, total width at most `snap_data_width`. -/
def SnapshotChildLegal (q : SnapshotRequest) : Prop :=
  (∀ f ∈ q.fields, f.typeCode ≤ 2) ∧ fieldTotal q.fields ≤ q.dataWidth ∧ 0 < q.nsamples

theorem rx_snapshot_fields_exact :
    rxSnapshotFields.map SnapshotField.name =
      ["led_up", "led_rx", "data_in", "valid_in", "ip_in", "eof_in", "bad_frame", "overrun"] ∧
    rxSnapshotFields.map SnapshotField.width = [1, 1, 64, 1, 32, 1, 1, 1] ∧
    rxSnapshotFields.map SnapshotField.binaryPoint = [0, 0, 0, 0, 0, 0, 0, 0] ∧
    rxSnapshotFields.map SnapshotField.typeCode = [2, 2, 0, 2, 0, 2, 2, 2] ∧
    rxSnapshotFields.map (fun f => f.source.name) =
      ["grx_led_up", "grx_led_rx", "grx_data", "grx_valid", "grx_src_ip", "grx_eof",
       "grx_badframe", "grx_overrun"] ∧
    fieldTotal rxSnapshotFields = 102 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem tx_snapshot_fields_exact :
    txSnapshotFields.map SnapshotField.name =
      ["link_up", "led_tx", "tx_full", "tx_over", "valid", "eof", "data", "ip"] ∧
    txSnapshotFields.map SnapshotField.width = [1, 1, 1, 1, 1, 1, 64, 32] ∧
    txSnapshotFields.map SnapshotField.binaryPoint = [0, 0, 0, 0, 0, 0, 0, 0] ∧
    txSnapshotFields.map SnapshotField.typeCode = [2, 2, 2, 2, 2, 2, 0, 0] ∧
    txSnapshotFields.map (fun f => f.source.name) =
      ["grx_led_up", "grx_led_tx", "gtx_afull", "gtx_overflow", "gtx_valid", "gtx_eof",
       "gtx_data", "gtx_dest_ip"] ∧
    fieldTotal txSnapshotFields = 102 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Every remaining source-literal child argument, for every length. -/
theorem snapshot_request_exact (side : SnapshotSide) (s : SnapshotLength) :
    (snapshotRequest side s).requested = requestedSnapshotReference ∧
    (snapshotRequest side s).resolved = forwardedSnapshotReference ∧
    (snapshotRequest side s).storage = "bram" ∧
    (snapshotRequest side s).dramDimm = "2" ∧
    (snapshotRequest side s).dramClock = "250" ∧
    (snapshotRequest side s).nsamples = s.nsamples ∧
    (snapshotRequest side s).dataWidth = 128 ∧
    (snapshotRequest side s).offset = false ∧
    (snapshotRequest side s).circap = false ∧
    (snapshotRequest side s).value = false ∧
    (snapshotRequest side s).useDsp48 = true ∧
    (snapshotRequest side s).delay = 5 ∧
    (snapshotRequest side s).extraNames = ["notused"] ∧
    (snapshotRequest side s).extraWidths = [32] ∧
    (snapshotRequest side s).extraBps = [0] ∧
    (snapshotRequest side s).extraTypes = [0] := by
  cases side <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem rx_snapshot_wiring (s : SnapshotLength) :
    (snapshotRequest .rx s).instanceName = "rxs" ∧
    (snapshotRequest .rx s).fields = rxSnapshotFields ∧
    (snapshotRequest .rx s).writeEnable = .grxValid ∧
    (snapshotRequest .rx s).triggerA = .grxValid ∧
    (snapshotRequest .rx s).triggerB = .grxEof :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem tx_snapshot_wiring (s : SnapshotLength) :
    (snapshotRequest .tx s).instanceName = "txs" ∧
    (snapshotRequest .tx s).fields = txSnapshotFields ∧
    (snapshotRequest .tx s).writeEnable = .gtxValid ∧
    (snapshotRequest .tx s).triggerA = .gtxValid ∧
    (snapshotRequest .tx s).triggerB = .gtxEof :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem rx_snapshot_field_types : ∀ f ∈ rxSnapshotFields, f.typeCode ≤ 2 := by decide

theorem tx_snapshot_field_types : ∀ f ∈ txSnapshotFields, f.typeCode ≤ 2 := by decide

/-- Every enabled length on either side passes the forwarded child's mask check:
102 of 128 bits, legal type codes and a positive address width. -/
theorem snapshot_child_legal (side : SnapshotSide) (s : SnapshotLength) (h : s ≠ .off) :
    SnapshotChildLegal (snapshotRequest side s) := by
  have hn : 0 < s.nsamples := by
    cases s
    · exact absurd rfl h
    all_goals decide
  cases side
  · exact ⟨rx_snapshot_field_types, (by show 102 ≤ 128; decide), hn⟩
  · exact ⟨tx_snapshot_field_types, (by show 102 ≤ 128; decide), hn⟩

theorem requested_snapshot_exact (side : SnapshotSide) (s : SnapshotLength) :
    (requestedSnapshot side s = none ↔ s = .off) ∧
    (s ≠ .off → requestedSnapshot side s = some (snapshotRequest side s)) := by
  by_cases h : s = .off
  · simp [requestedSnapshot, h]
  · simp [requestedSnapshot, h]

def registerWidthIssue (width : Int) (name : String) : Option ConfigIssue :=
  if width ≤ 32 then none else some (.oversizedDebugRegister name width)

def counterRequestIssue (width : Int) (q : CounterRequest) : Option ConfigIssue :=
  if q.enabled then
    match q.frameLength with
    | none => registerWidthIssue width q.name
    | some n =>
      if 0 < n then registerWidthIssue width q.name
      else some (.unresolvedFrameWidth q.name n)
  else none

def counterConstructionIssue (width : Int) : List CounterRequest → Option ConfigIssue
  | [] => none
  | q :: qs =>
    match counterRequestIssue width q with
    | some issue => some issue
    | none => counterConstructionIssue width qs

/-- Independent child-domain specification, with no call to the resolver. -/
def CounterDomain (width : Int) (q : CounterRequest) : Prop :=
  q.enabled = true → width ≤ 32 ∧
    match q.frameLength with
    | none => True
    | some n => 0 < n

def CounterFamilyDomain (r : RawConfig) : Prop :=
  ∀ q ∈ counterRequests r, CounterDomain r.debug_ctr_width q

theorem counter_request_partition (width : Int) (q : CounterRequest) :
    counterRequestIssue width q = none ↔ CounterDomain width q := by
  rcases q with ⟨name, enabled, frameLength⟩
  cases enabled with
  | false => simp [counterRequestIssue, CounterDomain]
  | true =>
    cases frameLength with
    | none =>
      by_cases hw : width ≤ 32 <;>
        simp [counterRequestIssue, registerWidthIssue, CounterDomain, hw]
    | some n =>
      by_cases hn : 0 < n <;> by_cases hw : width ≤ 32 <;>
        simp [counterRequestIssue, registerWidthIssue, CounterDomain, hw, hn]

theorem counter_construction_partition (width : Int) (qs : List CounterRequest) :
    counterConstructionIssue width qs = none ↔ ∀ q ∈ qs, CounterDomain width q := by
  induction qs with
  | nil => simp [counterConstructionIssue]
  | cons q qs ih =>
    cases hq : counterRequestIssue width q with
    | none =>
      have hlegal := (counter_request_partition width q).mp hq
      simp [counterConstructionIssue, hq, ih, hlegal]
    | some issue =>
      have hbad : ¬ CounterDomain width q := by
        intro hlegal
        have heq := (counter_request_partition width q).mpr hlegal
        simp [hq] at heq
      simp [counterConstructionIssue, hq, hbad]

/-- The complete supported clean-source domain. All eight `rxsnaplen` and all
eight `txsnaplen` choices are included: every enabled choice requests the
forwarded `bitfield_snapshot` child with a legal argument set
(`snapshot_child_legal`). -/
def ResolvedDomain (r : RawConfig) : Prop :=
  0 < r.debug_ctr_width ∧ CounterFamilyDomain r

def resolveConfig (r : RawConfig) : Except ConfigIssue RawConfig :=
  if 0 < r.debug_ctr_width then
    match counterConstructionIssue r.debug_ctr_width (counterRequests r) with
    | some issue => .error issue
    | none => .ok r
  else .error (.nonpositiveDebugWidth r.debug_ctr_width)

/-- Executable resolution succeeds exactly on the independent configuration
domain, for every selection of fields, flags and signed dimensions. -/
theorem configuration_partition (r : RawConfig) :
    resolveConfig r = .ok r ↔ ResolvedDomain r := by
  by_cases hw : 0 < r.debug_ctr_width
  · cases hc : counterConstructionIssue r.debug_ctr_width (counterRequests r) with
    | none =>
      have hlegal : CounterFamilyDomain r :=
        (counter_construction_partition r.debug_ctr_width (counterRequests r)).mp hc
      simp [resolveConfig, hw, hc, ResolvedDomain, hlegal]
    | some issue =>
      have hbad : ¬ CounterFamilyDomain r := by
        intro hlegal
        have heq := (counter_construction_partition r.debug_ctr_width
          (counterRequests r)).mpr hlegal
        simp [hc] at heq
      simp [resolveConfig, hw, hc, ResolvedDomain, hbad]
  · simp [resolveConfig, hw, ResolvedDomain]

theorem configuration_preserves_fields (r out : RawConfig)
    (h : resolveConfig r = .ok out) : out = r := by
  by_cases hw : 0 < r.debug_ctr_width
  · cases hc : counterConstructionIssue r.debug_ctr_width (counterRequests r) with
    | some issue => simp [resolveConfig, hw, hc] at h
    | none =>
      simp [resolveConfig, hw, hc] at h
      exact h.symm
  · simp [resolveConfig, hw] at h

theorem parent_width_first (r : RawConfig) (h : ¬ 0 < r.debug_ctr_width) :
    resolveConfig r = .error (.nonpositiveDebugWidth r.debug_ctr_width) := by
  simp [resolveConfig, h]

theorem counter_issue_classified (r : RawConfig) (issue : ConfigIssue)
    (hw : 0 < r.debug_ctr_width)
    (hc : counterConstructionIssue r.debug_ctr_width (counterRequests r) = some issue) :
    resolveConfig r = .error issue := by
  simp [resolveConfig, hw, hc]

/-- Snapshot choices never affect resolution: every one of the 8x8 RX/TX
snapshot selections is supported whenever the debug-counter domain holds. -/
theorem every_snapshot_choice_supported (r : RawConfig) (rxs txs : SnapshotLength)
    (h : ResolvedDomain r) :
    resolveConfig { r with rxsnaplen := rxs, txsnaplen := txs } =
      .ok { r with rxsnaplen := rxs, txsnaplen := txs } :=
  (configuration_partition _).mpr h

theorem default_configuration_supported : resolveConfig defaultConfig = .ok defaultConfig := rfl

/-- All flag combinations have useful supported configurations; no enumeration
of 2^11 cases or assumption of a desired stream result is required. -/
theorem arbitrary_counter_selection_supported (r : RawConfig)
    (hw : 0 < r.debug_ctr_width) (hm : r.debug_ctr_width ≤ 32)
    (ht : 0 < r.txerrctr_len) (hr : 0 < r.rxerrctr_len) :
    resolveConfig r = .ok r := by
  apply (configuration_partition r).mpr
  refine ⟨hw, ?_⟩
  simp [CounterFamilyDomain, counterRequests, CounterDomain, hm, ht, hr]

def disabledCounterConfig (width txLength rxLength : Int) : RawConfig :=
  { defaultConfig with
    debug_ctr_width := width
    txerrctr_len := txLength
    rxerrctr_len := rxLength }

theorem disabled_children_impose_no_bounds (width txLength rxLength : Int)
    (hw : 0 < width) :
    resolveConfig (disabledCounterConfig width txLength rxLength) =
      .ok (disabledCounterConfig width txLength rxLength) := by
  simp [resolveConfig, disabledCounterConfig, defaultConfig, hw, counterRequests,
    counterConstructionIssue, counterRequestIssue]

def oneCounterConfig (name : String) (width : Int) : RawConfig :=
  { defaultConfig with
    debug_ctr_width := width
    txctr := name == "txctr"
    txerrctr := name == "txerrctr"
    txofctr := name == "txofctr"
    txfullctr := name == "txfullctr"
    txvldctr := name == "txvldctr"
    rxctr := name == "rxctr"
    rxerrctr := name == "rxerrctr"
    rxofctr := name == "rxofctr"
    rxbadctr := name == "rxbadctr"
    rxvldctr := name == "rxvldctr"
    rxeofctr := name == "rxeofctr" }

theorem each_counter_width_witness (name : String) (width : Int)
    (hw : 0 < width) (hm : width ≤ 32) :
    resolveConfig (oneCounterConfig name width) = .ok (oneCounterConfig name width) := by
  apply arbitrary_counter_selection_supported
  · exact hw
  · exact hm
  · change (0 : Int) < 100
    decide
  · change (0 : Int) < 100
    decide

/-- Both snapshots enabled, at the shortest and longest lengths, resolve. -/
theorem both_snapshots_enabled_supported :
    resolveConfig { defaultConfig with rxsnaplen := .depth256, txsnaplen := .depth16384 } =
      .ok { defaultConfig with rxsnaplen := .depth256, txsnaplen := .depth16384 } := rfl

theorem first_counter_width_boundary :
    resolveConfig { defaultConfig with
      txctr := true
      debug_ctr_width := 33
      txerrctr := true
      txerrctr_len := 0 } =
      .error (.oversizedDebugRegister "txctr" 33) := rfl

theorem frame_domain_precedes_its_register_boundary :
    resolveConfig { defaultConfig with
      debug_ctr_width := 33
      txerrctr := true
      txerrctr_len := 0 } =
      .error (.unresolvedFrameWidth "txerrctr" 0) := rfl

def commonVisibleParameters : List String :=
  ["rx_dist_ram", "large_frames", "show_param", "debug_ctr_width", "txctr",
   "txerrctr", "txofctr", "txfullctr", "txvldctr", "txsnaplen", "rxctr",
   "rxerrctr", "rxofctr", "rxbadctr", "rxvldctr", "rxeofctr", "rxsnaplen"]

def hardwareVisibleParameters (r : RawConfig) (hardware : String) : List String :=
  if hardware = "ROACH2:sx475t" then
    ["flavour", "slot"] ++
      (if r.flavour = "cx4" then ["port_r2_cx4"]
       else if r.flavour = "sfp+" then ["port_r2_sfpp"] else [])
  else ["port_r1"]

def implementationVisibleParameters (r : RawConfig) (hardware : String) : List String :=
  if r.show_param then
    ["fab_en", "fab_mac", "fab_ip", "fab_udp", "fab_gate", "cpu_rx_en", "cpu_tx_en"] ++
    (if hardware = "ROACH2:sx475t" then
       ["pre_emph_r2", "swing_r2", "post_emph_r2", "rxeqmix_r2", "ttl", "promisc_mode"]
     else ["pre_emph", "swing"])
  else []

def callbackVisibleParameters (r : RawConfig) (hardware : String) : List String :=
  commonVisibleParameters ++ hardwareVisibleParameters r hardware ++
    implementationVisibleParameters r hardware

inductive CallbackResult where
  | maskTypeMismatch
  | xsgWarning (unchanged : List String)
  | applied (visible : List String)
  deriving DecidableEq

def runCallback (r : RawConfig) (maskType hardware : String)
    (xsgCount : Nat) (previous : List String) : CallbackResult :=
  if maskType = "ten_gbe" then
    if xsgCount = 1 then .applied (callbackVisibleParameters r hardware)
    else .xsgWarning previous
  else .maskTypeMismatch

theorem callback_mask_type_precedes_xsg (r : RawConfig) (maskType hardware : String)
    (count : Nat) (previous : List String) (h : maskType ≠ "ten_gbe") :
    runCallback r maskType hardware count previous = .maskTypeMismatch := by
  simp [runCallback, h]

theorem callback_xsg_count_preserves_visibility (r : RawConfig) (hardware : String)
    (count : Nat) (previous : List String) (h : count ≠ 1) :
    runCallback r "ten_gbe" hardware count previous = .xsgWarning previous := by
  simp [runCallback, h]

theorem callback_single_xsg (r : RawConfig) (hardware : String) (previous : List String) :
    runCallback r "ten_gbe" hardware 1 previous =
      .applied (callbackVisibleParameters r hardware) := by
  simp [runCallback]

theorem callback_roach2_cx4 (r : RawConfig) (h : r.flavour = "cx4") :
    hardwareVisibleParameters r "ROACH2:sx475t" = ["flavour", "slot", "port_r2_cx4"] := by
  simp [hardwareVisibleParameters, h]

theorem callback_roach2_sfpp (r : RawConfig) (h : r.flavour = "sfp+") :
    hardwareVisibleParameters r "ROACH2:sx475t" = ["flavour", "slot", "port_r2_sfpp"] := by
  simp [hardwareVisibleParameters, h]

theorem callback_other_hardware (r : RawConfig) (hardware : String)
    (h : hardware ≠ "ROACH2:sx475t") :
    hardwareVisibleParameters r hardware = ["port_r1"] := by
  simp [hardwareVisibleParameters, h]

theorem callback_hidden_implementation (r : RawConfig) (hardware : String)
    (h : r.show_param = false) : implementationVisibleParameters r hardware = [] := by
  simp [implementationVisibleParameters, h]

theorem general_callback_hides_error_lengths (r : RawConfig) (hardware : String) :
    "txerrctr_len" ∉ callbackVisibleParameters r hardware ∧
    "rxerrctr_len" ∉ callbackVisibleParameters r hardware := by
  by_cases hh : hardware = "ROACH2:sx475t" <;>
    by_cases hf : r.flavour = "cx4" <;>
    by_cases hs : r.flavour = "sfp+" <;>
    cases hp : r.show_param <;>
    simp [callbackVisibleParameters, commonVisibleParameters,
      hardwareVisibleParameters, implementationVisibleParameters, hh, hf, hs, hp]

/-- The two individual checkbox callbacks update their own length visibility.
The general callback above subsequently hides those lengths again. -/
def errorLengthVisibility (r : RawConfig) (previous : String → Bool) (name : String) : Bool :=
  if name = "txerrctr_len" then r.txerrctr
  else if name = "rxerrctr_len" then r.rxerrctr else previous name

theorem individual_error_length_callbacks (r : RawConfig) (previous : String → Bool) :
    errorLengthVisibility r previous "txerrctr_len" = r.txerrctr ∧
    errorLengthVisibility r previous "rxerrctr_len" = r.rxerrctr := by
  simp [errorLengthVisibility]


/-! The full stored incidence graph uses persistent block identities. Gateway path
renaming changes labels only; `gateway_names_agree` binds those names separately.
The generated fragments below add every optional counter/snapshot block and wire.
-/
abbrev SourceWire := String × Nat × String × Nat

structure SourceGraph where
  nodes : List String
  wires : List SourceWire
  deriving DecidableEq

def storedNodeNames : List String :=
  [
    "rst",
    "tx_data",
    "tx_valid",
    "tx_dest_ip",
    "tx_dest_port",
    "tx_end_of_frame",
    "rx_ack",
    "rx_overrun_ack",
    "Constant1",
    "Constant10",
    "Constant11",
    "Constant12",
    "Constant2",
    "Constant3",
    "Constant4",
    "Constant5",
    "Constant6",
    "Constant7",
    "Constant8",
    "Constant9",
    "Goto",
    "Goto1",
    "Goto10",
    "Goto11",
    "Goto12",
    "Goto13",
    "Goto14",
    "Goto15",
    "Goto16",
    "Goto17",
    "Goto18",
    "Goto2",
    "Goto3",
    "Goto4",
    "Goto5",
    "Goto6",
    "Goto7",
    "Goto8",
    "Goto9",
    "Terminator",
    "Terminator1",
    "Terminator2",
    "Terminator3",
    "Terminator5",
    "Terminator6",
    "Terminator7",
    "Terminator8",
    "convert_rst",
    "convert_rx_ack",
    "convert_rx_overrun_ack",
    "convert_tx_data",
    "convert_tx_dest_ip",
    "convert_tx_end_of_frame",
    "convert_tx_port",
    "convert_tx_valid",
    "xps_library_IO_ten_gbe_led_rx",
    "xps_library_IO_ten_gbe_led_tx",
    "xps_library_IO_ten_gbe_led_up",
    "xps_library_IO_ten_gbe_rst",
    "xps_library_IO_ten_gbe_rx_ack",
    "xps_library_IO_ten_gbe_rx_bad_frame",
    "xps_library_IO_ten_gbe_rx_data",
    "xps_library_IO_ten_gbe_rx_end_of_frame",
    "xps_library_IO_ten_gbe_rx_overrun",
    "xps_library_IO_ten_gbe_rx_overrun_ack",
    "xps_library_IO_ten_gbe_rx_source_ip",
    "xps_library_IO_ten_gbe_rx_source_port",
    "xps_library_IO_ten_gbe_rx_valid",
    "xps_library_IO_ten_gbe_tx_afull",
    "xps_library_IO_ten_gbe_tx_data",
    "xps_library_IO_ten_gbe_tx_dest_ip",
    "xps_library_IO_ten_gbe_tx_dest_port",
    "xps_library_IO_ten_gbe_tx_end_of_frame",
    "xps_library_IO_ten_gbe_tx_overflow",
    "xps_library_IO_ten_gbe_tx_valid",
    "led_up",
    "led_rx",
    "led_tx",
    "tx_afull",
    "tx_overflow",
    "rx_data",
    "rx_valid",
    "rx_source_ip",
    "rx_source_port",
    "rx_end_of_frame",
    "rx_bad_frame",
    "rx_overrun"
  ]

def storedWires : List SourceWire :=
  [
    ("xps_library_IO_ten_gbe_tx_overflow", 1, "Goto8", 1),
    ("xps_library_IO_ten_gbe_tx_overflow", 1, "tx_overflow", 1),
    ("Constant12", 1, "xps_library_IO_ten_gbe_tx_overflow", 1),
    ("rx_overrun_ack", 1, "Goto6", 1),
    ("rx_overrun_ack", 1, "convert_rx_overrun_ack", 1),
    ("convert_rx_overrun_ack", 1, "xps_library_IO_ten_gbe_rx_overrun_ack", 1),
    ("xps_library_IO_ten_gbe_rx_overrun_ack", 1, "Terminator6", 1),
    ("Constant11", 1, "xps_library_IO_ten_gbe_rx_overrun", 1),
    ("xps_library_IO_ten_gbe_rx_overrun", 1, "Goto15", 1),
    ("xps_library_IO_ten_gbe_rx_overrun", 1, "rx_overrun", 1),
    ("Constant5", 1, "xps_library_IO_ten_gbe_rx_bad_frame", 1),
    ("xps_library_IO_ten_gbe_rx_bad_frame", 1, "Goto14", 1),
    ("xps_library_IO_ten_gbe_rx_bad_frame", 1, "rx_bad_frame", 1),
    ("rx_ack", 1, "Goto5", 1),
    ("rx_ack", 1, "convert_rx_ack", 1),
    ("convert_rx_ack", 1, "xps_library_IO_ten_gbe_rx_ack", 1),
    ("xps_library_IO_ten_gbe_rx_data", 1, "Goto9", 1),
    ("xps_library_IO_ten_gbe_rx_data", 1, "rx_data", 1),
    ("tx_data", 1, "Goto1", 1),
    ("tx_data", 1, "convert_tx_data", 1),
    ("convert_tx_data", 1, "xps_library_IO_ten_gbe_tx_data", 1),
    ("tx_dest_ip", 1, "Goto2", 1),
    ("tx_dest_ip", 1, "convert_tx_dest_ip", 1),
    ("convert_tx_dest_ip", 1, "xps_library_IO_ten_gbe_tx_dest_ip", 1),
    ("tx_valid", 1, "Goto", 1),
    ("tx_valid", 1, "convert_tx_valid", 1),
    ("convert_tx_valid", 1, "xps_library_IO_ten_gbe_tx_valid", 1),
    ("xps_library_IO_ten_gbe_tx_afull", 1, "Goto7", 1),
    ("xps_library_IO_ten_gbe_tx_afull", 1, "tx_afull", 1),
    ("xps_library_IO_ten_gbe_tx_data", 1, "Terminator", 1),
    ("xps_library_IO_ten_gbe_tx_dest_ip", 1, "Terminator1", 1),
    ("xps_library_IO_ten_gbe_tx_valid", 1, "Terminator2", 1),
    ("Constant2", 1, "xps_library_IO_ten_gbe_tx_afull", 1),
    ("Constant6", 1, "xps_library_IO_ten_gbe_rx_data", 1),
    ("xps_library_IO_ten_gbe_rx_ack", 1, "Terminator3", 1),
    ("Constant7", 1, "xps_library_IO_ten_gbe_rx_valid", 1),
    ("xps_library_IO_ten_gbe_rx_valid", 1, "Goto10", 1),
    ("xps_library_IO_ten_gbe_rx_valid", 1, "rx_valid", 1),
    ("rst", 1, "convert_rst", 1),
    ("convert_rst", 1, "xps_library_IO_ten_gbe_rst", 1),
    ("xps_library_IO_ten_gbe_rst", 1, "Terminator5", 1),
    ("tx_dest_port", 1, "Goto3", 1),
    ("tx_dest_port", 1, "convert_tx_port", 1),
    ("convert_tx_port", 1, "xps_library_IO_ten_gbe_tx_dest_port", 1),
    ("xps_library_IO_ten_gbe_tx_dest_port", 1, "Terminator7", 1),
    ("tx_end_of_frame", 1, "Goto4", 1),
    ("tx_end_of_frame", 1, "convert_tx_end_of_frame", 1),
    ("convert_tx_end_of_frame", 1, "xps_library_IO_ten_gbe_tx_end_of_frame", 1),
    ("xps_library_IO_ten_gbe_tx_end_of_frame", 1, "Terminator8", 1),
    ("xps_library_IO_ten_gbe_rx_source_ip", 1, "Goto11", 1),
    ("xps_library_IO_ten_gbe_rx_source_ip", 1, "rx_source_ip", 1),
    ("Constant8", 1, "xps_library_IO_ten_gbe_rx_source_ip", 1),
    ("Constant9", 1, "xps_library_IO_ten_gbe_rx_source_port", 1),
    ("xps_library_IO_ten_gbe_rx_source_port", 1, "Goto12", 1),
    ("xps_library_IO_ten_gbe_rx_source_port", 1, "rx_source_port", 1),
    ("Constant10", 1, "xps_library_IO_ten_gbe_rx_end_of_frame", 1),
    ("xps_library_IO_ten_gbe_rx_end_of_frame", 1, "Goto13", 1),
    ("xps_library_IO_ten_gbe_rx_end_of_frame", 1, "rx_end_of_frame", 1),
    ("Constant1", 1, "xps_library_IO_ten_gbe_led_up", 1),
    ("xps_library_IO_ten_gbe_led_up", 1, "Goto16", 1),
    ("xps_library_IO_ten_gbe_led_up", 1, "led_up", 1),
    ("Constant3", 1, "xps_library_IO_ten_gbe_led_rx", 1),
    ("xps_library_IO_ten_gbe_led_rx", 1, "Goto17", 1),
    ("xps_library_IO_ten_gbe_led_rx", 1, "led_rx", 1),
    ("Constant4", 1, "xps_library_IO_ten_gbe_led_tx", 1),
    ("xps_library_IO_ten_gbe_led_tx", 1, "Goto18", 1),
    ("xps_library_IO_ten_gbe_led_tx", 1, "led_tx", 1)
  ]

def requiredStoredNodeNames : List String :=
  [
    "rst",
    "tx_data",
    "tx_valid",
    "tx_dest_ip",
    "tx_dest_port",
    "tx_end_of_frame",
    "rx_ack",
    "rx_overrun_ack",
    "Constant1",
    "Constant10",
    "Constant11",
    "Constant12",
    "Constant2",
    "Constant3",
    "Constant4",
    "Constant5",
    "Constant6",
    "Constant7",
    "Constant8",
    "Constant9",
    "Goto",
    "Goto1",
    "Goto10",
    "Goto11",
    "Goto12",
    "Goto13",
    "Goto14",
    "Goto15",
    "Goto16",
    "Goto17",
    "Goto18",
    "Goto2",
    "Goto3",
    "Goto4",
    "Goto5",
    "Goto6",
    "Goto7",
    "Goto8",
    "Goto9",
    "Terminator",
    "Terminator1",
    "Terminator2",
    "Terminator3",
    "Terminator5",
    "Terminator6",
    "Terminator7",
    "Terminator8",
    "convert_rst",
    "convert_rx_ack",
    "convert_rx_overrun_ack",
    "convert_tx_data",
    "convert_tx_dest_ip",
    "convert_tx_end_of_frame",
    "convert_tx_port",
    "convert_tx_valid",
    "xps_library_IO_ten_gbe_led_rx",
    "xps_library_IO_ten_gbe_led_tx",
    "xps_library_IO_ten_gbe_led_up",
    "xps_library_IO_ten_gbe_rst",
    "xps_library_IO_ten_gbe_rx_ack",
    "xps_library_IO_ten_gbe_rx_bad_frame",
    "xps_library_IO_ten_gbe_rx_data",
    "xps_library_IO_ten_gbe_rx_end_of_frame",
    "xps_library_IO_ten_gbe_rx_overrun",
    "xps_library_IO_ten_gbe_rx_overrun_ack",
    "xps_library_IO_ten_gbe_rx_source_ip",
    "xps_library_IO_ten_gbe_rx_source_port",
    "xps_library_IO_ten_gbe_rx_valid",
    "xps_library_IO_ten_gbe_tx_afull",
    "xps_library_IO_ten_gbe_tx_data",
    "xps_library_IO_ten_gbe_tx_dest_ip",
    "xps_library_IO_ten_gbe_tx_dest_port",
    "xps_library_IO_ten_gbe_tx_end_of_frame",
    "xps_library_IO_ten_gbe_tx_overflow",
    "xps_library_IO_ten_gbe_tx_valid",
    "led_up",
    "led_rx",
    "led_tx",
    "tx_afull",
    "tx_overflow",
    "rx_data",
    "rx_valid",
    "rx_source_ip",
    "rx_source_port",
    "rx_end_of_frame",
    "rx_bad_frame",
    "rx_overrun"
  ]

def requiredStoredWires : List SourceWire :=
  [
    ("xps_library_IO_ten_gbe_tx_overflow", 1, "Goto8", 1),
    ("xps_library_IO_ten_gbe_tx_overflow", 1, "tx_overflow", 1),
    ("Constant12", 1, "xps_library_IO_ten_gbe_tx_overflow", 1),
    ("rx_overrun_ack", 1, "Goto6", 1),
    ("rx_overrun_ack", 1, "convert_rx_overrun_ack", 1),
    ("convert_rx_overrun_ack", 1, "xps_library_IO_ten_gbe_rx_overrun_ack", 1),
    ("xps_library_IO_ten_gbe_rx_overrun_ack", 1, "Terminator6", 1),
    ("Constant11", 1, "xps_library_IO_ten_gbe_rx_overrun", 1),
    ("xps_library_IO_ten_gbe_rx_overrun", 1, "Goto15", 1),
    ("xps_library_IO_ten_gbe_rx_overrun", 1, "rx_overrun", 1),
    ("Constant5", 1, "xps_library_IO_ten_gbe_rx_bad_frame", 1),
    ("xps_library_IO_ten_gbe_rx_bad_frame", 1, "Goto14", 1),
    ("xps_library_IO_ten_gbe_rx_bad_frame", 1, "rx_bad_frame", 1),
    ("rx_ack", 1, "Goto5", 1),
    ("rx_ack", 1, "convert_rx_ack", 1),
    ("convert_rx_ack", 1, "xps_library_IO_ten_gbe_rx_ack", 1),
    ("xps_library_IO_ten_gbe_rx_data", 1, "Goto9", 1),
    ("xps_library_IO_ten_gbe_rx_data", 1, "rx_data", 1),
    ("tx_data", 1, "Goto1", 1),
    ("tx_data", 1, "convert_tx_data", 1),
    ("convert_tx_data", 1, "xps_library_IO_ten_gbe_tx_data", 1),
    ("tx_dest_ip", 1, "Goto2", 1),
    ("tx_dest_ip", 1, "convert_tx_dest_ip", 1),
    ("convert_tx_dest_ip", 1, "xps_library_IO_ten_gbe_tx_dest_ip", 1),
    ("tx_valid", 1, "Goto", 1),
    ("tx_valid", 1, "convert_tx_valid", 1),
    ("convert_tx_valid", 1, "xps_library_IO_ten_gbe_tx_valid", 1),
    ("xps_library_IO_ten_gbe_tx_afull", 1, "Goto7", 1),
    ("xps_library_IO_ten_gbe_tx_afull", 1, "tx_afull", 1),
    ("xps_library_IO_ten_gbe_tx_data", 1, "Terminator", 1),
    ("xps_library_IO_ten_gbe_tx_dest_ip", 1, "Terminator1", 1),
    ("xps_library_IO_ten_gbe_tx_valid", 1, "Terminator2", 1),
    ("Constant2", 1, "xps_library_IO_ten_gbe_tx_afull", 1),
    ("Constant6", 1, "xps_library_IO_ten_gbe_rx_data", 1),
    ("xps_library_IO_ten_gbe_rx_ack", 1, "Terminator3", 1),
    ("Constant7", 1, "xps_library_IO_ten_gbe_rx_valid", 1),
    ("xps_library_IO_ten_gbe_rx_valid", 1, "Goto10", 1),
    ("xps_library_IO_ten_gbe_rx_valid", 1, "rx_valid", 1),
    ("rst", 1, "convert_rst", 1),
    ("convert_rst", 1, "xps_library_IO_ten_gbe_rst", 1),
    ("xps_library_IO_ten_gbe_rst", 1, "Terminator5", 1),
    ("tx_dest_port", 1, "Goto3", 1),
    ("tx_dest_port", 1, "convert_tx_port", 1),
    ("convert_tx_port", 1, "xps_library_IO_ten_gbe_tx_dest_port", 1),
    ("xps_library_IO_ten_gbe_tx_dest_port", 1, "Terminator7", 1),
    ("tx_end_of_frame", 1, "Goto4", 1),
    ("tx_end_of_frame", 1, "convert_tx_end_of_frame", 1),
    ("convert_tx_end_of_frame", 1, "xps_library_IO_ten_gbe_tx_end_of_frame", 1),
    ("xps_library_IO_ten_gbe_tx_end_of_frame", 1, "Terminator8", 1),
    ("xps_library_IO_ten_gbe_rx_source_ip", 1, "Goto11", 1),
    ("xps_library_IO_ten_gbe_rx_source_ip", 1, "rx_source_ip", 1),
    ("Constant8", 1, "xps_library_IO_ten_gbe_rx_source_ip", 1),
    ("Constant9", 1, "xps_library_IO_ten_gbe_rx_source_port", 1),
    ("xps_library_IO_ten_gbe_rx_source_port", 1, "Goto12", 1),
    ("xps_library_IO_ten_gbe_rx_source_port", 1, "rx_source_port", 1),
    ("Constant10", 1, "xps_library_IO_ten_gbe_rx_end_of_frame", 1),
    ("xps_library_IO_ten_gbe_rx_end_of_frame", 1, "Goto13", 1),
    ("xps_library_IO_ten_gbe_rx_end_of_frame", 1, "rx_end_of_frame", 1),
    ("Constant1", 1, "xps_library_IO_ten_gbe_led_up", 1),
    ("xps_library_IO_ten_gbe_led_up", 1, "Goto16", 1),
    ("xps_library_IO_ten_gbe_led_up", 1, "led_up", 1),
    ("Constant3", 1, "xps_library_IO_ten_gbe_led_rx", 1),
    ("xps_library_IO_ten_gbe_led_rx", 1, "Goto17", 1),
    ("xps_library_IO_ten_gbe_led_rx", 1, "led_rx", 1),
    ("Constant4", 1, "xps_library_IO_ten_gbe_led_tx", 1),
    ("xps_library_IO_ten_gbe_led_tx", 1, "Goto18", 1),
    ("xps_library_IO_ten_gbe_led_tx", 1, "led_tx", 1)
  ]

theorem full_stored_graph_contract :
    storedNodeNames = requiredStoredNodeNames ∧ storedWires = requiredStoredWires ∧
    storedNodeNames.length = 87 ∧ storedWires.length = 67 := by decide

inductive CounterForm where
  | simple | frame | packet
  deriving DecidableEq

def counterGraph (enabled : Bool) (name : String) (form : CounterForm) (useAck : Bool) : SourceGraph :=
  if enabled then {
    nodes := [name ++ "_fromdbg", name ++ "_fromsrc", name ++ "_del1",
      name ++ "_ctr", name ++ "_del2", name] ++
    (match form with
    | .simple => []
    | .frame => [name ++ "_fromeof", name ++ "_nobad", name ++ "_errchk"]
    | .packet => [name ++ "_fromeof", name ++ "_and"])
    wires := [(name ++ "_fromdbg", 1, name ++ "_del1", 1),
     (name ++ "_del1", 1, name ++ "_ctr", 1),
     (name ++ "_ctr", 1, name ++ "_del2", 1),
     (name ++ "_del2", 1, name, 1)] ++
    (match form with
    | .simple => [(name ++ "_fromsrc", 1, name ++ "_ctr", 2)]
    | .frame => [(name ++ "_fromsrc", 1, name ++ "_errchk", 1),
       (name ++ "_fromeof", 1, name ++ "_errchk", 2),
       (name ++ "_nobad", 1, name ++ "_errchk", 3),
       (name ++ "_errchk", 1, name ++ "_ctr", 2)]
    | .packet => [(name ++ "_fromeof", 1, name ++ "_and", 1),
       (name ++ "_fromsrc", 1, name ++ "_and", 2),
       (name ++ "_and", 1, name ++ "_ctr", 2)] ++
       (if useAck then [("convert_rx_ack", 1, name ++ "_and", 3)] else []))
  } else ⟨[], []⟩

def requiredCounterNodes (enabled : Bool) (name : String) (form : CounterForm) : List String :=
  if enabled then [name ++ "_fromdbg", name ++ "_fromsrc", name ++ "_del1",
      name ++ "_ctr", name ++ "_del2", name] ++
    (match form with
    | .simple => []
    | .frame => [name ++ "_fromeof", name ++ "_nobad", name ++ "_errchk"]
    | .packet => [name ++ "_fromeof", name ++ "_and"]) else []

def requiredCounterWires (enabled : Bool) (name : String) (form : CounterForm) (useAck : Bool) : List SourceWire :=
  if enabled then [(name ++ "_fromdbg", 1, name ++ "_del1", 1),
     (name ++ "_del1", 1, name ++ "_ctr", 1),
     (name ++ "_ctr", 1, name ++ "_del2", 1),
     (name ++ "_del2", 1, name, 1)] ++
    (match form with
    | .simple => [(name ++ "_fromsrc", 1, name ++ "_ctr", 2)]
    | .frame => [(name ++ "_fromsrc", 1, name ++ "_errchk", 1),
       (name ++ "_fromeof", 1, name ++ "_errchk", 2),
       (name ++ "_nobad", 1, name ++ "_errchk", 3),
       (name ++ "_errchk", 1, name ++ "_ctr", 2)]
    | .packet => [(name ++ "_fromeof", 1, name ++ "_and", 1),
       (name ++ "_fromsrc", 1, name ++ "_and", 2),
       (name ++ "_and", 1, name ++ "_ctr", 2)] ++
       (if useAck then [("convert_rx_ack", 1, name ++ "_and", 3)] else [])) else []

theorem counter_graph_contract (enabled : Bool) (name : String) (form : CounterForm) (useAck : Bool) :
    (counterGraph enabled name form useAck).nodes = requiredCounterNodes enabled name form ∧
    (counterGraph enabled name form useAck).wires = requiredCounterWires enabled name form useAck := by
  cases enabled <;> cases form <;> cases useAck <;> constructor <;> rfl

theorem counter_graph_nodes (e : Bool) (n : String) (f : CounterForm) (a : Bool) :
    (counterGraph e n f a).nodes = requiredCounterNodes e n f := (counter_graph_contract e n f a).1

theorem counter_graph_wires (e : Bool) (n : String) (f : CounterForm) (a : Bool) :
    (counterGraph e n f a).wires = requiredCounterWires e n f a := (counter_graph_contract e n f a).2

def snapshotGraph (enabled : Bool) (name gate : String) : SourceGraph :=
  if enabled then {
    nodes := [name, gate, name ++ "_fr0", name ++ "_fr1", name ++ "_fr2", name ++ "_fr3",
      name ++ "_fr4", name ++ "_fr5", name ++ "_fr6", name ++ "_fr7", name ++ "_frwe",
      name ++ "_frtrig1", name ++ "_frtrig2"]
    wires := [(name ++ "_fr0", 1, name, 1), (name ++ "_fr1", 1, name, 2),
      (name ++ "_fr2", 1, name, 3), (name ++ "_fr3", 1, name, 4),
      (name ++ "_fr4", 1, name, 5), (name ++ "_fr5", 1, name, 6),
      (name ++ "_fr6", 1, name, 7), (name ++ "_fr7", 1, name, 8),
      (name ++ "_frwe", 1, name, 9), (name ++ "_frtrig1", 1, gate, 1),
      (name ++ "_frtrig2", 1, gate, 2), (gate, 1, name, 10)]
  } else ⟨[], []⟩

def requiredSnapshotNodes (enabled : Bool) (name gate : String) : List String :=
  if enabled then [name, gate, name ++ "_fr0", name ++ "_fr1", name ++ "_fr2", name ++ "_fr3",
      name ++ "_fr4", name ++ "_fr5", name ++ "_fr6", name ++ "_fr7", name ++ "_frwe",
      name ++ "_frtrig1", name ++ "_frtrig2"] else []

def requiredSnapshotWires (enabled : Bool) (name gate : String) : List SourceWire :=
  if enabled then [(name ++ "_fr0", 1, name, 1), (name ++ "_fr1", 1, name, 2),
      (name ++ "_fr2", 1, name, 3), (name ++ "_fr3", 1, name, 4),
      (name ++ "_fr4", 1, name, 5), (name ++ "_fr5", 1, name, 6),
      (name ++ "_fr6", 1, name, 7), (name ++ "_fr7", 1, name, 8),
      (name ++ "_frwe", 1, name, 9), (name ++ "_frtrig1", 1, gate, 1),
      (name ++ "_frtrig2", 1, gate, 2), (gate, 1, name, 10)] else []

theorem snapshot_graph_contract (enabled : Bool) (name gate : String) :
    (snapshotGraph enabled name gate).nodes = requiredSnapshotNodes enabled name gate ∧
    (snapshotGraph enabled name gate).wires = requiredSnapshotWires enabled name gate := by
  cases enabled <;> constructor <;> rfl

theorem snapshot_graph_nodes (e : Bool) (n g : String) :
    (snapshotGraph e n g).nodes = requiredSnapshotNodes e n g := (snapshot_graph_contract e n g).1

theorem snapshot_graph_wires (e : Bool) (n g : String) :
    (snapshotGraph e n g).wires = requiredSnapshotWires e n g := (snapshot_graph_contract e n g).2

def generatedGraph (r : RawConfig) : SourceGraph where
  nodes := storedNodeNames
    ++ (if anyCounter r then ["debug_rst", "debug_rst_goto"] else [])
    ++ (counterGraph r.txctr "txctr" .packet false).nodes
    ++ (counterGraph r.txerrctr "txerrctr" .frame false).nodes
    ++ (counterGraph r.txofctr "txofctr" .simple false).nodes
    ++ (counterGraph r.txfullctr "txfullctr" .simple false).nodes
    ++ (counterGraph r.txvldctr "txvldctr" .simple false).nodes
    ++ (counterGraph r.rxctr "rxctr" .packet true).nodes
    ++ (counterGraph r.rxerrctr "rxerrctr" .frame false).nodes
    ++ (counterGraph r.rxofctr "rxofctr" .simple false).nodes
    ++ (counterGraph r.rxbadctr "rxbadctr" .simple false).nodes
    ++ (counterGraph r.rxvldctr "rxvldctr" .simple false).nodes
    ++ (counterGraph r.rxeofctr "rxeofctr" .simple false).nodes
    ++ (snapshotGraph (decide (r.rxsnaplen ≠ .off)) "rxs" "rxsnap_and").nodes
    ++ (snapshotGraph (decide (r.txsnaplen ≠ .off)) "txs" "txsnap_and").nodes
  wires := storedWires
    ++ (if anyCounter r then [("debug_rst", 1, "debug_rst_goto", 1)] else [])
    ++ (counterGraph r.txctr "txctr" .packet false).wires
    ++ (counterGraph r.txerrctr "txerrctr" .frame false).wires
    ++ (counterGraph r.txofctr "txofctr" .simple false).wires
    ++ (counterGraph r.txfullctr "txfullctr" .simple false).wires
    ++ (counterGraph r.txvldctr "txvldctr" .simple false).wires
    ++ (counterGraph r.rxctr "rxctr" .packet true).wires
    ++ (counterGraph r.rxerrctr "rxerrctr" .frame false).wires
    ++ (counterGraph r.rxofctr "rxofctr" .simple false).wires
    ++ (counterGraph r.rxbadctr "rxbadctr" .simple false).wires
    ++ (counterGraph r.rxvldctr "rxvldctr" .simple false).wires
    ++ (counterGraph r.rxeofctr "rxeofctr" .simple false).wires
    ++ (snapshotGraph (decide (r.rxsnaplen ≠ .off)) "rxs" "rxsnap_and").wires
    ++ (snapshotGraph (decide (r.txsnaplen ≠ .off)) "txs" "txsnap_and").wires

def requiredNodeNames (r : RawConfig) : List String :=
  requiredStoredNodeNames
    ++ (if anyCounter r then ["debug_rst", "debug_rst_goto"] else [])
    ++ requiredCounterNodes r.txctr "txctr" .packet
    ++ requiredCounterNodes r.txerrctr "txerrctr" .frame
    ++ requiredCounterNodes r.txofctr "txofctr" .simple
    ++ requiredCounterNodes r.txfullctr "txfullctr" .simple
    ++ requiredCounterNodes r.txvldctr "txvldctr" .simple
    ++ requiredCounterNodes r.rxctr "rxctr" .packet
    ++ requiredCounterNodes r.rxerrctr "rxerrctr" .frame
    ++ requiredCounterNodes r.rxofctr "rxofctr" .simple
    ++ requiredCounterNodes r.rxbadctr "rxbadctr" .simple
    ++ requiredCounterNodes r.rxvldctr "rxvldctr" .simple
    ++ requiredCounterNodes r.rxeofctr "rxeofctr" .simple
    ++ requiredSnapshotNodes (decide (r.rxsnaplen ≠ .off)) "rxs" "rxsnap_and"
    ++ requiredSnapshotNodes (decide (r.txsnaplen ≠ .off)) "txs" "txsnap_and"

def requiredWires (r : RawConfig) : List SourceWire :=
  requiredStoredWires
    ++ (if anyCounter r then [("debug_rst", 1, "debug_rst_goto", 1)] else [])
    ++ requiredCounterWires r.txctr "txctr" .packet false
    ++ requiredCounterWires r.txerrctr "txerrctr" .frame false
    ++ requiredCounterWires r.txofctr "txofctr" .simple false
    ++ requiredCounterWires r.txfullctr "txfullctr" .simple false
    ++ requiredCounterWires r.txvldctr "txvldctr" .simple false
    ++ requiredCounterWires r.rxctr "rxctr" .packet true
    ++ requiredCounterWires r.rxerrctr "rxerrctr" .frame false
    ++ requiredCounterWires r.rxofctr "rxofctr" .simple false
    ++ requiredCounterWires r.rxbadctr "rxbadctr" .simple false
    ++ requiredCounterWires r.rxvldctr "rxvldctr" .simple false
    ++ requiredCounterWires r.rxeofctr "rxeofctr" .simple false
    ++ requiredSnapshotWires (decide (r.rxsnaplen ≠ .off)) "rxs" "rxsnap_and"
    ++ requiredSnapshotWires (decide (r.txsnaplen ≠ .off)) "txs" "txsnap_and"

/-- Every stored and conditional node and wire is covered, without a connectivity premise. -/
theorem full_generated_graph_contract (r : RawConfig) :
    (generatedGraph r).nodes = requiredNodeNames r ∧
    (generatedGraph r).wires = requiredWires r := by
  simp only [generatedGraph, requiredNodeNames, requiredWires,
    counter_graph_nodes, counter_graph_wires, snapshot_graph_nodes, snapshot_graph_wires,
    full_stored_graph_contract.1, full_stored_graph_contract.2.1, and_self]

end Casper.Blocks.TenGbe
