import CasperLean.Core.Ports
import CasperLean.Blocks.TenGbe
import CasperLean.Blocks.TenGbeConfig
import CasperLean.Blocks.TenGbeDebug
import CasperLean.Blocks.BitfieldSnapshotContract

/-! Complete resolved wrapper/debug/snapshot composition. Enabled `rxsnaplen` and
`txsnaplen` choices request `casper_library_scopes/bitfield snapshot`, which the
pinned scopes-library `forwardingTable.xml` forwards to `bitfield_snapshot`.
This module proves the exact child request, the From-tag wiring of all ten child
inputs, and the packed field layout through the accepted
`Casper.Blocks.BitfieldSnapshot` packing lemmas. Simulink `add_block` following
the forwarding table, the child's Assert type checks, its BRAM/HDL execution and
the vendor-default `xbsIndex_r4/Logical` latency (the `andLatency` parameter)
remain explicit vendor correspondence boundaries. -/
namespace Casper.Blocks.TenGbe

def selectedCounter (r : RawConfig) : CounterKind → Bool
  | .txPackets => r.txctr | .txErrors => r.txerrctr | .txOverflow => r.txofctr
  | .txFull => r.txfullctr | .txValid => r.txvldctr | .rxPackets => r.rxctr
  | .rxErrors => r.rxerrctr | .rxOverflow => r.rxofctr | .rxBad => r.rxbadctr
  | .rxValid => r.rxvldctr | .rxEof => r.rxeofctr

def resolvedDebugConfig (r : RawConfig) (convertLatency : Nat) : DebugConfig :=
  ⟨r.debug_ctr_width.toNat, r.txerrctr_len.toNat, r.rxerrctr_len.toNat,
    convertLatency, selectedCounter r⟩

def sourceDebugInput (tx : TxInput) (rx : RxInput) (reset : Bool) : DebugInput :=
  ⟨reset, tx.valid, tx.eof, rx.overflow, rx.almostFull,
    rx.valid, rx.eof, rx.overrun, rx.badFrame, tx.ack⟩

def sourceDebugHistory (tx : Nat → TxInput) (rx : Nat → RxInput)
    (reset : Nat → Bool) (t : Nat) : DebugInput := sourceDebugInput (tx t) (rx t) (reset t)

def requestForKind (r : RawConfig) : CounterKind → CounterRequest
  | .txPackets => ⟨"txctr", r.txctr, none⟩
  | .txErrors => ⟨"txerrctr", r.txerrctr, some r.txerrctr_len⟩
  | .txOverflow => ⟨"txofctr", r.txofctr, none⟩
  | .txFull => ⟨"txfullctr", r.txfullctr, none⟩
  | .txValid => ⟨"txvldctr", r.txvldctr, none⟩
  | .rxPackets => ⟨"rxctr", r.rxctr, none⟩
  | .rxErrors => ⟨"rxerrctr", r.rxerrctr, some r.rxerrctr_len⟩
  | .rxOverflow => ⟨"rxofctr", r.rxofctr, none⟩
  | .rxBad => ⟨"rxbadctr", r.rxbadctr, none⟩
  | .rxValid => ⟨"rxvldctr", r.rxvldctr, none⟩
  | .rxEof => ⟨"rxeofctr", r.rxeofctr, none⟩

theorem requestForKind_member (r : RawConfig) (k : CounterKind) :
    requestForKind r k ∈ counterRequests r := by
  cases k <;> simp [requestForKind, counterRequests]

theorem request_enabled_exact (r : RawConfig) (k : CounterKind) :
    (requestForKind r k).enabled = selectedCounter r k := by cases k <;> rfl

theorem resolved_width_positive (r : RawConfig) (h : ResolvedDomain r) :
    0 < (resolvedDebugConfig r 1).width := by
  have hw := h.1
  simp only [resolvedDebugConfig]
  omega

theorem active_width_fits (r : RawConfig) (h : ResolvedDomain r) (k : CounterKind)
    (he : selectedCounter r k = true) : r.debug_ctr_width.toNat ≤ 32 := by
  have hdomain := h.2 (requestForKind r k) (requestForKind_member r k)
  have hen : (requestForKind r k).enabled = true := by
    rw [request_enabled_exact]; exact he
  have hw := (hdomain hen).1
  omega

theorem active_frame_domains (r : RawConfig) (h : ResolvedDomain r) :
    (r.txerrctr = true → 0 < r.txerrctr_len.toNat) ∧
    (r.rxerrctr = true → 0 < r.rxerrctr_len.toNat) := by
  constructor
  · intro he
    have hc := h.2 (requestForKind r .txErrors) (requestForKind_member r .txErrors)
    have hn := (hc he).2
    simp only [requestForKind] at hn
    omega
  · intro he
    have hc := h.2 (requestForKind r .rxErrors) (requestForKind_member r .rxErrors)
    have hn := (hc he).2
    simp only [requestForKind] at hn
    omega

/-- Stored ten_gbe graph: TX Goto tags are driven directly by public inports
(before their Converts); RX/status Goto tags by Gateway In outputs. -/
def GotoTag.signal : GotoTag → SignalKey
  | .gtxValid => .tx .valid | .gtxData => .tx .data | .gtxDestIp => .tx .destIp
  | .gtxDestPort => .tx .destPort | .gtxEof => .tx .eof
  | .gtxAfull => .rx .almostFull | .gtxOverflow => .rx .overflow
  | .grxAck => .tx .ack | .grxOverrunAck => .tx .overrunAck
  | .grxData => .rx .data | .grxValid => .rx .valid | .grxSrcIp => .rx .sourceIp
  | .grxSrcPort => .rx .sourcePort | .grxEof => .rx .eof
  | .grxBadframe => .rx .badFrame | .grxOverrun => .rx .overrun
  | .grxLedUp => .rx .ledUp | .grxLedRx => .rx .ledRx | .grxLedTx => .rx .ledTx

def gotoValue (tx : TxInput) (rx : RxInput) (g : GotoTag) : Int :=
  environment tx rx g.signal

def gotoBit (tx : TxInput) (rx : RxInput) (g : GotoTag) : Bool :=
  gotoValue tx rx g == 1

/-- Unsigned `w`-bit code of a resolved integer sample: the residue for
nonnegative samples and the two's-complement pattern for negative samples. -/
def fieldCode (w : Nat) : Int → Nat
  | .ofNat n => n % 2 ^ w
  | .negSucc n => 2 ^ w - 1 - n % 2 ^ w

theorem fieldCode_lt (w : Nat) (v : Int) : fieldCode w v < 2 ^ w := by
  have hp : 0 < 2 ^ w := Nat.two_pow_pos w
  cases v with
  | ofNat n => exact Nat.mod_lt n hp
  | negSucc n =>
    show 2 ^ w - 1 - n % 2 ^ w < 2 ^ w
    omega

theorem fieldCode_ofNat (w n : Nat) : fieldCode w (Int.ofNat n) = n % 2 ^ w := rfl

theorem fieldCode_negative_witness :
    fieldCode 64 (-1) = 2 ^ 64 - 1 ∧ fieldCode 32 (-1) = 2 ^ 32 - 1 := by decide

def snapshotBit (b : Bool) : Nat := if b then 1 else 0

/-- Drive of forwarded `bitfield_snapshot` inputs: ports 1..8 packed fields,
port 9 `we`, port 10 `trig`. -/
structure SnapshotDrive where
  data : List BitfieldSnapshot.Chunk
  writeEnable : Bool
  trigger : Bool

/-- Executable drive: each child port reads its From tag from the source graph;
the trigger is the `rxsnap_and`/`txsnap_and` Logical AND, with its unset vendor
latency as an explicit zero-filled delay parameter. -/
def runSnapshot (q : SnapshotRequest) (andLatency : Nat)
    (tx : Nat → TxInput) (rx : Nat → RxInput) (t : Nat) : SnapshotDrive :=
  ⟨q.fields.map (fun f => BitfieldSnapshot.chunk f.width
      (fieldCode f.width (gotoValue (tx t) (rx t) f.source))),
    gotoBit (tx t) (rx t) q.writeEnable,
    delayedBool andLatency
      (fun k => gotoBit (tx k) (rx k) q.triggerA && gotoBit (tx k) (rx k) q.triggerB) t⟩

def snapshotObservation (side : SnapshotSide) (s : SnapshotLength) (andLatency : Nat)
    (tx : Nat → TxInput) (rx : Nat → RxInput) (t : Nat) : Option SnapshotDrive :=
  (requestedSnapshot side s).map (fun q => runSnapshot q andLatency tx rx t)

/-- Independent RX snapshot specification in HDL gateway samples. -/
def rxSnapshotSpec (andLatency : Nat) (rx : Nat → RxInput) (t : Nat) : SnapshotDrive :=
  ⟨[BitfieldSnapshot.chunk 1 (snapshotBit (rx t).ledUp),
    BitfieldSnapshot.chunk 1 (snapshotBit (rx t).ledRx),
    BitfieldSnapshot.chunk 64 (rx t).data.toNat,
    BitfieldSnapshot.chunk 1 (snapshotBit (rx t).valid),
    BitfieldSnapshot.chunk 32 (rx t).sourceIp.toNat,
    BitfieldSnapshot.chunk 1 (snapshotBit (rx t).eof),
    BitfieldSnapshot.chunk 1 (snapshotBit (rx t).badFrame),
    BitfieldSnapshot.chunk 1 (snapshotBit (rx t).overrun)],
   (rx t).valid,
   if andLatency ≤ t then (rx (t - andLatency)).valid && (rx (t - andLatency)).eof
   else false⟩

/-- Independent TX snapshot specification. Data and destination IP are taken
from the public inports before their Converts, as their w-bit codes. -/
def txSnapshotSpec (andLatency : Nat) (tx : Nat → TxInput) (rx : Nat → RxInput)
    (t : Nat) : SnapshotDrive :=
  ⟨[BitfieldSnapshot.chunk 1 (snapshotBit (rx t).ledUp),
    BitfieldSnapshot.chunk 1 (snapshotBit (rx t).ledTx),
    BitfieldSnapshot.chunk 1 (snapshotBit (rx t).almostFull),
    BitfieldSnapshot.chunk 1 (snapshotBit (rx t).overflow),
    BitfieldSnapshot.chunk 1 (snapshotBit (tx t).valid),
    BitfieldSnapshot.chunk 1 (snapshotBit (tx t).eof),
    BitfieldSnapshot.chunk 64 (fieldCode 64 (tx t).data),
    BitfieldSnapshot.chunk 32 (fieldCode 32 (tx t).destIp)],
   (tx t).valid,
   if andLatency ≤ t then (tx (t - andLatency)).valid && (tx (t - andLatency)).eof
   else false⟩

def rxSnapshotContract (s : SnapshotLength) (andLatency : Nat)
    (rx : Nat → RxInput) (t : Nat) : Option SnapshotDrive :=
  if s = .off then none else some (rxSnapshotSpec andLatency rx t)

def txSnapshotContract (s : SnapshotLength) (andLatency : Nat)
    (tx : Nat → TxInput) (rx : Nat → RxInput) (t : Nat) : Option SnapshotDrive :=
  if s = .off then none else some (txSnapshotSpec andLatency tx rx t)

theorem snapshot_bool_chunk (b : Bool) :
    BitfieldSnapshot.chunk 1 (fieldCode 1 (boolInt b)) =
      BitfieldSnapshot.chunk 1 (snapshotBit b) := by
  cases b <;> rfl

theorem snapshot_bits_chunk {w : Nat} (x : BitVec w) :
    BitfieldSnapshot.chunk w (fieldCode w (Int.ofNat x.toNat)) =
      BitfieldSnapshot.chunk w x.toNat := by
  show BitfieldSnapshot.chunk w (x.toNat % 2 ^ w) = BitfieldSnapshot.chunk w x.toNat
  rw [Nat.mod_eq_of_lt x.isLt]

/-- Exact RX wiring and input drive for every enabled length and every history:
fields from `grx_led_up`, `grx_led_rx`, `grx_data`, `grx_valid`, `grx_src_ip`,
`grx_eof`, `grx_badframe`, `grx_overrun`; `we = grx_valid`;
`trig = grx_valid && grx_eof`. -/
theorem rx_snapshot_refinement (s : SnapshotLength) (andLatency : Nat)
    (tx : Nat → TxInput) (rx : Nat → RxInput) (t : Nat) :
    runSnapshot (rxSnapshotRequest s) andLatency tx rx t = rxSnapshotSpec andLatency rx t := by
  simp only [runSnapshot, rxSnapshotRequest, snapshotRequestFor, rxSnapshotFields,
    List.map_cons, List.map_nil, gotoBit, gotoValue, GotoTag.signal, environment, rxValue,
    snapshot_bool_chunk, snapshot_bits_chunk, bool_decode, delayedBool, rxSnapshotSpec]

/-- Exact TX wiring and input drive: fields from `grx_led_up`, `grx_led_tx`,
`gtx_afull`, `gtx_overflow`, `gtx_valid`, `gtx_eof`, `gtx_data`, `gtx_dest_ip`;
`we = gtx_valid`; `trig = gtx_valid && gtx_eof`. -/
theorem tx_snapshot_refinement (s : SnapshotLength) (andLatency : Nat)
    (tx : Nat → TxInput) (rx : Nat → RxInput) (t : Nat) :
    runSnapshot (txSnapshotRequest s) andLatency tx rx t =
      txSnapshotSpec andLatency tx rx t := by
  simp only [runSnapshot, txSnapshotRequest, snapshotRequestFor, txSnapshotFields,
    List.map_cons, List.map_nil, gotoBit, gotoValue, GotoTag.signal, environment, rxValue,
    txValue, snapshot_bool_chunk, bool_decode, delayedBool, txSnapshotSpec]

theorem rx_snapshot_contract (s : SnapshotLength) (andLatency : Nat)
    (tx : Nat → TxInput) (rx : Nat → RxInput) (t : Nat) :
    snapshotObservation .rx s andLatency tx rx t = rxSnapshotContract s andLatency rx t := by
  unfold snapshotObservation requestedSnapshot rxSnapshotContract
  by_cases h : s = .off
  · simp [h]
  · rw [if_neg h, if_neg h]
    exact congrArg some (rx_snapshot_refinement s andLatency tx rx t)

theorem tx_snapshot_contract (s : SnapshotLength) (andLatency : Nat)
    (tx : Nat → TxInput) (rx : Nat → RxInput) (t : Nat) :
    snapshotObservation .tx s andLatency tx rx t = txSnapshotContract s andLatency tx rx t := by
  unfold snapshotObservation requestedSnapshot txSnapshotContract
  by_cases h : s = .off
  · simp [h]
  · rw [if_neg h, if_neg h]
    exact congrArg some (tx_snapshot_refinement s andLatency tx rx t)

theorem snapshot_present_iff (side : SnapshotSide) (s : SnapshotLength) (andLatency : Nat)
    (tx : Nat → TxInput) (rx : Nat → RxInput) (t : Nat) :
    (snapshotObservation side s andLatency tx rx t).isSome = true ↔ s ≠ .off := by
  unfold snapshotObservation requestedSnapshot
  by_cases h : s = .off <;> simp [h]

def snapshotWord (d : SnapshotDrive) : Nat := BitfieldSnapshot.pack d.data

theorem snapshot_bool_val (b : Bool) :
    (BitfieldSnapshot.chunk 1 (snapshotBit b)).bits.val = snapshotBit b := by
  cases b <;> rfl

theorem snapshot_bits_val {w : Nat} (x : BitVec w) :
    (BitfieldSnapshot.chunk w x.toNat).bits.val = x.toNat :=
  Nat.mod_eq_of_lt x.isLt

theorem snapshot_code_val (w : Nat) (v : Int) :
    (BitfieldSnapshot.chunk w (fieldCode w v)).bits.val = fieldCode w v :=
  Nat.mod_eq_of_lt (fieldCode_lt w v)

/-- Exact MSB-first field layout of the RX child's 102-bit bus inside its
128-bit BRAM word, via the accepted `BitfieldSnapshot.extract_field`. -/
theorem rx_snapshot_layout (andLatency : Nat) (rx : Nat → RxInput) (t : Nat) :
    BitfieldSnapshot.totalWidth (rxSnapshotSpec andLatency rx t).data = 102 ∧
    snapshotWord (rxSnapshotSpec andLatency rx t) < 2 ^ 102 ∧
    snapshotWord (rxSnapshotSpec andLatency rx t) < 2 ^ 128 ∧
    (snapshotWord (rxSnapshotSpec andLatency rx t) / 2 ^ 101) % 2 ^ 1 = snapshotBit (rx t).ledUp ∧
    (snapshotWord (rxSnapshotSpec andLatency rx t) / 2 ^ 100) % 2 ^ 1 = snapshotBit (rx t).ledRx ∧
    (snapshotWord (rxSnapshotSpec andLatency rx t) / 2 ^ 36) % 2 ^ 64 = (rx t).data.toNat ∧
    (snapshotWord (rxSnapshotSpec andLatency rx t) / 2 ^ 35) % 2 ^ 1 = snapshotBit (rx t).valid ∧
    (snapshotWord (rxSnapshotSpec andLatency rx t) / 2 ^ 3) % 2 ^ 32 = (rx t).sourceIp.toNat ∧
    (snapshotWord (rxSnapshotSpec andLatency rx t) / 2 ^ 2) % 2 ^ 1 = snapshotBit (rx t).eof ∧
    (snapshotWord (rxSnapshotSpec andLatency rx t) / 2 ^ 1) % 2 ^ 1 = snapshotBit (rx t).badFrame ∧
    (snapshotWord (rxSnapshotSpec andLatency rx t) / 2 ^ 0) % 2 ^ 1 = snapshotBit (rx t).overrun := by
  refine ⟨rfl, BitfieldSnapshot.packing_width _,
    BitfieldSnapshot.packing_fits_width _ 128 (by show 102 ≤ 128; decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (BitfieldSnapshot.extract_field
      []
      [BitfieldSnapshot.chunk 1 (snapshotBit (rx t).ledRx),
       BitfieldSnapshot.chunk 64 (rx t).data.toNat,
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).valid),
       BitfieldSnapshot.chunk 32 (rx t).sourceIp.toNat,
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).eof),
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).badFrame),
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).overrun)]
      (BitfieldSnapshot.chunk 1 (snapshotBit (rx t).ledUp))).trans (snapshot_bool_val _)
  · exact (BitfieldSnapshot.extract_field
      [BitfieldSnapshot.chunk 1 (snapshotBit (rx t).ledUp)]
      [BitfieldSnapshot.chunk 64 (rx t).data.toNat,
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).valid),
       BitfieldSnapshot.chunk 32 (rx t).sourceIp.toNat,
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).eof),
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).badFrame),
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).overrun)]
      (BitfieldSnapshot.chunk 1 (snapshotBit (rx t).ledRx))).trans (snapshot_bool_val _)
  · exact (BitfieldSnapshot.extract_field
      [BitfieldSnapshot.chunk 1 (snapshotBit (rx t).ledUp),
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).ledRx)]
      [BitfieldSnapshot.chunk 1 (snapshotBit (rx t).valid),
       BitfieldSnapshot.chunk 32 (rx t).sourceIp.toNat,
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).eof),
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).badFrame),
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).overrun)]
      (BitfieldSnapshot.chunk 64 (rx t).data.toNat)).trans (snapshot_bits_val _)
  · exact (BitfieldSnapshot.extract_field
      [BitfieldSnapshot.chunk 1 (snapshotBit (rx t).ledUp),
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).ledRx),
       BitfieldSnapshot.chunk 64 (rx t).data.toNat]
      [BitfieldSnapshot.chunk 32 (rx t).sourceIp.toNat,
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).eof),
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).badFrame),
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).overrun)]
      (BitfieldSnapshot.chunk 1 (snapshotBit (rx t).valid))).trans (snapshot_bool_val _)
  · exact (BitfieldSnapshot.extract_field
      [BitfieldSnapshot.chunk 1 (snapshotBit (rx t).ledUp),
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).ledRx),
       BitfieldSnapshot.chunk 64 (rx t).data.toNat,
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).valid)]
      [BitfieldSnapshot.chunk 1 (snapshotBit (rx t).eof),
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).badFrame),
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).overrun)]
      (BitfieldSnapshot.chunk 32 (rx t).sourceIp.toNat)).trans (snapshot_bits_val _)
  · exact (BitfieldSnapshot.extract_field
      [BitfieldSnapshot.chunk 1 (snapshotBit (rx t).ledUp),
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).ledRx),
       BitfieldSnapshot.chunk 64 (rx t).data.toNat,
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).valid),
       BitfieldSnapshot.chunk 32 (rx t).sourceIp.toNat]
      [BitfieldSnapshot.chunk 1 (snapshotBit (rx t).badFrame),
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).overrun)]
      (BitfieldSnapshot.chunk 1 (snapshotBit (rx t).eof))).trans (snapshot_bool_val _)
  · exact (BitfieldSnapshot.extract_field
      [BitfieldSnapshot.chunk 1 (snapshotBit (rx t).ledUp),
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).ledRx),
       BitfieldSnapshot.chunk 64 (rx t).data.toNat,
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).valid),
       BitfieldSnapshot.chunk 32 (rx t).sourceIp.toNat,
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).eof)]
      [BitfieldSnapshot.chunk 1 (snapshotBit (rx t).overrun)]
      (BitfieldSnapshot.chunk 1 (snapshotBit (rx t).badFrame))).trans (snapshot_bool_val _)
  · exact (BitfieldSnapshot.extract_field
      [BitfieldSnapshot.chunk 1 (snapshotBit (rx t).ledUp),
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).ledRx),
       BitfieldSnapshot.chunk 64 (rx t).data.toNat,
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).valid),
       BitfieldSnapshot.chunk 32 (rx t).sourceIp.toNat,
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).eof),
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).badFrame)]
      []
      (BitfieldSnapshot.chunk 1 (snapshotBit (rx t).overrun))).trans (snapshot_bool_val _)

/-- Exact MSB-first field layout of the TX child's 102-bit bus inside its
128-bit BRAM word, via the accepted `BitfieldSnapshot.extract_field`. -/
theorem tx_snapshot_layout (andLatency : Nat) (tx : Nat → TxInput) (rx : Nat → RxInput) (t : Nat) :
    BitfieldSnapshot.totalWidth (txSnapshotSpec andLatency tx rx t).data = 102 ∧
    snapshotWord (txSnapshotSpec andLatency tx rx t) < 2 ^ 102 ∧
    snapshotWord (txSnapshotSpec andLatency tx rx t) < 2 ^ 128 ∧
    (snapshotWord (txSnapshotSpec andLatency tx rx t) / 2 ^ 101) % 2 ^ 1 = snapshotBit (rx t).ledUp ∧
    (snapshotWord (txSnapshotSpec andLatency tx rx t) / 2 ^ 100) % 2 ^ 1 = snapshotBit (rx t).ledTx ∧
    (snapshotWord (txSnapshotSpec andLatency tx rx t) / 2 ^ 99) % 2 ^ 1 = snapshotBit (rx t).almostFull ∧
    (snapshotWord (txSnapshotSpec andLatency tx rx t) / 2 ^ 98) % 2 ^ 1 = snapshotBit (rx t).overflow ∧
    (snapshotWord (txSnapshotSpec andLatency tx rx t) / 2 ^ 97) % 2 ^ 1 = snapshotBit (tx t).valid ∧
    (snapshotWord (txSnapshotSpec andLatency tx rx t) / 2 ^ 96) % 2 ^ 1 = snapshotBit (tx t).eof ∧
    (snapshotWord (txSnapshotSpec andLatency tx rx t) / 2 ^ 32) % 2 ^ 64 = fieldCode 64 (tx t).data ∧
    (snapshotWord (txSnapshotSpec andLatency tx rx t) / 2 ^ 0) % 2 ^ 32 = fieldCode 32 (tx t).destIp := by
  refine ⟨rfl, BitfieldSnapshot.packing_width _,
    BitfieldSnapshot.packing_fits_width _ 128 (by show 102 ≤ 128; decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (BitfieldSnapshot.extract_field
      []
      [BitfieldSnapshot.chunk 1 (snapshotBit (rx t).ledTx),
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).almostFull),
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).overflow),
       BitfieldSnapshot.chunk 1 (snapshotBit (tx t).valid),
       BitfieldSnapshot.chunk 1 (snapshotBit (tx t).eof),
       BitfieldSnapshot.chunk 64 (fieldCode 64 (tx t).data),
       BitfieldSnapshot.chunk 32 (fieldCode 32 (tx t).destIp)]
      (BitfieldSnapshot.chunk 1 (snapshotBit (rx t).ledUp))).trans (snapshot_bool_val _)
  · exact (BitfieldSnapshot.extract_field
      [BitfieldSnapshot.chunk 1 (snapshotBit (rx t).ledUp)]
      [BitfieldSnapshot.chunk 1 (snapshotBit (rx t).almostFull),
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).overflow),
       BitfieldSnapshot.chunk 1 (snapshotBit (tx t).valid),
       BitfieldSnapshot.chunk 1 (snapshotBit (tx t).eof),
       BitfieldSnapshot.chunk 64 (fieldCode 64 (tx t).data),
       BitfieldSnapshot.chunk 32 (fieldCode 32 (tx t).destIp)]
      (BitfieldSnapshot.chunk 1 (snapshotBit (rx t).ledTx))).trans (snapshot_bool_val _)
  · exact (BitfieldSnapshot.extract_field
      [BitfieldSnapshot.chunk 1 (snapshotBit (rx t).ledUp),
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).ledTx)]
      [BitfieldSnapshot.chunk 1 (snapshotBit (rx t).overflow),
       BitfieldSnapshot.chunk 1 (snapshotBit (tx t).valid),
       BitfieldSnapshot.chunk 1 (snapshotBit (tx t).eof),
       BitfieldSnapshot.chunk 64 (fieldCode 64 (tx t).data),
       BitfieldSnapshot.chunk 32 (fieldCode 32 (tx t).destIp)]
      (BitfieldSnapshot.chunk 1 (snapshotBit (rx t).almostFull))).trans (snapshot_bool_val _)
  · exact (BitfieldSnapshot.extract_field
      [BitfieldSnapshot.chunk 1 (snapshotBit (rx t).ledUp),
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).ledTx),
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).almostFull)]
      [BitfieldSnapshot.chunk 1 (snapshotBit (tx t).valid),
       BitfieldSnapshot.chunk 1 (snapshotBit (tx t).eof),
       BitfieldSnapshot.chunk 64 (fieldCode 64 (tx t).data),
       BitfieldSnapshot.chunk 32 (fieldCode 32 (tx t).destIp)]
      (BitfieldSnapshot.chunk 1 (snapshotBit (rx t).overflow))).trans (snapshot_bool_val _)
  · exact (BitfieldSnapshot.extract_field
      [BitfieldSnapshot.chunk 1 (snapshotBit (rx t).ledUp),
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).ledTx),
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).almostFull),
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).overflow)]
      [BitfieldSnapshot.chunk 1 (snapshotBit (tx t).eof),
       BitfieldSnapshot.chunk 64 (fieldCode 64 (tx t).data),
       BitfieldSnapshot.chunk 32 (fieldCode 32 (tx t).destIp)]
      (BitfieldSnapshot.chunk 1 (snapshotBit (tx t).valid))).trans (snapshot_bool_val _)
  · exact (BitfieldSnapshot.extract_field
      [BitfieldSnapshot.chunk 1 (snapshotBit (rx t).ledUp),
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).ledTx),
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).almostFull),
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).overflow),
       BitfieldSnapshot.chunk 1 (snapshotBit (tx t).valid)]
      [BitfieldSnapshot.chunk 64 (fieldCode 64 (tx t).data),
       BitfieldSnapshot.chunk 32 (fieldCode 32 (tx t).destIp)]
      (BitfieldSnapshot.chunk 1 (snapshotBit (tx t).eof))).trans (snapshot_bool_val _)
  · exact (BitfieldSnapshot.extract_field
      [BitfieldSnapshot.chunk 1 (snapshotBit (rx t).ledUp),
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).ledTx),
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).almostFull),
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).overflow),
       BitfieldSnapshot.chunk 1 (snapshotBit (tx t).valid),
       BitfieldSnapshot.chunk 1 (snapshotBit (tx t).eof)]
      [BitfieldSnapshot.chunk 32 (fieldCode 32 (tx t).destIp)]
      (BitfieldSnapshot.chunk 64 (fieldCode 64 (tx t).data))).trans (snapshot_code_val _ _)
  · exact (BitfieldSnapshot.extract_field
      [BitfieldSnapshot.chunk 1 (snapshotBit (rx t).ledUp),
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).ledTx),
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).almostFull),
       BitfieldSnapshot.chunk 1 (snapshotBit (rx t).overflow),
       BitfieldSnapshot.chunk 1 (snapshotBit (tx t).valid),
       BitfieldSnapshot.chunk 1 (snapshotBit (tx t).eof),
       BitfieldSnapshot.chunk 64 (fieldCode 64 (tx t).data)]
      []
      (BitfieldSnapshot.chunk 32 (fieldCode 32 (tx t).destIp))).trans (snapshot_code_val _ _)

theorem rx_snapshot_trigger_fires (andLatency : Nat) (rx : Nat → RxInput) (t : Nat)
    (hv : (rx t).valid = true) (he : (rx t).eof = true) :
    (rxSnapshotSpec andLatency rx (t + andLatency)).trigger = true := by
  have hl : andLatency ≤ t + andLatency := by omega
  have hs : t + andLatency - andLatency = t := by omega
  simp [rxSnapshotSpec, hl, hs, hv, he]

theorem rx_snapshot_trigger_suppressed (andLatency : Nat) (rx : Nat → RxInput) (t : Nat)
    (h : (rx t).valid = false ∨ (rx t).eof = false) :
    (rxSnapshotSpec andLatency rx (t + andLatency)).trigger = false := by
  have hl : andLatency ≤ t + andLatency := by omega
  have hs : t + andLatency - andLatency = t := by omega
  rcases h with h | h <;> simp [rxSnapshotSpec, hl, hs, h]

theorem tx_snapshot_trigger_fires (andLatency : Nat) (tx : Nat → TxInput)
    (rx : Nat → RxInput) (t : Nat)
    (hv : (tx t).valid = true) (he : (tx t).eof = true) :
    (txSnapshotSpec andLatency tx rx (t + andLatency)).trigger = true := by
  have hl : andLatency ≤ t + andLatency := by omega
  have hs : t + andLatency - andLatency = t := by omega
  simp [txSnapshotSpec, hl, hs, hv, he]

theorem tx_snapshot_trigger_suppressed (andLatency : Nat) (tx : Nat → TxInput)
    (rx : Nat → RxInput) (t : Nat)
    (h : (tx t).valid = false ∨ (tx t).eof = false) :
    (txSnapshotSpec andLatency tx rx (t + andLatency)).trigger = false := by
  have hl : andLatency ≤ t + andLatency := by omega
  have hs : t + andLatency - andLatency = t := by omega
  rcases h with h | h <;> simp [txSnapshotSpec, hl, hs, h]

theorem snapshot_trigger_startup (andLatency : Nat) (tx : Nat → TxInput)
    (rx : Nat → RxInput) (t : Nat) (h : t < andLatency) :
    (rxSnapshotSpec andLatency rx t).trigger = false ∧
    (txSnapshotSpec andLatency tx rx t).trigger = false := by
  have hn : ¬ andLatency ≤ t := by omega
  simp [rxSnapshotSpec, txSnapshotSpec, hn]

theorem snapshot_write_enable (andLatency : Nat) (tx : Nat → TxInput)
    (rx : Nat → RxInput) (t : Nat) :
    (rxSnapshotSpec andLatency rx t).writeEnable = (rx t).valid ∧
    (txSnapshotSpec andLatency tx rx t).writeEnable = (tx t).valid := ⟨rfl, rfl⟩

structure FamilyObservation where
  tx : TxPort → Int
  rx : RxPort → Int
  event : Option RxEvent
  debug : CounterKind → Option Nat
  rxSnapshot : Option SnapshotDrive
  txSnapshot : Option SnapshotDrive

def runFamily (r : RawConfig) (convertLatency andLatency : Nat)
    (tx : Nat → TxInput) (rx : Nat → RxInput) (reset : Nat → Bool) (t : Nat) :
    Except ConfigIssue FamilyObservation :=
  match resolveConfig r with
  | .error issue => .error issue
  | .ok resolved => .ok
    ⟨runTx (tx t) (rx t), runRx (tx t) (rx t), deliveredEvent tx rx t,
      fun k => debugValue (resolvedDebugConfig resolved convertLatency)
        (sourceDebugHistory tx rx reset) k t,
      snapshotObservation .rx resolved.rxsnaplen andLatency tx rx t,
      snapshotObservation .tx resolved.txsnaplen andLatency tx rx t⟩

/-- Independent public contract: direct port equations, source event identity,
retained-event cardinalities and both snapshot drives. It does not call any
executable run function. -/
def familySpecification (r : RawConfig) (convertLatency andLatency : Nat)
    (tx : Nat → TxInput) (rx : Nat → RxInput) (reset : Nat → Bool) (t : Nat) :
    FamilyObservation :=
  ⟨txSpecification (tx t), rxSpecification (rx t), rxEvent rx t,
    fun k => debugContract (resolvedDebugConfig r convertLatency)
      (sourceDebugHistory tx rx reset) k t,
    rxSnapshotContract r.rxsnaplen andLatency rx t,
    txSnapshotContract r.txsnaplen andLatency tx rx t⟩

/-- All supported configurations (including all 8x8 snapshot choices), all
histories and all clocks. The only configuration hypothesis is the independent
source-derived legality predicate. -/
theorem family_contract (r : RawConfig) (h : ResolvedDomain r)
    (convertLatency andLatency : Nat)
    (tx : Nat → TxInput) (rx : Nat → RxInput) (reset : Nat → Bool) (t : Nat) :
    runFamily r convertLatency andLatency tx rx reset t =
      .ok (familySpecification r convertLatency andLatency tx rx reset t) := by
  have hc := (configuration_partition r).mpr h
  have ht : runTx (tx t) (rx t) = txSpecification (tx t) :=
    funext (tx_refinement (tx t) (rx t))
  have hr : runRx (tx t) (rx t) = rxSpecification (rx t) :=
    funext (rx_refinement (tx t) (rx t))
  have hd : (fun k => debugValue (resolvedDebugConfig r convertLatency)
      (sourceDebugHistory tx rx reset) k t) =
      (fun k => debugContract (resolvedDebugConfig r convertLatency)
      (sourceDebugHistory tx rx reset) k t) :=
    funext (fun k => debug_contract _ _ k t)
  simp only [runFamily, hc, familySpecification, ht, hr, rx_event_refinement, hd,
    rx_snapshot_contract, tx_snapshot_contract]

theorem family_rejection (r : RawConfig) (issue : ConfigIssue)
    (h : resolveConfig r = .error issue) (convertLatency andLatency : Nat)
    (tx : Nat → TxInput) (rx : Nat → RxInput) (reset : Nat → Bool) (t : Nat) :
    runFamily r convertLatency andLatency tx rx reset t = .error issue := by
  simp [runFamily, h]

theorem full_family_nonvacuity (convertLatency andLatency : Nat) (tx : Nat → TxInput)
    (rx : Nat → RxInput) (reset : Nat → Bool) (t : Nat) :
    runFamily defaultConfig convertLatency andLatency tx rx reset t =
      .ok (familySpecification defaultConfig convertLatency andLatency tx rx reset t) :=
  family_contract defaultConfig
    ((configuration_partition defaultConfig).mp default_configuration_supported)
    convertLatency andLatency tx rx reset t

def snapshotConfig : RawConfig :=
  { defaultConfig with rxsnaplen := .depth1024, txsnaplen := .depth16384 }

/-- Non-vacuous snapshot-enabled family: both forwarded children are present in
the executable observation, and RX/TX triggers fire on a valid end-of-frame
sample and are suppressed on a valid non-terminal sample. -/
theorem snapshot_family_nonvacuity (convertLatency andLatency : Nat) (tx : Nat → TxInput)
    (rx : Nat → RxInput) (reset : Nat → Bool) (t : Nat) :
    runFamily snapshotConfig convertLatency andLatency tx rx reset t =
      .ok (familySpecification snapshotConfig convertLatency andLatency tx rx reset t) ∧
    (familySpecification snapshotConfig convertLatency andLatency tx rx reset t).rxSnapshot =
      some (rxSnapshotSpec andLatency rx t) ∧
    (familySpecification snapshotConfig convertLatency andLatency tx rx reset t).txSnapshot =
      some (txSnapshotSpec andLatency tx rx t) ∧
    (rxSnapshotSpec andLatency (fun _ => {zeroRx with valid := true, eof := true})
      (t + andLatency)).trigger = true ∧
    (rxSnapshotSpec andLatency (fun _ => {zeroRx with valid := true})
      (t + andLatency)).trigger = false ∧
    (txSnapshotSpec andLatency (fun _ => {zeroTx with valid := true, eof := true}) rx
      (t + andLatency)).trigger = true ∧
    (txSnapshotSpec andLatency (fun _ => {zeroTx with valid := true}) rx
      (t + andLatency)).trigger = false :=
  ⟨family_contract snapshotConfig ((configuration_partition snapshotConfig).mp rfl)
      convertLatency andLatency tx rx reset t, rfl, rfl,
    rx_snapshot_trigger_fires andLatency (fun _ => {zeroRx with valid := true, eof := true})
      t rfl rfl,
    rx_snapshot_trigger_suppressed andLatency (fun _ => {zeroRx with valid := true})
      t (Or.inr rfl),
    tx_snapshot_trigger_fires andLatency (fun _ => {zeroTx with valid := true, eof := true})
      rx t rfl rfl,
    tx_snapshot_trigger_suppressed andLatency (fun _ => {zeroTx with valid := true})
      rx t (Or.inr rfl)⟩

theorem source_debug_wiring (tx : TxInput) (rx : RxInput) (rst : Bool) :
    (sourceDebugInput tx rx rst).txValid = tx.valid ∧
    (sourceDebugInput tx rx rst).txEof = tx.eof ∧
    (sourceDebugInput tx rx rst).txOverflow = rx.overflow ∧
    (sourceDebugInput tx rx rst).txAlmostFull = rx.almostFull ∧
    (sourceDebugInput tx rx rst).rxValid = rx.valid ∧
    (sourceDebugInput tx rx rst).rxEof = rx.eof ∧
    (sourceDebugInput tx rx rst).rxOverflow = rx.overrun ∧
    (sourceDebugInput tx rx rst).rxBad = rx.badFrame ∧
    (sourceDebugInput tx rx rst).rxAck = tx.ack ∧
    (sourceDebugInput tx rx rst).debugReset = rst := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem configured_cpu_no_truncation (r : RawConfig) (h : ResolvedDomain r)
    (convertLatency : Nat) (input : Nat → DebugInput) (k : CounterKind)
    (he : selectedCounter r k = true) (n : Nat) :
    debugValue (resolvedDebugConfig r convertLatency) input k (n + (3 + convertLatency)) =
      some (counterRun r.debug_ctr_width.toNat (counterReset input k)
        (counterEnable (resolvedDebugConfig r convertLatency) input k) n) := by
  simp only [debugValue, resolvedDebugConfig, he, ite_true]
  exact processor_no_truncation _ _ _ _ _ (active_width_fits r h k he)

end Casper.Blocks.TenGbe

namespace Casper.Blocks.TenGbe
namespace Simulink
open Casper.Simulink

def pinType (w : Nat) : Casper.HW.Ty := if w = 1 then flagTy else unsignedTy w

/-- The additional public pin is the debug reset. Incoming MAC observations
are supplied independently of the transmit stream. -/
def inputs : Ports := ⟨Option TxPort, fun
    | some p => pinType (txBits p)
    | none => flagTy, true⟩

def outputs : Ports := ⟨RxPort, fun p => pinType (rxBits p), true⟩

def tx (x : PortFrame inputs) : TxInput :=
  ⟨(x.data (some .rst)).getLsbD 0, (x.data (some .data)).toNat,
    (x.data (some .valid)).getLsbD 0, (x.data (some .destIp)).toNat,
    (x.data (some .destPort)).toNat, (x.data (some .eof)).getLsbD 0,
    (x.data (some .ack)).getLsbD 0, (x.data (some .overrunAck)).getLsbD 0⟩

def reset (x : PortFrame inputs) : Bool := (x.data none).getLsbD 0

def frame (pulse : Bool) : Except ConfigIssue FamilyObservation → PortFrame outputs
  | .ok o => ⟨fun p => BitVec.ofInt _ (o.rx p), pulse⟩
  | .error _ => ⟨fun _ => 0, false⟩

def block (r : RawConfig) (castDelay andDelay : Nat) (rx : Nat → RxInput) :
    SimulinkBlock inputs outputs :=
  ⟨fun x t => frame (x t).sync (runFamily r castDelay andDelay (tx ∘ x) rx (reset ∘ x) t)⟩

theorem spec (r : RawConfig) (h : ResolvedDomain r) (castDelay andDelay : Nat)
    (rx : Nat → RxInput) :
    Spec (block r castDelay andDelay rx) (fun x t =>
      frame (x t).sync (.ok (familySpecification r castDelay andDelay (tx ∘ x) rx (reset ∘ x) t))) := by
  intro x
  funext t
  exact congrArg (frame (x t).sync) (family_contract r h castDelay andDelay (tx ∘ x) rx (reset ∘ x) t)

/-- Every accepted configuration observes its receive gateway on the current clock. -/
theorem sync (r : RawConfig) (h : ResolvedDomain r) (castDelay andDelay : Nat) (rx : Nat → RxInput) :
    SyncContract (block r castDelay andDelay rx) 0 := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  rw [spec r h castDelay andDelay rx x]
  rfl

end Simulink
end Casper.Blocks.TenGbe
