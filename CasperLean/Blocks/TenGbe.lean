import Init

/-! Source-shaped, zero-latency wrapper semantics for xps_library/IO/ten_gbe.
The scalar interpreter is local to this family; it is not Netlist.run.
Incoming HDL gateway values are environmental inputs, never a claimed UDP engine.
-/
namespace Casper.Blocks.TenGbe

inductive TxPort where
  | rst | data | valid | destIp | destPort | eof | ack | overrunAck
  deriving DecidableEq

inductive RxPort where
  | ledUp | ledRx | ledTx | almostFull | overflow | data | valid
  | sourceIp | sourcePort | eof | badFrame | overrun
  deriving DecidableEq

def txPorts : List TxPort :=
  [.rst, .data, .valid, .destIp, .destPort, .eof, .ack, .overrunAck]

def rxPorts : List RxPort :=
  [.ledUp, .ledRx, .ledTx, .almostFull, .overflow, .data, .valid,
   .sourceIp, .sourcePort, .eof, .badFrame, .overrun]

def txBits : TxPort → Nat
  | .data => 64 | .destIp => 32 | .destPort => 16 | _ => 1

def rxBits : RxPort → Nat
  | .data => 64 | .sourceIp => 32 | .sourcePort => 16 | _ => 1

def txName : TxPort → String
  | .rst => "rst" | .data => "tx_data" | .valid => "tx_valid"
  | .destIp => "tx_dest_ip" | .destPort => "tx_dest_port"
  | .eof => "tx_end_of_frame" | .ack => "rx_ack" | .overrunAck => "rx_overrun_ack"

def rxName : RxPort → String
  | .ledUp => "led_up" | .ledRx => "led_rx" | .ledTx => "led_tx"
  | .almostFull => "tx_afull" | .overflow => "tx_overflow" | .data => "rx_data"
  | .valid => "rx_valid" | .sourceIp => "rx_source_ip" | .sourcePort => "rx_source_port"
  | .eof => "rx_end_of_frame" | .badFrame => "rx_bad_frame" | .overrun => "rx_overrun"

def boolInt (b : Bool) : Int := if b then 1 else 0

/-- Resolved integer-valued numerical inputs; no negative input is discarded. -/
structure TxInput where
  rst : Bool
  data : Int
  valid : Bool
  destIp : Int
  destPort : Int
  eof : Bool
  ack : Bool
  overrunAck : Bool

/-- Digital values at the HDL receive/status gateway boundary. -/
structure RxInput where
  ledUp : Bool
  ledRx : Bool
  ledTx : Bool
  almostFull : Bool
  overflow : Bool
  data : BitVec 64
  valid : Bool
  sourceIp : BitVec 32
  sourcePort : BitVec 16
  eof : Bool
  badFrame : Bool
  overrun : Bool

def txValue (i : TxInput) : TxPort → Int
  | .rst => boolInt i.rst | .data => i.data | .valid => boolInt i.valid
  | .destIp => i.destIp | .destPort => i.destPort | .eof => boolInt i.eof
  | .ack => boolInt i.ack | .overrunAck => boolInt i.overrunAck

def rxValue (i : RxInput) : RxPort → Int
  | .ledUp => boolInt i.ledUp | .ledRx => boolInt i.ledRx | .ledTx => boolInt i.ledTx
  | .almostFull => boolInt i.almostFull | .overflow => boolInt i.overflow
  | .data => Int.ofNat i.data.toNat | .valid => boolInt i.valid
  | .sourceIp => Int.ofNat i.sourceIp.toNat | .sourcePort => Int.ofNat i.sourcePort.toNat
  | .eof => boolInt i.eof | .badFrame => boolInt i.badFrame | .overrun => boolInt i.overrun

inductive SignalKey where
  | tx (port : TxPort) | rx (port : RxPort)

inductive CircuitExpr where
  | input (key : SignalKey)
  | constant (value : Int)
  | convert (bits : Nat) (input : CircuitExpr)
  | gatewayOut (input : CircuitExpr)
  | gatewayIn (input : CircuitExpr)

def CircuitExpr.eval (env : SignalKey → Int) : CircuitExpr → Int
  | .input k => env k
  | .constant v => v
  | .convert w x => (x.eval env) % (2 ^ w : Int)
  | .gatewayOut x => x.eval env
  | .gatewayIn x => x.eval env

def CircuitExpr.nodes : CircuitExpr → Nat
  | .input _ => 1 | .constant _ => 1
  | .convert _ x => x.nodes + 1
  | .gatewayOut x => x.nodes + 1
  | .gatewayIn x => x.nodes + 1

def txCircuit (p : TxPort) : CircuitExpr :=
  .gatewayOut (.convert (txBits p) (.input (.tx p)))

def rxCircuit (p : RxPort) : CircuitExpr := .gatewayIn (.input (.rx p))

def simulationRxCircuit (_p : RxPort) : CircuitExpr := .gatewayIn (.constant 0)

def environment (tx : TxInput) (rx : RxInput) : SignalKey → Int
  | .tx p => txValue tx p | .rx p => rxValue rx p

def runTx (tx : TxInput) (rx : RxInput) (p : TxPort) : Int :=
  (txCircuit p).eval (environment tx rx)

def runRx (tx : TxInput) (rx : RxInput) (p : RxPort) : Int :=
  (rxCircuit p).eval (environment tx rx)

/-- Independent pointwise public contract, expressed directly in user inputs. -/
def txSpecification (i : TxInput) : TxPort → Int
  | .rst => boolInt i.rst | .data => i.data % (2 ^ 64 : Int)
  | .valid => boolInt i.valid | .destIp => i.destIp % (2 ^ 32 : Int)
  | .destPort => i.destPort % (2 ^ 16 : Int) | .eof => boolInt i.eof
  | .ack => boolInt i.ack | .overrunAck => boolInt i.overrunAck

def rxSpecification (i : RxInput) : RxPort → Int
  | .ledUp => if i.ledUp then 1 else 0
  | .ledRx => if i.ledRx then 1 else 0
  | .ledTx => if i.ledTx then 1 else 0
  | .almostFull => if i.almostFull then 1 else 0
  | .overflow => if i.overflow then 1 else 0
  | .data => i.data.toNat
  | .valid => if i.valid then 1 else 0
  | .sourceIp => i.sourceIp.toNat
  | .sourcePort => i.sourcePort.toNat
  | .eof => if i.eof then 1 else 0
  | .badFrame => if i.badFrame then 1 else 0
  | .overrun => if i.overrun then 1 else 0

theorem bool_conversion (b : Bool) : boolInt b % (2 : Int) = boolInt b := by
  cases b <;> decide

theorem tx_refinement (tx : TxInput) (rx : RxInput) (p : TxPort) :
    runTx tx rx p = txSpecification tx p := by
  cases p <;> simp [runTx, txCircuit, CircuitExpr.eval, environment, txValue,
    txBits, txSpecification, bool_conversion]

theorem rx_refinement (tx : TxInput) (rx : RxInput) (p : RxPort) :
    runRx tx rx p = rxSpecification rx p := by
  cases p <;> rfl

theorem port_inventory : txPorts.length = 8 ∧ rxPorts.length = 12 := by decide

theorem circuit_shape (p : TxPort) (q : RxPort) :
    (txCircuit p).nodes = 3 ∧ (rxCircuit q).nodes = 2 ∧
    (simulationRxCircuit q).nodes = 2 := by exact ⟨rfl, rfl, rfl⟩

theorem simulation_zero (env : SignalKey → Int) (p : RxPort) :
    (simulationRxCircuit p).eval env = 0 := rfl

theorem all_history_datapath (tx : Nat → TxInput) (rx : Nat → RxInput) (t : Nat) :
    (∀ p, runTx (tx t) (rx t) p = txSpecification (tx t) p) ∧
    (∀ p, runRx (tx t) (rx t) p = rxSpecification (rx t) p) :=
  ⟨tx_refinement (tx t) (rx t), rx_refinement (tx t) (rx t)⟩

theorem reset_does_not_gate_rx (tx : TxInput) (rx : RxInput) (p : RxPort) (r : Bool) :
    runRx {tx with rst := r} rx p = runRx tx rx p := rfl

theorem ack_does_not_gate_rx (tx : TxInput) (rx : RxInput) (p : RxPort) (a o : Bool) :
    runRx {tx with ack := a, overrunAck := o} rx p = runRx tx rx p := rfl

theorem rx_status_does_not_gate_tx (tx : TxInput) (a b : RxInput) (p : TxPort) :
    runTx tx a p = runTx tx b p := rfl

structure RxEvent where
  origin : Nat
  payload : Int
  ip : Int
  port : Int
  eof : Bool
  badFrame : Bool
  overrun : Bool

def rxEvent (rx : Nat → RxInput) (t : Nat) : Option RxEvent :=
  if (rx t).valid then
    some ⟨t, Int.ofNat (rx t).data.toNat, Int.ofNat (rx t).sourceIp.toNat, Int.ofNat (rx t).sourcePort.toNat,
      (rx t).eof, (rx t).badFrame, (rx t).overrun⟩
  else none

def deliveredEvent (tx : Nat → TxInput) (rx : Nat → RxInput) (t : Nat) : Option RxEvent :=
  if runRx (tx t) (rx t) .valid == 1 then
    some ⟨t, runRx (tx t) (rx t) .data,
      runRx (tx t) (rx t) .sourceIp, runRx (tx t) (rx t) .sourcePort,
      runRx (tx t) (rx t) .eof == 1, runRx (tx t) (rx t) .badFrame == 1,
      runRx (tx t) (rx t) .overrun == 1⟩
  else none

theorem bool_decode (b : Bool) : (boolInt b == (1 : Int)) = b := by
  cases b <;> decide

theorem rx_event_refinement (tx : Nat → TxInput) (rx : Nat → RxInput) (t : Nat) :
    deliveredEvent tx rx t = rxEvent rx t := by
  simp [deliveredEvent, rxEvent, runRx, rxCircuit, CircuitExpr.eval,
    environment, rxValue, bool_decode]

theorem rx_event_identity (rx : Nat → RxInput) (t : Nat) (e : RxEvent)
    (h : rxEvent rx t = some e) : e.origin = t := by
  unfold rxEvent at h
  split at h
  · cases h; rfl
  · cases h

theorem rx_no_duplication (rx : Nat → RxInput) (t u : Nat) (e : RxEvent)
    (ht : rxEvent rx t = some e) (hu : rxEvent rx u = some e) : t = u :=
  (rx_event_identity rx t e ht).symm.trans (rx_event_identity rx u e hu)

theorem rx_preserves_order (rx : Nat → RxInput) (t u : Nat) (a b : RxEvent)
    (ha : rxEvent rx t = some a) (hb : rxEvent rx u = some b) (htu : t < u) :
    a.origin < b.origin := by
  rw [rx_event_identity rx t a ha, rx_event_identity rx u b hb]
  exact htu

theorem rx_progress (rx : Nat → RxInput) (t : Nat) (hv : (rx t).valid = true) :
    ∃ e, rxEvent rx t = some e ∧ e.origin = t := by
  simp [rxEvent, hv]

def zeroRx : RxInput := ⟨false, false, false, false, false, 0, false, 0, 0,
  false, false, false⟩

def zeroTx : TxInput := ⟨false, 0, false, 0, 0, false, false, false⟩

theorem simulation_has_no_rx_event (t : Nat) : rxEvent (fun _ => zeroRx) t = none := rfl

theorem productive_rx_witness (t : Nat) :
    ∃ e, rxEvent (fun _ => {zeroRx with valid := true, data := 7}) t = some e ∧
      e.origin = t ∧ e.payload = 7 := by
  simp [rxEvent]

theorem negative_integer_wrap :
    runTx {zeroTx with data := -1, destIp := -1, destPort := -1} zeroRx .data =
      (2 ^ 64 : Int) - 1 ∧
    runTx {zeroTx with data := -1, destIp := -1, destPort := -1} zeroRx .destIp =
      (2 ^ 32 : Int) - 1 ∧
    runTx {zeroTx with data := -1, destIp := -1, destPort := -1} zeroRx .destPort =
      (2 ^ 16 : Int) - 1 := by decide

theorem no_hidden_pipeline (tx tx' : Nat → TxInput) (rx rx' : Nat → RxInput)
    (t : Nat) (ht : tx t = tx' t) (hr : rx t = rx' t) :
    (∀ p, runTx (tx t) (rx t) p = runTx (tx' t) (rx' t) p) ∧
    (∀ p, runRx (tx t) (rx t) p = runRx (tx' t) (rx' t) p) := by
  rw [ht, hr]; exact ⟨fun _ => rfl, fun _ => rfl⟩

def gatewayNameStep (state : List Char × Bool) (c : Char) : List Char × Bool :=
  if c.isAlphanum then
    (state.1 ++ (if state.2 then ['_', c] else [c]), false)
  else (state.1, !state.1.isEmpty)

/-- Collapse each maximal non-alphanumeric run, suppressing leading/trailing runs. -/
def clearGatewayName (name : String) : String :=
  String.ofList ((name.toList.foldl gatewayNameStep ([], false)).1)

def matlabGatewayName (path suffix : String) : String :=
  clearGatewayName (path ++ "_" ++ suffix)

def jasperGatewayName (path suffix : String) : String :=
  clearGatewayName (path ++ "_" ++ suffix)

/-- CASPER-176: both frontends normalize the complete path/suffix concatenation. -/
theorem gateway_names_agree (path suffix : String) :
    jasperGatewayName path suffix = matlabGatewayName path suffix := rfl

theorem repeated_underscore_gateway_name :
    jasperGatewayName "///board___gbe__" "tx__valid" = "board_gbe_tx_valid" ∧
    matlabGatewayName "///board___gbe__" "tx__valid" = "board_gbe_tx_valid" := by
  decide

end Casper.Blocks.TenGbe
