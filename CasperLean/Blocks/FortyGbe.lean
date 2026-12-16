import CasperLean.Blocks.SoftwareRegisterRuntime

/-!
The resolved clocked datapath of `xps_library/IO/forty_gbe` at m2025a
`399af2dbf3766648359443b6389f79f72bb1368b`.

`xps_library.slx`, `simulink/systems/system_260_261.xml`, has eight asserted
fabric inputs, a separate debug reset, eight Gateway Out blocks, and fourteen
Gateway In / pipeline / public-output paths. The four-bit incoming valid bus is
expanded into four Boolean bits and OR-reduced. Outgoing Boolean valid is
replicated four times without registers. The pipeline cells have no enable or
reset connection. This interpreter uses the accepted clock-register primitive
from SoftwareRegisterRuntime; it is not Netlist.run.

The Gateway In values are explicit environment inputs. The source's Simulink
testbench supplies zero to each of them. The Ethernet MAC/UDP/PHY connected by
the Python toolflow is a separate implementation boundary. In particular, the
wrapper cannot promise that a transmitted Ethernet packet is received.
-/
namespace Casper.Blocks.FortyGbe

structure PublicInput where
  rst : Bool := false
  txData : BitVec 256 := 0
  txValid : Bool := false
  txDestIp : BitVec 32 := 0
  txDestPort : BitVec 16 := 0
  txEof : Bool := false
  rxAck : Bool := false
  rxOverrunAck : Bool := false
  debugRst : Bool := false
  deriving DecidableEq

structure GatewayInput where
  ledUp : Bool := false
  ledRx : Bool := false
  ledTx : Bool := false
  txAfull : Bool := false
  txOverflow : Bool := false
  rxData : BitVec 256 := 0
  rxValid : BitVec 4 := 0
  rxSourceIp : BitVec 32 := 0
  rxSourcePort : BitVec 16 := 0
  rxEof : Bool := false
  rxBadFrame : Bool := false
  rxOverrun : Bool := false
  rxDestIp : BitVec 32 := 0
  rxDestPort : BitVec 16 := 0
  deriving DecidableEq

structure PublicOutput where
  ledUp : Bool := false
  ledRx : Bool := false
  ledTx : Bool := false
  txAfull : Bool := false
  txOverflow : Bool := false
  rxData : BitVec 256 := 0
  rxValid : Bool := false
  rxSourceIp : BitVec 32 := 0
  rxSourcePort : BitVec 16 := 0
  rxEof : Bool := false
  rxBadFrame : Bool := false
  rxOverrun : Bool := false
  rxDestIp : BitVec 32 := 0
  rxDestPort : BitVec 16 := 0
  deriving DecidableEq

structure TxGatewayOutput where
  rst : Bool := false
  txData : BitVec 256 := 0
  txValid : BitVec 4 := 0
  txDestIp : BitVec 32 := 0
  txDestPort : BitVec 16 := 0
  txEof : Bool := false
  rxAck : Bool := false
  rxOverrunAck : Bool := false
  deriving DecidableEq

def inputZero : PublicInput := {}
def gatewayZero : GatewayInput := {}
def outputZero : PublicOutput := {}
def txGatewayZero : TxGatewayOutput := {}

/-- Four copies of the asserted Boolean bit, in the source's zero-latency bus
replicator. Integer weights make the four physical lane bits explicit. -/
def replicateValid (b : Bool) : BitVec 4 :=
  let bit : Nat := if b then 1 else 0
  BitVec.ofNat 4 (bit * 8 + bit * 4 + bit * 2 + bit)

/-- The source's four one-bit bus slices feeding its zero-latency OR gate. -/
def reduceValid (v : BitVec 4) : Bool :=
  v.getLsbD 3 || v.getLsbD 2 || v.getLsbD 1 || v.getLsbD 0

/-- Eight independent outgoing wires. `debugRst` only feeds debug logic and
does not connect to a fabric Gateway Out. There is no local TX backpressure. -/
def runTx (i : PublicInput) : TxGatewayOutput where
  rst := i.rst
  txData := i.txData
  txValid := replicateValid i.txValid
  txDestIp := i.txDestIp
  txDestPort := i.txDestPort
  txEof := i.txEof
  rxAck := i.rxAck
  rxOverrunAck := i.rxOverrunAck

/-- The fourteen parallel pipeline registers are grouped into one product
state; `pipeline_projection` proves the independent per-wire interpretation. -/
def pipelineValue (d : Nat) (u : Nat → GatewayInput) (t : Nat) : GatewayInput :=
  Casper.SoftwareRegister.delay d gatewayZero u t

def pipelineCell (u : Nat → GatewayInput) (t j : Nat) : GatewayInput :=
  Casper.SoftwareRegister.registerState gatewayZero u t j

def pipelineState (d : Nat) (u : Nat → GatewayInput) (t : Nat) : List GatewayInput :=
  Casper.SoftwareRegister.stageVector d gatewayZero u t

def decodeRx (g : GatewayInput) : PublicOutput where
  ledUp := g.ledUp
  ledRx := g.ledRx
  ledTx := g.ledTx
  txAfull := g.txAfull
  txOverflow := g.txOverflow
  rxData := g.rxData
  rxValid := reduceValid g.rxValid
  rxSourceIp := g.rxSourceIp
  rxSourcePort := g.rxSourcePort
  rxEof := g.rxEof
  rxBadFrame := g.rxBadFrame
  rxOverrun := g.rxOverrun
  rxDestIp := g.rxDestIp
  rxDestPort := g.rxDestPort

def runRx (d : Nat) (u : Nat → GatewayInput) (t : Nat) : PublicOutput :=
  decodeRx (pipelineValue d u t)

def runAt (d : Nat) (input : Nat → PublicInput) (gateway : Nat → GatewayInput)
    (t : Nat) : TxGatewayOutput × PublicOutput :=
  (runTx (input t), runRx d gateway t)

def runTrace (d : Nat) (input : Nat → PublicInput) (gateway : Nat → GatewayInput)
    (n : Nat) : List (TxGatewayOutput × PublicOutput) :=
  (List.range n).map (runAt d input gateway)

/-- The annotation carries a source-clock identity through the same registers.
`none` means an initialized register, not an absent physical signal or HDL X. -/
def rxOrigin (d t : Nat) : Option Nat :=
  Casper.SoftwareRegister.delay d none (fun k => some k) t

structure RxEvent where
  origin : Nat
  output : PublicOutput
  deriving DecidableEq

def rxEvent (d : Nat) (u : Nat → GatewayInput) (t : Nat) : Option RxEvent :=
  (rxOrigin d t).bind fun k =>
    if (runRx d u t).rxValid then some ⟨k, runRx d u t⟩ else none

def txEvent (input : Nat → PublicInput) (t : Nat) : Option (Nat × TxGatewayOutput) :=
  if (input t).txValid then some (t, runTx (input t)) else none

inductive WireType where
  | boolean
  | unsigned (bits : Nat)
  deriving DecidableEq

structure Port where
  number : Nat
  name : String
  wireType : WireType
  deriving DecidableEq

/-- The exact ordered public input list in source SID 260:261. The debug reset
has no Assert block; its resolved counter/reset domain is Boolean here. -/
def inputPorts : List Port :=
  [⟨1,"rst",.boolean⟩, ⟨2,"tx_data",.unsigned 256⟩,
   ⟨3,"tx_valid",.boolean⟩, ⟨4,"tx_dest_ip",.unsigned 32⟩,
   ⟨5,"tx_dest_port",.unsigned 16⟩, ⟨6,"tx_end_of_frame",.boolean⟩,
   ⟨7,"rx_ack",.boolean⟩, ⟨8,"rx_overrun_ack",.boolean⟩,
   ⟨9,"debug_rst",.boolean⟩]

def outputPorts : List Port :=
  [⟨1,"led_up",.boolean⟩, ⟨2,"led_rx",.boolean⟩,
   ⟨3,"led_tx",.boolean⟩, ⟨4,"tx_afull",.boolean⟩,
   ⟨5,"tx_overflow",.boolean⟩, ⟨6,"rx_data",.unsigned 256⟩,
   ⟨7,"rx_valid",.boolean⟩, ⟨8,"rx_source_ip",.unsigned 32⟩,
   ⟨9,"rx_source_port",.unsigned 16⟩, ⟨10,"rx_end_of_frame",.boolean⟩,
   ⟨11,"rx_bad_frame",.boolean⟩, ⟨12,"rx_overrun",.boolean⟩,
   ⟨13,"rx_dest_ip",.unsigned 32⟩, ⟨14,"rx_dest_port",.unsigned 16⟩]

def gatewayInputPorts : List Port :=
  outputPorts.map fun p =>
    if p.number = 7 then {p with wireType := .unsigned 4} else p

def gatewayOutputPorts : List Port :=
  (inputPorts.take 8).map fun p =>
    if p.number = 3 then {p with wireType := .unsigned 4} else p

theorem source_interface :
    inputPorts.length = 9 ∧ outputPorts.length = 14 ∧
    gatewayInputPorts.length = 14 ∧ gatewayOutputPorts.length = 8 ∧
    inputPorts.map Port.number = [1,2,3,4,5,6,7,8,9] ∧
    outputPorts.map Port.number = [1,2,3,4,5,6,7,8,9,10,11,12,13,14] := by
  decide

/-- Product-state packing does not couple or reorder the pipeline wires. This
lemma applies to every projection of GatewayInput, including the four-bit valid
word before OR reduction. -/
theorem pipeline_projection {α : Type} (f : GatewayInput → α)
    (d : Nat) (u : Nat → GatewayInput) (t : Nat) :
    f (pipelineValue d u t) =
      Casper.SoftwareRegister.delay d (f gatewayZero) (fun k => f (u k)) t := by
  exact (Casper.SoftwareRegister.delay_map f d gatewayZero u t).symm

theorem pipeline_state_shape (d : Nat) (u : Nat → GatewayInput) (t : Nat) :
    (pipelineState d u t).length = d :=
  Casper.SoftwareRegister.stageVector_shape d gatewayZero u t

end Casper.Blocks.FortyGbe
