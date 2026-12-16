import Std

/-!
Executable model of the pinned `xps_library/IO/vla_dts` simulation subsystem.
This is the 22-node SLX circuit, not the synthesis replacement receiver.
The latter has a separately modeled Jasper planning interface and an explicit
HDL/vendor correspondence boundary. The repaired lock/slide/FIFO processes
also have explicit source projections below; their outputs are not the shell.
-/
namespace Casper.Blocks.VlaDts

inductive Connector where
  | qsfp | firefly0 | firefly1
  deriving DecidableEq

structure Parameters where
  connector : Connector
  isMaster : Bool
  muxBits : Int
  deriving DecidableEq

def libraryDefaults : Parameters := ⟨.qsfp, true, 2⟩

/-- Width has already been resolved by the frontend. Zero is a total-model
extension, not a claim that a zero-width System Generator gateway is legal. -/
structure Config where
  parameters : Parameters
  frameWidth : Nat
  deriving DecidableEq

def defaultConfig : Config := ⟨libraryDefaults, 384⟩

/-- Exact numerator and denominator of 1536 / 2^m for integer m. This retains
negative exponents without modeling MATLAB floating-point evaluation. -/
def widthNumerator : Int → Nat
  | .ofNat _ => 1536
  | .negSucc n => 1536 * 2 ^ (n + 1)

def widthDenominator : Int → Nat
  | .ofNat n => 2 ^ n
  | .negSucc _ => 1

/-- A positive integral solution of the exact source width expression. -/
def IntegralWidth (m : Int) (w : Nat) : Prop :=
  0 < w ∧ widthNumerator m = w * widthDenominator m

/-- `none` means the exact width is nonintegral; it does not invent a MATLAB
exception or say at what stage vendor compilation rejects a width. -/
def resolveIntegerWidth : Int → Option Nat
  | .ofNat n => if n ≤ 9 then some (1536 / 2 ^ n) else none
  | .negSucc n => some (1536 * 2 ^ (n + 1))

def resolveInteger (p : Parameters) : Option Config :=
  (resolveIntegerWidth p.muxBits).map (fun w => ⟨p, w⟩)

inductive OutputPort where
  | frame | index | oneSec | tenSec | locked | sync
  deriving DecidableEq

def outputPorts : List OutputPort :=
  [.frame, .index, .oneSec, .tenSec, .locked, .sync]

def outputName : OutputPort → String
  | .frame => "frame_out" | .index => "index" | .oneSec => "one_sec"
  | .tenSec => "ten_sec" | .locked => "locked" | .sync => "sync"

def outputWidth (c : Config) : OutputPort → Nat
  | .frame => c.frameWidth
  | _ => 12

structure Format where
  width : Nat
  signed : Bool
  binaryPoint : Int
  samplePeriod : Nat
  deriving DecidableEq

structure Word where
  format : Format
  bits : Nat
  deriving DecidableEq

def gatewayFormat (w : Nat) : Format := ⟨w, false, 0, 1⟩

/-- On the only numeric values produced by the drawing (integer zero),
Truncate/Wrap is exactly the integer remainder with binary point zero. -/
def gatewayConvert (w value : Nat) : Word :=
  ⟨gatewayFormat w, value % 2 ^ w⟩

inductive Value where
  | boolean (value : Bool)
  | integer (value : Nat)
  | word (value : Word)
  deriving DecidableEq

/-- Parameterized node constructors avoid a large flat source-node enum. -/
inductive NodeId where
  | rst | assertRst | gatewayRst | terminator
  | constant (port : OutputPort)
  | gateway (port : OutputPort)
  | output (port : OutputPort)
  deriving DecidableEq

inductive Primitive where
  | input | assertBoolean | gatewayOut | terminate | constantZero
  | gatewayIn (port : OutputPort)
  | output
  deriving DecidableEq

structure Node where
  id : NodeId
  primitive : Primitive
  inputs : List NodeId
  deriving DecidableEq

def resetNodes : List Node :=
  [⟨.rst, .input, []⟩,
   ⟨.assertRst, .assertBoolean, [.rst]⟩,
   ⟨.gatewayRst, .gatewayOut, [.assertRst]⟩,
   ⟨.terminator, .terminate, [.gatewayRst]⟩]

def outputBranch (p : OutputPort) : List Node :=
  [⟨.constant p, .constantZero, []⟩,
   ⟨.gateway p, .gatewayIn p, [.constant p]⟩,
   ⟨.output p, .output, [.gateway p]⟩]

/-- All source nodes, in topological evaluation order. -/
def circuit : List Node := resetNodes ++ outputPorts.flatMap outputBranch

abbrev Environment := NodeId → Option Value

def emptyEnvironment : Environment := fun _ => none

def writeValue (e : Environment) (id : NodeId) (v : Option Value) : Environment :=
  fun queried => if queried = id then v else e queried

/-- Legal reset samples are Boolean at period one, as explicitly asserted by
the source. Malformed arity/sort returns none, an interpreter diagnostic rather
than an HDL voltage, X, or public valid bit. Termination also has no value. -/
def evalPrimitive (c : Config) (rst : Bool) : Primitive → List (Option Value) → Option Value
  | .input, [] => some (.boolean rst)
  | .assertBoolean, [some (.boolean b)] => some (.boolean b)
  | .gatewayOut, [some (.boolean b)] => some (.boolean b)
  | .constantZero, [] => some (.integer 0)
  | .gatewayIn p, [some (.integer n)] =>
      some (.word (gatewayConvert (outputWidth c p) n))
  | .output, [some (.word w)] => some (.word w)
  | _, _ => none

def evalNode (c : Config) (rst : Bool) (e : Environment) (node : Node) : Environment :=
  writeValue e node.id (evalPrimitive c rst node.primitive (node.inputs.map e))

def runGraph (c : Config) (rst : Bool) : Environment :=
  circuit.foldl (evalNode c rst) emptyEnvironment

def runOutput (c : Config) (rst : Bool) (p : OutputPort) : Option Word :=
  match runGraph c rst (.output p) with
  | some (.word w) => some w
  | _ => none

structure Observation where
  event : Nat
  port : OutputPort
  value : Word
  deriving DecidableEq

def runStream (config : Nat → Config) (reset : Nat → Bool)
    (event : Nat) (port : OutputPort) : Option Observation :=
  (runOutput (config event) (reset event) port).map (fun w => ⟨event, port, w⟩)

def runPrefix (config : Nat → Config) (reset : Nat → Bool)
    (count : Nat) (port : OutputPort) : List (Option Observation) :=
  (List.range count).map (fun t => runStream config reset t port)

abbrev State := Unit
def initialState : State := ()
def step (state : State) (c : Config) (rst : Bool) : State × (OutputPort → Option Word) :=
  (state, runOutput c rst)

/-- The graph has no omitted output branch and no source storage primitive. -/
theorem circuit_size : circuit.length = 22 ∧ outputPorts.length = 6 := by decide

/-! ## Source projections of the repaired receiver control and FIFO packing

The public SLX circuit above remains a constant-source simulation shell. These
separate executable projections follow the changed HDL processes, with binary
signals, valid lane selectors, and an explicit sequence of receive/user clock
edges. They do not identify the shell with physical acquisition or vendor IP.
-/
namespace Hardware

abbrev Lane := Fin 12
abbrev Lanes := Lane → Bool
abbrev Bits (n : Nat) := Fin n → Bool

def lowLanes : Lanes := fun _ => false

/-- Bit zero is near, bit one is far in `{old[0], 1'b0}`. -/
structure ResetPipe where
  near : Bool
  far : Bool
  deriving DecidableEq

def assertedPipe : ResetPipe := ⟨true, true⟩
def releasedPipe : ResetPipe := ⟨false, false⟩
def resetPipeStep (s : ResetPipe) (rst : Bool) : ResetPipe :=
  if rst then assertedPipe else ⟨false, s.near⟩

structure SlipState where
  reset : ResetPipe
  previous : Lanes
  delayed : Lanes

def slipAssertReset (s : SlipState) : SlipState := { s with reset := assertedPipe }

def slipStrobe (s : SlipState) (request : Lanes) : Lanes := fun l =>
  if s.reset.far then false else request l && !(s.previous l)

def bitslipSignal (s : SlipState) (request : Lanes) : Lanes := fun l =>
  if s.reset.far then false else s.delayed l || slipStrobe s request l

/-- Both registers sample old values; previous requests continue tracking
through reset. The reset input first asserts the asynchronous mask. -/
def slipStep (s : SlipState) (rst : Bool) (request : Lanes) : SlipState :=
  { reset := resetPipeStep s.reset rst
    previous := request
    delayed := if rst then lowLanes else slipStrobe s request }

structure ReceiveState where
  reset : ResetPipe
  history : Lane → Bits 128
  reordered : Lanes

def receiveAssertReset (s : ReceiveState) : ReceiveState :=
  { s with reset := assertedPipe, reordered := lowLanes }

def shiftHistory (old : Bits 128) (input : Bool) : Bits 128 := fun b =>
  if h : b.val = 0 then input else old ⟨b.val - 1, by have := b.isLt; omega⟩

def fauxLock (s : ReceiveState) : Lanes := fun l =>
  !s.reset.far && decide (∀ b, s.history l b = false)

/-- dts_reorder selects each logical lane independently. The source's invalid
four-bit selector values 12..15 are outside the resolved selector boundary. -/
def receiveStep (s : ReceiveState) (rst : Bool) (slips locks : Lanes)
    (selection : Lane → Lane) : ReceiveState :=
  { reset := resetPipeStep s.reset rst
    history := fun l => shiftHistory (s.history l) (slips l)
    reordered := if rst || s.reset.far then lowLanes else fun l => locks (selection l) }

structure UserState where
  reset : ResetPipe
  metaLock : Lanes
  syncLock : Lanes

def userAssertReset (_s : UserState) : UserState :=
  { reset := assertedPipe, metaLock := lowLanes, syncLock := lowLanes }

def userStep (s : UserState) (rst : Bool) (input : Lanes) : UserState :=
  { reset := resetPipeStep s.reset rst
    metaLock := if rst || s.reset.far then lowLanes else input
    syncLock := if rst || s.reset.far then lowLanes else s.metaLock }

def locked (s : UserState) : Lanes := s.syncLock

structure ControlState where
  resetAsserted : Bool
  receive : ReceiveState
  slip : SlipState
  user : UserState

inductive ControlEvent where
  | reset (asserted : Bool)
  | receiveEdge (slips locks : Lanes) (selection : Lane → Lane)
  | userEdge
  | bothEdges (slips locks : Lanes) (selection : Lane → Lane)

/-- Composed control wiring: logical reordered locks feed the user-clock
synchronizer, and independent domain edges advance only their own registers. -/
def controlStep (s : ControlState) : ControlEvent → ControlState
  | .reset true =>
      ⟨true, receiveAssertReset s.receive, slipAssertReset s.slip, userAssertReset s.user⟩
  | .reset false => { s with resetAsserted := false }
  | .receiveEdge slips locks selection =>
      { s with receive := receiveStep s.receive s.resetAsserted slips locks selection
               slip := slipStep s.slip s.resetAsserted slips }
  | .userEdge => { s with user := userStep s.user s.resetAsserted s.receive.reordered }
  | .bothEdges slips locks selection =>
      { s with receive := receiveStep s.receive s.resetAsserted slips locks selection
               slip := slipStep s.slip s.resetAsserted slips
               user := userStep s.user s.resetAsserted s.receive.reordered }

/-- Source assignment bitslip_int = ~def_resync. Both consumers receive this
same active-high vector; this does not execute the deformatter producing it. -/
def activeLowSlips (defResync : Lanes) : Lanes := fun l => !(defResync l)

def receiveFromResync (s : ControlState) (defResync locks : Lanes)
    (selection : Lane → Lane) : ControlState :=
  controlStep s (.receiveEdge (activeLowSlips defResync) locks selection)

def bothFromResync (s : ControlState) (defResync locks : Lanes)
    (selection : Lane → Lane) : ControlState :=
  controlStep s (.bothEdges (activeLowSlips defResync) locks selection)

def runControl (s : ControlState) (events : List ControlEvent) : ControlState :=
  events.foldl controlStep s

structure Sidebands where
  oneSec : Bool
  tenSec : Bool
  index : Bool
  sync : Bool
  deriving DecidableEq

def flagBits (s : Sidebands) : Bits 4 := fun b =>
  match b.val with | 0 => s.sync | 1 => s.index | 2 => s.tenSec | _ => s.oneSec

/-- Verilog concatenation, with low bits supplied by the second operand. -/
def concatBits {a b : Nat} (high : Bits a) (low : Bits b) : Bits (a + b) := fun i =>
  if h : i.val < b then low ⟨i.val, h⟩ else high ⟨i.val - b, by have := i.isLt; omega⟩

def sliceBits {total : Nat} (input : Bits total) (start width : Nat)
    (valid : start + width ≤ total) : Bits width :=
  fun i => input ⟨start + i.val, by have := i.isLt; omega⟩

def fifoChunk {width : Nat} (pad : Nat) (data : Bits width) (flags : Sidebands) :
    Bits (pad + 4 + width) :=
  concatBits (concatBits (fun _ : Fin pad => false) (flagBits flags)) data

/-- Fixed MUX_FACTOR_BITS=1 branch: the low FIFO half holds din[127:64],
and the high half holds din[63:0]; each has all four flags and four zero pads.
This repaired direct-HDL branch is not admitted by the current Python backend. -/
def halfWidthPack (data : Bits 128) (flags : Sidebands) : Bits 144 :=
  concatBits (fifoChunk 4 (sliceBits data 0 64 (by decide)) flags)
    (fifoChunk 4 (sliceBits data 64 64 (by decide)) flags)

/-- The generated backend admits MUX_FACTOR_BITS=2, using four 36-bit chunks.
The most-significant source chunk is written in the least-significant FIFO bits. -/
def quarterWidthPack (data : Bits 128) (flags : Sidebands) : Bits 144 :=
  concatBits (fifoChunk 0 (sliceBits data 0 32 (by decide)) flags)
    (concatBits (fifoChunk 0 (sliceBits data 32 32 (by decide)) flags)
      (concatBits (fifoChunk 0 (sliceBits data 64 32 (by decide)) flags)
        (fifoChunk 0 (sliceBits data 96 32 (by decide)) flags)))

end Hardware

end Casper.Blocks.VlaDts

