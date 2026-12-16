import Std

/-! Executable bit-vector and register semantics of the pinned gbe_mux graph.
The primitive interpretation is explicit: zero-latency gates, unsigned concat,
zero-extension for a full-precision mux, and synchronous reset-before-enable.
No claim about vendor execution is an axiom of this model. -/
namespace Casper.GbeMux

structure Format where
  dataBits : Nat
  ipBits : Nat
  deriving DecidableEq, Repr

def packetFormat : Format := ⟨64, 32⟩

structure Lane (f : Format) where
  data : BitVec f.dataBits
  destIp : BitVec f.ipBits
  valid : Bool
  eof : Bool
  discard : Bool
  deriving DecidableEq, Repr

structure Input (f0 f1 : Format) where
  lane0 : Lane f0
  lane1 : Lane f1
  rdAck : Bool
  deriving DecidableEq, Repr

structure State where
  remember0 : Bool
  remember1 : Bool
  select : Bool
  deriving DecidableEq, Repr

def initial : State := ⟨false, true, false⟩

structure Output where
  data : BitVec 64
  valid : Bool
  ipAddr : BitVec 32
  eof : Bool
  discard : Bool
  ack0 : Bool
  ack1 : Bool
  status : Bool
  deriving DecidableEq, Repr

def busWidth (f : Format) : Nat := 3 + f.ipBits + f.dataBits

def pack {f : Format} (x : Lane f) : BitVec (busWidth f) :=
  (((BitVec.ofBool x.valid ++ BitVec.ofBool x.eof) ++
    BitVec.ofBool x.discard) ++ x.destIp) ++ x.data

def selectedBus {f0 f1 : Format} (s : State) (i : Input f0 f1) :
    BitVec (max (busWidth f0) (busWidth f1)) :=
  if s.select then (pack i.lane1).setWidth _ else (pack i.lane0).setWidth _

def terminal {f : Format} (x : Lane f) : Bool :=
  x.valid && (x.eof || x.discard)

def setWire {f0 f1 : Format} (s : State) (i : Input f0 f1) : Bool :=
  (s.remember0 || terminal i.lane0) && i.lane1.valid

def resetWire {f0 f1 : Format} (s : State) (i : Input f0 f1) : Bool :=
  (s.remember1 || terminal i.lane1) && i.lane0.valid

def register (old data enable reset : Bool) : Bool :=
  if reset then false else if enable then data else old

def next {f0 f1 : Format} (s : State) (i : Input f0 f1) : State :=
  ⟨register s.remember0 (terminal i.lane0) i.lane0.valid false,
   register s.remember1 (terminal i.lane1) i.lane1.valid false,
   register s.select (setWire s i) (setWire s i) (resetWire s i)⟩

def decode {w : Nat} (b : BitVec w) (select ack : Bool) : Output :=
  ⟨b.extractLsb' 0 64, b.getLsbD 98, b.extractLsb' 64 32,
   b.getLsbD 98 && b.getLsbD 97, b.getLsbD 96,
   ack && !select, ack && select, select⟩

def output {f0 f1 : Format} (s : State) (i : Input f0 f1) : Output :=
  decode (selectedBus s i) s.select i.rdAck

def step {f0 f1 : Format} (s : State) (i : Input f0 f1) : Output × State :=
  (output s i, next s i)

def stateAt {f0 f1 : Format} (input : Nat → Input f0 f1) : Nat → State
  | 0 => initial
  | t + 1 => (step (stateAt input t) (input t)).2

def run {f0 f1 : Format} (input : Nat → Input f0 f1) (t : Nat) : Output :=
  (step (stateAt input t) (input t)).1

/- Independent public specification: fields are identified by bit position;
remembered values are retrieved by the last relevant input event. -/
def fieldBit {f : Format} (x : Lane f) (k : Nat) : Bool :=
  if k < f.dataBits then x.data.getLsbD k
  else if k < f.dataBits + f.ipBits then x.destIp.getLsbD (k - f.dataBits)
  else if k = f.dataBits + f.ipBits then x.discard
  else if k = f.dataBits + f.ipBits + 1 then x.eof
  else if k = f.dataBits + f.ipBits + 2 then x.valid
  else false

def readBits (bits : Nat → Bool) (start : Nat) : (n : Nat) → BitVec n
  | 0 => 0
  | n + 1 => BitVec.cons (bits (start + n)) (readBits bits start n)

def specOutput {f0 f1 : Format} (select : Bool) (i : Input f0 f1) : Output :=
  let bit := if select then fieldBit i.lane1 else fieldBit i.lane0
  ⟨readBits bit 0 64, bit 98, readBits bit 64 32,
   bit 98 && bit 97, bit 96,
   i.rdAck && !select, i.rdAck && select, select⟩

def latest (event : Nat → Bool) : Nat → Option Nat
  | 0 => none
  | t + 1 => if event t then some t else latest event t

def remembered (fallback : Bool) (event value : Nat → Bool) (t : Nat) : Bool :=
  match latest event t with
  | none => fallback
  | some k => value k

def marker0 {f0 f1 : Format} (input : Nat → Input f0 f1) (t : Nat) : Bool :=
  remembered false (fun k => (input k).lane0.valid)
    (fun k => (input k).lane0.eof || (input k).lane0.discard) t

def marker1 {f0 f1 : Format} (input : Nat → Input f0 f1) (t : Nat) : Bool :=
  remembered true (fun k => (input k).lane1.valid)
    (fun k => (input k).lane1.eof || (input k).lane1.discard) t

def request0 {f0 f1 : Format} (input : Nat → Input f0 f1) (t : Nat) : Bool :=
  (marker1 input t || ((input t).lane1.valid &&
    ((input t).lane1.eof || (input t).lane1.discard))) && (input t).lane0.valid

def request1 {f0 f1 : Format} (input : Nat → Input f0 f1) (t : Nat) : Bool :=
  (marker0 input t || ((input t).lane0.valid &&
    ((input t).lane0.eof || (input t).lane0.discard))) && (input t).lane1.valid

def selected {f0 f1 : Format} (input : Nat → Input f0 f1) (t : Nat) : Bool :=
  remembered false (fun k => request0 input k || request1 input k)
    (fun k => !request0 input k) t

def specState {f0 f1 : Format} (input : Nat → Input f0 f1) (t : Nat) : State :=
  ⟨marker0 input t, marker1 input t, selected input t⟩

def specification {f0 f1 : Format} (input : Nat → Input f0 f1) (t : Nat) : Output :=
  specOutput (selected input t) (input t)

def packetSpec (select : Bool) (i : Input packetFormat packetFormat) : Output :=
  let x := if select then i.lane1 else i.lane0
  ⟨x.data, x.valid, x.destIp, x.valid && x.eof, x.discard,
    i.rdAck && !select, i.rdAck && select, select⟩

def transfer {f0 f1 : Format} (input : Nat → Input f0 f1) (t : Nat) : Option (Nat × Bool) :=
  if (run input t).valid && (input t).rdAck then some (t, (run input t).status) else none

def admission (input : Nat → Input packetFormat packetFormat) (t : Nat) : Option (Nat × Bool) :=
  if (input t).lane0.valid && (run input t).ack0 then some (t, false)
  else if (input t).lane1.valid && (run input t).ack1 then some (t, true)
  else none

def trace {f0 f1 : Format} (input : Nat → Input f0 f1) (n : Nat) : List Output :=
  (List.range n).map (run input)

def transferTrace {f0 f1 : Format} (input : Nat → Input f0 f1) (n : Nat) : List (Nat × Bool) :=
  (List.range n).filterMap (transfer input)

def admissionTrace (input : Nat → Input packetFormat packetFormat) (n : Nat) : List (Nat × Bool) :=
  (List.range n).filterMap (admission input)

end Casper.GbeMux
