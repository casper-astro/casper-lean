import CasperLean.Fixed.SyncDelay.Graph

namespace Casper.Fixed.SyncDelay

structure Input where
  sync : Bool
  en : Bool
  delay : Nat

structure State where
  count : Nat
  deriving DecidableEq

inductive Value where
  | bit (b : Bool)
  | word (n : Nat)
  | absent
  deriving DecidableEq

def Value.bitVal : Value → Bool
  | .bit b => b
  | _ => false

def Value.wordVal : Value → Nat
  | .word n => n
  | _ => 0

def ports (c : Config) (x : Input) : Nat → Value
  | 1 => .bit x.sync
  | 2 => if c.enabled then .bit x.en else if c.programmable then .word x.delay else .absent
  | 3 => if c.enabled && c.programmable then .word x.delay else .absent
  | _ => .absent

def Graph.op (g : Graph) (id : Id) : Op :=
  match g.nodes.find? (fun n => n.1 == id) with
  | some (_, op) => op
  | none => .warning

def Graph.pin (g : Graph) (v : Id → Value) (id : Id) (p : Nat) : Value :=
  match g.wires.find? (fun w => w.dst == id && w.dstPort == p && w.srcPort == 1) with
  | some w => v w.src
  | none => .absent

/-- Combinational cone with the counter cut at its pre-clock value. The
    longest combinational path (`Counter -> Relational1 -> Logical -> Logical1 -> Logical2`
    and `Counter -> Relational -> ProgrammableSync -> Mux -> Out`) fits in depth 6. -/
def evaluate (g : Graph) (s : State) (x : Nat → Value) : Nat → Id → Value
  | 0, _ => .absent
  | n+1, id =>
    let arg := g.pin (evaluate g s x n) id
    match g.op id with
    | .input p => x p
    | .output 1 => arg 1
    | .constant k _ true 0 true => .word k
    | .counter .. => .word s.count
    | .logical true 0 => .bit ((arg 1).bitVal && (arg 2).bitVal)
    | .logical false 0 => .bit ((arg 1).bitVal || (arg 2).bitVal)
    | .relational true 0 => .bit (decide ((arg 1).wordVal = (arg 2).wordVal))
    | .relational false 0 => .bit (decide ((arg 1).wordVal ≠ (arg 2).wordVal))
    | .mux _ _ _ 0 => if (arg 1).wordVal = 0 then arg 2 else arg 3
    | _ => .absent

/-- Xilinx `xbsIndex_r4/Counter` with `en = 'on'` and `load_pin = 'on'`: `ce` gates
    both `load` and countdown, which is why SID 238 ORs `In` into `Counter.en` via `Logical2`. -/
def counterUpdate (bits count : Nat) (load : Bool) (din : Nat) (ce : Bool) : Nat :=
  if ce then
    if load then din % 2^bits
    else (count + 2^bits - 1) % 2^bits
  else count

def clock (g : Graph) (s : State) (x : Nat → Value) : State × Value :=
  let v := evaluate g s x 6
  let p := g.pin v .Counter
  let next := match g.op .Counter with
    | .counter b true true true true 0 1 =>
        counterUpdate b s.count (p 1).bitVal (p 2).wordVal (p 3).bitVal
    | _ => 0
  (⟨next⟩, v .Out)

def accepted (_c : Config) (x : Input) : Bool := x.sync
def sample (c : Config) (x : Input) : Nat := if c.programmable then x.delay else c.delayLen
def service (c : Config) (x : Input) : Bool := if c.enabled then x.en else true
def advance (c : Config) (s : State) (x : Input) : Bool :=
  let req := x.sync || decide (s.count ≠ 0)
  if c.enabled then x.sync || (req && x.en) else req

def due (_c : Config) (s : State) : Bool :=
  decide (1 = s.count)

def pulse (c : Config) (s : State) (x : Input) : Bool :=
  if useCounter c then
    if c.programmable then due c s || (x.sync && decide (x.delay = 0)) else due c s
  else x.sync

def nextState (c : Config) (s : State) (x : Input) : State :=
  ⟨counterUpdate (bitWidth c) s.count x.sync (sample c x) (advance c s x)⟩

set_option maxHeartbeats 2000000 in
/-- Physical port and register reads reduce to the pin equations on every
    branch, including the combined programmable and enabled circuit. -/
theorem routed_clock (c : Config) (s : State) (x : Input) :
    clock (generate c) s (ports c x) = (nextState c s x, .bit (pulse c s x)) := by
  rcases c with ⟨k,d,en,prog⟩
  cases d <;> cases en <;> cases prog <;> rfl

end Casper.Fixed.SyncDelay
