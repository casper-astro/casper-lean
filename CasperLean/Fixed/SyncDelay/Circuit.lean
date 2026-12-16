import CasperLean.Fixed.SyncDelay.Graph

namespace Casper.Fixed.SyncDelay

structure Input where
  sync : Bool
  en : Bool
  delay : Nat

structure State where
  count : Nat
  advanced : Bool

inductive Value where
  | bit (b : Bool)
  | word (n : Nat)
  | absent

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

/-- Combinational cone with registers cut at their pre-clock values. The
    longest combinational path into Out has six nodes, including both ports. -/
def evaluate (g : Graph) (s : State) (x : Nat → Value) : Nat → Id → Value
  | 0, _ => .absent
  | n+1, id =>
    let arg := g.pin (evaluate g s x n) id
    match g.op id with
    | .input p => x p
    | .output 1 => arg 1
    | .constant k _ true 0 true => .word k
    | .counter .. => .word s.count
    | .delay 1 false => .bit s.advanced
    | .logical true 0 => .bit ((arg 1).bitVal && (arg 2).bitVal)
    | .logical false 0 => .bit ((arg 1).bitVal || (arg 2).bitVal)
    | .relational true 0 => .bit (decide ((arg 1).wordVal = (arg 2).wordVal))
    | .relational false 0 => .bit (decide ((arg 1).wordVal ≠ (arg 2).wordVal))
    | .mux _ _ _ 0 => if (arg 1).wordVal = 0 then arg 2 else arg 3
    | _ => .absent

def counterUpdate (bits count : Nat) (load : Bool) (din : Nat) (ce : Bool) : Nat :=
  if load then din % 2^bits
  else if ce then (count + 2^bits - 1) % 2^bits else count

def clock (g : Graph) (s : State) (x : Nat → Value) : State × Value :=
  let v := evaluate g s x 6
  let p := g.pin v .Counter
  let next := match g.op .Counter with
    | .counter b true true true true 0 1 =>
        counterUpdate b s.count (p 1).bitVal (p 2).wordVal (p 3).bitVal
    | _ => 0
  (⟨next, (g.pin v .CounterAdvanced 1).bitVal⟩, v .Out)

def accepted (c : Config) (x : Input) := if gated c then x.sync && x.en else x.sync
def sample (c : Config) (x : Input) := if c.programmable then x.delay else c.delayLen
def service (c : Config) (x : Input) := if c.enabled then x.en else true
def advance (c : Config) (s : State) (x : Input) :=
  let req := accepted c x || decide (s.count ≠ 0)
  if c.enabled then req && x.en else req

def due (c : Config) (s : State) : Bool :=
  let one := decide (1 = s.count)
  if gated c then one && s.advanced else one

def pulse (c : Config) (s : State) (x : Input) : Bool :=
  if useCounter c then
    if c.programmable then due c s || (accepted c x && decide (x.delay = 0)) else due c s
  else x.sync

def nextState (c : Config) (s : State) (x : Input) : State :=
  ⟨counterUpdate (bitWidth c) s.count (accepted c x) (sample c x) (advance c s x),
   if gated c then advance c s x else false⟩

set_option maxHeartbeats 2000000 in
/-- Physical port and register reads reduce to the pin equations on every
    branch, including the combined programmable and enabled circuit. -/
theorem routed_clock (c : Config) (s : State) (x : Input) :
    clock (generate c) s (ports c x) = (nextState c s x, .bit (pulse c s x)) := by
  rcases c with ⟨k,d,en,prog⟩
  cases d <;> cases en <;> cases prog <;> rfl

end Casper.Fixed.SyncDelay
