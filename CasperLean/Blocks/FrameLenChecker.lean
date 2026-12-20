/-
The pinned m2025a frame_len_checker drawing (communications SLX, SID 1904).
This file exposes the actual primitive netlist, with all source ports/wires.
The integer adapter is a Lean resolution boundary, not a MATLAB validator.
-/
import CasperLean.Core.Netlist

namespace Casper.Blocks.FrameLenChecker
open Casper.HW

inductive V | valid | eof | bad | constant | marker | terminal | count | mismatch | equal | hit | enable | oversize | reject | error | out
  deriving DecidableEq, Repr

structure Input where
  valid : Bool
  eof : Bool
  badFrame : Bool
  deriving DecidableEq, Repr

def boolTy : Ty := {w := 1, bool := true}
def bit (b : Bool) : TV := ⟨boolTy, if b then 1 else 0⟩
def word (w n : Nat) : TV := ⟨{w := w}, n⟩

/-- Exact integer ceiling-log width from the mask, including the extra bit. -/
def width (n : Nat) : Nat := Nat.clog 2 n + 1

def sticky : Prim := .regRE true true 0

def counter (w : Nat) : Prim := .counter {w := w, rst := true, en := true}
def constant (w : Nat) (threshold : Int) : Prim :=
  .constant {w := w} threshold "frame_len - 1"

/-- All resolved unsigned widths and integer constants. Width zero and saturated
constants remain explicit interpreter extensions, not vendor-legality claims. -/
def drawing (w : Nat) (threshold : Int) : Netlist V where
  blocks := [(.valid, .inport 1), (.eof, .inport 2), (.bad, .inport 3),
    (.constant, constant w threshold), (.marker, .logical .or 2 0),
    (.terminal, .logical .and 2 0), (.count, counter w),
    (.mismatch, .relational "a!=b" 0), (.equal, .relational "a=b" 0),
    (.hit, .logical .and 2 0), (.enable, .logical .or 2 0), (.oversize, sticky),
    (.reject, .logical .or 2 0), (.error, .logical .and 2 0),
    (.out, .outport 1)]
  wires := [⟨.terminal, 1, .error, 1⟩, ⟨.terminal, 1, .count, 1⟩,
    ⟨.eof, 1, .marker, 2⟩, ⟨.reject, 1, .error, 2⟩,
    ⟨.count, 1, .equal, 1⟩, ⟨.constant, 1, .equal, 2⟩,
    ⟨.valid, 1, .hit, 1⟩, ⟨.equal, 1, .hit, 2⟩,
    ⟨.hit, 1, .enable, 1⟩, ⟨.terminal, 1, .enable, 2⟩,
    ⟨.equal, 1, .oversize, 1⟩, ⟨.terminal, 1, .oversize, 2⟩, ⟨.enable, 1, .oversize, 3⟩,
    ⟨.mismatch, 1, .reject, 1⟩, ⟨.oversize, 1, .reject, 2⟩,
    ⟨.count, 1, .mismatch, 1⟩, ⟨.constant, 1, .mismatch, 2⟩,
    ⟨.bad, 1, .marker, 1⟩, ⟨.valid, 1, .terminal, 2⟩,
    ⟨.valid, 1, .count, 2⟩, ⟨.marker, 1, .terminal, 1⟩,
    ⟨.error, 1, .out, 1⟩]
  name
    | .valid => "valid" | .eof => "eof" | .bad => "bad_frame"
    | .constant => "Constant2" | .marker => "Logical6"
    | .terminal => "Logical1" | .count => "payload_cnt"
    | .mismatch => "Relational1" | .error => "Logical5"
    | .equal => "at_limit" | .hit => "valid_limit" | .enable => "update_length"
    | .oversize => "oversize" | .reject => "length_mismatch"
    | .out => "frame_len_error"

/-- Exact source-node inventory, public ports, state primitive and all drivers.
The node list is dependency-ordered; the register is enabled on every reset. -/
theorem drawing_structure (w : Nat) (threshold : Int) :
    (drawing w threshold).blocks.length = 15 ∧
    (drawing w threshold).wires.length = 22 ∧
    (drawing w threshold).prim .valid = some (.inport 1) ∧
    (drawing w threshold).prim .eof = some (.inport 2) ∧
    (drawing w threshold).prim .bad = some (.inport 3) ∧
    (drawing w threshold).prim .out = some (.outport 1) ∧
    (drawing w threshold).prim .count = some (counter w) ∧
    (drawing w threshold).prim .constant = some (constant w threshold) ∧
    (drawing w threshold).driver .error 1 = some (.terminal, 1) ∧
    (drawing w threshold).driver .count 1 = some (.terminal, 1) ∧
    (drawing w threshold).driver .marker 2 = some (.eof, 1) ∧
    (drawing w threshold).driver .error 2 = some (.reject, 1) ∧
    (drawing w threshold).driver .equal 1 = some (.count, 1) ∧
    (drawing w threshold).driver .equal 2 = some (.constant, 1) ∧
    (drawing w threshold).driver .hit 1 = some (.valid, 1) ∧
    (drawing w threshold).driver .hit 2 = some (.equal, 1) ∧
    (drawing w threshold).driver .enable 1 = some (.hit, 1) ∧
    (drawing w threshold).driver .enable 2 = some (.terminal, 1) ∧
    (drawing w threshold).driver .oversize 1 = some (.equal, 1) ∧
    (drawing w threshold).driver .oversize 2 = some (.terminal, 1) ∧
    (drawing w threshold).driver .oversize 3 = some (.enable, 1) ∧
    (drawing w threshold).driver .reject 1 = some (.mismatch, 1) ∧
    (drawing w threshold).driver .reject 2 = some (.oversize, 1) ∧
    (drawing w threshold).driver .mismatch 1 = some (.count, 1) ∧
    (drawing w threshold).driver .mismatch 2 = some (.constant, 1) ∧
    (drawing w threshold).driver .marker 1 = some (.bad, 1) ∧
    (drawing w threshold).driver .terminal 2 = some (.valid, 1) ∧
    (drawing w threshold).driver .count 2 = some (.valid, 1) ∧
    (drawing w threshold).driver .terminal 1 = some (.marker, 1) ∧
    (drawing w threshold).driver .out 1 = some (.error, 1) := by
  simp [drawing, Netlist.prim, Netlist.driver]

/-- Nonpositive integers have no finite real log2 mask width. This diagnostic
belongs to this Lean adapter: the SLX has no initializer or validation callback. -/
def frameLenChecker (frame_len : Int) : Except String (Netlist V) :=
  if frame_len ≤ 0 then .error "frame_len_checker: mask logarithm has no finite real width"
  else .ok (drawing (width frame_len.toNat) (frame_len - 1))

def inputs (input : Nat → Input) (T : Nat) : Array (Array (Option TV)) :=
  #[(List.range (T+1)).toArray.map fun t => some (bit (input t).valid),
    (List.range (T+1)).toArray.map fun t => some (bit (input t).eof),
    (List.range (T+1)).toArray.map fun t => some (bit (input t).badFrame)]

def readInput (ins : Array (Array (Option TV))) (port t : Nat) : Option TV :=
  (ins[port-1]?.bind (·[t]?)).getD none

/-- Primitive composition below is an execution equation, never the independent
public event specification. Missing values and type checks are retained. -/
def gate (fn : LogicFn) (a b : Option TV) : Option TV := do
  let x ← a
  let y ← b
  (Prim.logical fn 2 0).evalComb [x,y]

def markerTrace (inp : Nat → Nat → Option TV) (t : Nat) : Option TV :=
  gate .or (inp 3 t) (inp 2 t)
def terminalTrace (inp : Nat → Nat → Option TV) (t : Nat) : Option TV :=
  gate .and (markerTrace inp t) (inp 1 t)

def countTrace (w : Nat) (inp : Nat → Nat → Option TV) : Nat → Option TV
  | 0 => (counter w).initState []
  | t+1 => (counter w).stepState (countTrace w inp t) [terminalTrace inp t, inp 1 t]

def mismatchTrace (w : Nat) (threshold : Int) (inp : Nat → Nat → Option TV)
    (t : Nat) : Option TV := do
  let q ← countTrace w inp t
  let k ← (constant w threshold).evalComb []
  (Prim.relational "a!=b" 0).evalComb [q,k]

def equalTrace (w : Nat) (threshold : Int) (inp : Nat → Nat → Option TV)
    (t : Nat) : Option TV := do
  let q ← countTrace w inp t
  let k ← (constant w threshold).evalComb []
  (Prim.relational "a=b" 0).evalComb [q,k]

def hitTrace (w : Nat) (k : Int) (inp : Nat → Nat → Option TV) (t : Nat) :=
  gate .and (inp 1 t) (equalTrace w k inp t)

def enableTrace (w : Nat) (k : Int) (inp : Nat → Nat → Option TV) (t : Nat) :=
  gate .or (hitTrace w k inp t) (terminalTrace inp t)

/-- Once the expected last word passes without a marker, remember it
until a valid terminal. Reset has priority over a simultaneous hit. -/
def stickyTrace (w : Nat) (k : Int) (inp : Nat → Nat → Option TV) : Nat → Option TV
  | 0 => sticky.initState [equalTrace w k inp 0]
  | t+1 => sticky.stepState (stickyTrace w k inp t)
      [equalTrace w k inp t, terminalTrace inp t, enableTrace w k inp t]

def rejectTrace (w : Nat) (k : Int) (inp : Nat → Nat → Option TV) (t : Nat) :=
  gate .or (mismatchTrace w k inp t) (stickyTrace w k inp t)

def outputTrace (w : Nat) (threshold : Int) (inp : Nat → Nat → Option TV)
    (t : Nat) : Option TV :=
  gate .and (terminalTrace inp t) (rejectTrace w threshold inp t)

end Casper.Blocks.FrameLenChecker
