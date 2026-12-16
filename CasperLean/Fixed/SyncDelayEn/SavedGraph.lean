import CasperLean.Fixed.SyncDelayEn.History

namespace Casper.Fixed.SyncDelayEn
open SyncDelay (Op Input Value counterUpdate)

/-- The number after "238:" in the saved drawing is a local identifier.
    Keep the block name and library reference in addition to its operation. -/
structure Child where
  sid : Nat
  name : String
  source : String
  op : Op

structure Edge where
  src : Nat
  srcPort : Nat
  dst : Nat
  dstPort : Nat

structure Drawing where
  nodes : List Child
  wires : List Edge

/-- Explicit host result of the saved mask's ceil(log2(DelayLen+1)). -/
def savedWidth (host : Nat) := max 2 host

def savedNodes (d host : Nat) : List Child :=
  let w := savedWidth host
  let con (i : Nat) (name : String) (n bits : Nat) : Child :=
    ⟨i, name, "xbsIndex_r4/Constant", .constant n bits true 0 true⟩
  let gate (i : Nat) (name : String) (isAnd : Bool) : Child :=
    ⟨i, name, "xbsIndex_r4/Logical", .logical isAnd 0⟩
  let warn (i : Nat) (name : String) : Child :=
    ⟨i, "warn period " ++ name, "xbsReplacements_r4/Warning", .warning⟩
  [⟨1, "In", "Inport", .input 1⟩, ⟨2, "en", "Inport", .input 2⟩,
   con 3 "Constant" 1 w, con 4 "Constant1" 0 w, con 5 "Constant2" d w,
   con 6 "Constant3" (if d = 0 then 0 else 1) 1,
   ⟨7, "Counter", "xbsIndex_r4/Counter", .counter w true true true true 0 1⟩,
   gate 8 "Logical" false, gate 9 "Logical1" true, gate 17 "Logical2" false,
   ⟨10, "Mux", "xbsIndex_r4/Mux", .mux true 8 2 0⟩,
   ⟨11, "Relational", "xbsIndex_r4/Relational", .relational true 0⟩,
   ⟨12, "Relational1", "xbsIndex_r4/Relational", .relational false 0⟩,
   warn 13 "Logical0", warn 14 "Logical10", warn 15 "Relational10",
   ⟨16, "Out", "Outport", .output 1⟩]

/-- Expanded fanouts in destination block and input pin order. -/
def savedWires : List Edge :=
  [⟨1,1,7,1⟩, ⟨5,1,7,2⟩, ⟨17,1,7,3⟩, ⟨1,1,8,1⟩, ⟨12,1,8,2⟩,
   ⟨8,1,9,1⟩, ⟨2,1,9,2⟩, ⟨1,1,17,1⟩, ⟨9,1,17,2⟩,
   ⟨6,1,10,1⟩, ⟨1,1,10,2⟩, ⟨11,1,10,3⟩, ⟨3,1,11,1⟩, ⟨7,1,11,2⟩,
   ⟨7,1,12,1⟩, ⟨4,1,12,2⟩, ⟨10,1,16,1⟩]

def savedGraph (d host : Nat) : Drawing := ⟨savedNodes d host, savedWires⟩

/-- Separate pin table using the direct primitive settings and all input SIDs. -/
def savedRows (d w : Nat) : List (Child × List Nat) :=
  [(⟨1, "In", "Inport", .input 1⟩, []), (⟨2, "en", "Inport", .input 2⟩, []),
   (⟨3, "Constant", "xbsIndex_r4/Constant", .constant 1 w true 0 true⟩, []),
   (⟨4, "Constant1", "xbsIndex_r4/Constant", .constant 0 w true 0 true⟩, []),
   (⟨5, "Constant2", "xbsIndex_r4/Constant", .constant d w true 0 true⟩, []),
   (⟨6, "Constant3", "xbsIndex_r4/Constant", .constant (decide (0 < d)).toNat 1 true 0 true⟩, []),
   (⟨7, "Counter", "xbsIndex_r4/Counter", .counter w true true true true 0 1⟩, [1, 5, 17]),
   (⟨8, "Logical", "xbsIndex_r4/Logical", .logical false 0⟩, [1, 12]),
   (⟨9, "Logical1", "xbsIndex_r4/Logical", .logical true 0⟩, [8, 2]),
   (⟨17, "Logical2", "xbsIndex_r4/Logical", .logical false 0⟩, [1, 9]),
   (⟨10, "Mux", "xbsIndex_r4/Mux", .mux true 8 2 0⟩, [6, 1, 11]),
   (⟨11, "Relational", "xbsIndex_r4/Relational", .relational true 0⟩, [3, 7]),
   (⟨12, "Relational1", "xbsIndex_r4/Relational", .relational false 0⟩, [7, 4]),
   (⟨13, "warn period Logical0", "xbsReplacements_r4/Warning", .warning⟩, []),
   (⟨14, "warn period Logical10", "xbsReplacements_r4/Warning", .warning⟩, []),
   (⟨15, "warn period Relational10", "xbsReplacements_r4/Warning", .warning⟩, []),
   (⟨16, "Out", "Outport", .output 1⟩, [10])]

def savedLayout (rs : List (Child × List Nat)) : Drawing :=
  ⟨rs.map Prod.fst, rs.flatMap fun (node, drivers) =>
    drivers.zipIdx.map fun (src, i) => ⟨src, 1, node.sid, i+1⟩⟩

theorem saved_layout (d host : Nat) :
    savedGraph d host = savedLayout (savedRows d (max 2 host)) := by
  cases d <;> rfl

def Drawing.op (g : Drawing) (i : Nat) : Op :=
  match g.nodes.find? (fun node => node.sid == i) with
  | some node => node.op
  | none => .warning

def Drawing.pin (g : Drawing) (v : Nat → Value) (i p : Nat) : Value :=
  match g.wires.find? (fun w => w.dst == i && w.dstPort == p && w.srcPort == 1) with
  | some w => v w.src
  | none => .absent

/-- Cut the feedback at the saved counter. The deepest path is from a
    constant or the counter through the comparator and three logical gates. -/
def evaluateSaved (g : Drawing) (n : Nat) (a : Input) : Nat → Nat → Value
  | 0, _ => .absent
  | depth+1, i =>
    let p := g.pin (evaluateSaved g n a depth) i
    match g.op i with
    | .input 1 => .bit a.sync
    | .input 2 => .bit a.en
    | .output 1 => p 1
    | .constant v _ true 0 true => .word v
    | .counter .. => .word n
    | .relational true 0 => .bit (decide ((p 1).wordVal = (p 2).wordVal))
    | .relational false 0 => .bit (decide ((p 1).wordVal ≠ (p 2).wordVal))
    | .logical true 0 => .bit ((p 1).bitVal && (p 2).bitVal)
    | .logical false 0 => .bit ((p 1).bitVal || (p 2).bitVal)
    | .mux true 8 2 0 => if (p 1).wordVal = 0 then p 2 else p 3
    | _ => .absent

def savedClock (g : Drawing) (n : Nat) (a : Input) : Nat × Value :=
  let v := evaluateSaved g n a 5
  let p := g.pin v 7
  let next := match g.op 7 with
    | .counter w true true true true 0 1 =>
      counterUpdate w n (p 1).bitVal (p 2).wordVal (p 3).bitVal
    | _ => 0
  (next, v 16)

set_option maxHeartbeats 600000 in
theorem saved_clock_pins (d host n : Nat) (a : Input) :
    savedClock (savedGraph d host) n a =
      (counterUpdate (savedWidth host) n a.sync d
        (a.sync || ((a.sync || decide (n ≠ 0)) && a.en)),
       .bit (if d = 0 then a.sync else decide (1 = n))) := by
  cases d <;> rfl

end Casper.Fixed.SyncDelayEn
