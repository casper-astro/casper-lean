/-
  Timing blocks: `casper_library_delays/pipeline` (`pipeline_init.m`, drawn),
  `casper_library_misc/edge_detect` (`edge_detect_init.m`, a static subsystem whose init only sets
  the `edge_op` function) and `casper_library_delays/sync_delay`, `sync_delay_en`,
  `sync_delay_prog` (static subsystems; the mask only computes `BitWidth` and `UseCounter`).
-/
import CasperLean.Core.Netlist

namespace Casper.Blocks

open Casper.HW

/-! ### pipeline -/

inductive PipeV | d | q | reg (z : ℕ)
  deriving DecidableEq, Repr

/-- `pipeline_init(blk, 'latency', csp_latency)`: `latency` registers in a chain. -/
def pipeline (latency : ℤ) : Except String (Netlist PipeV) := do
  if latency < 0 then throw "pipeline_init.m: Latency setting must be greater than or equal to 0"
  let L := latency.toNat
  let blocks : List (PipeV × Prim) :=
    [(.d, .inport 1), (.q, .outport 1)] ++ (List.range L).map fun z => (.reg z, .register)
  let wires : List (Wire PipeV) :=
    if L = 0 then [⟨.d, 1, .q, 1⟩]
    else (List.range (L - 1)).map (fun z => ⟨.reg z, 1, .reg (z + 1), 1⟩) ++
      [⟨.d, 1, .reg 0, 1⟩, ⟨.reg (L - 1), 1, .q, 1⟩]
  let name : PipeV → String
    | .d => "d" | .q => "q" | .reg z => s!"Register{z}"
  return (Netlist.mk blocks wires name).clean

/-! ### edge_detect -/

inductive EdgeV | inp | delay | inverter | edgeOp | out
  deriving DecidableEq, Repr

/-- `out = edge_op(¬in, in delayed by one)`; `edge_op` from the edge and polarity popups. -/
def edgeDetect (edge polarity : String) : Except String (Netlist EdgeV) := do
  -- an unknown choice only opens an `errordlg`; `set_param` then fails on the unset `edge_op`
  let fn ← match polarity, edge with
    | "Active High", "Rising" => pure LogicFn.nor
    | "Active High", "Falling" => pure .and
    | "Active High", "Both" => pure .xnor
    | "Active Low", "Rising" => pure .or
    | "Active Low", "Falling" => pure .nand
    | "Active Low", "Both" => pure .xor
    | _, _ => throw "Unrecognized function or variable 'edge_op'"
  let blocks : List (EdgeV × Prim) := [(.inp, .inport 1), (.delay, .delay 1 false),
    (.inverter, .inverter 0), (.edgeOp, .logical fn 2 0), (.out, .outport 1)]
  let wires : List (Wire EdgeV) := [⟨.inp, 1, .delay, 1⟩, ⟨.inp, 1, .inverter, 1⟩,
    ⟨.inverter, 1, .edgeOp, 1⟩, ⟨.delay, 1, .edgeOp, 2⟩, ⟨.edgeOp, 1, .out, 1⟩]
  let name : EdgeV → String
    | .inp => "in" | .delay => "Delay" | .inverter => "Inverter" | .edgeOp => "edge_op"
    | .out => "out"
  return Netlist.mk blocks wires name

/-! ### sync_delay, sync_delay_en, sync_delay_prog -/

inductive SyncV | inp | en | delay | c0 | c1 | c2 | c3 | counter | logical | logical1 | logical2
  | mux | rel | rel1 | out | warn (s : String)
  deriving DecidableEq, Repr

/-- `BitWidth = max(2, ceil(log2(DelayLen+1)))`: the least `b ≥ 2` with `DelayLen < 2^b`. -/
def syncBitWidth (D : ℕ) : ℕ := max 2 (Nat.log2 D + 1)

/-- The three sync delays. `sync_delay`: `Out = UseCounter ? (count = 1) : In`; the counter
loads `DelayLen` on `In` and counts down while nonzero. `sync_delay_en` counts only while `en`
(it still loads on `In`). `sync_delay_prog`: the delay comes from the `delay` port, the width is
`MaxDelay`, and there is no bypass. -/
def syncDelay (variant : String) (D : ℕ) : Except String (Netlist SyncV) := do
  let prog := variant = "sync_delay_prog"
  let useEn := variant = "sync_delay_en"
  let w := if prog then D else syncBitWidth D
  let uc : ℕ := if D = 0 then 0 else 1
  let cU (raw : ℕ) (str : String) : Prim := .constant { w := w } raw str
  let mut blocks : List (SyncV × Prim) :=
    [(.inp, .inport 1)] ++ (if useEn ∨ prog then [((if prog then .delay else .en), .inport 2)] else []) ++
    [(.c0, cU 1 "1"), (.c1, cU 0 "0")] ++
    (if prog then [] else [(.c2, cU D (toString D)), (.c3, .constant { w := 1 } uc (toString uc))]) ++
    [(.counter, .counter { w := w, up := false, load := true, en := true }),
     (.logical, .logical .or 2 0)] ++
    (if useEn then [(.logical1, .logical .and 2 0), (.logical2, .logical .or 2 0)] else []) ++
    (if prog then [] else [(.mux, .mux 2 0)]) ++
    [(.rel, .relational "a=b" 0), (.rel1, .relational "a!=b" 0), (.out, .outport 1)]
  let warns := if useEn then ["Logical0", "Logical10", "Relational10"]
    else if prog then [] else ["Logical0", "Relational10"]
  blocks := blocks ++ warns.map fun s => (.warn s, .inert "xbsReplacements_r4/Warning")
  let wires : List (Wire SyncV) :=
    [⟨.c0, 1, .rel, 1⟩, ⟨.c1, 1, .rel1, 2⟩, ⟨.counter, 1, .rel, 2⟩, ⟨.counter, 1, .rel1, 1⟩,
     ⟨.inp, 1, .counter, 1⟩, ⟨.inp, 1, .logical, 1⟩, ⟨.rel1, 1, .logical, 2⟩] ++
    (if prog then [⟨.delay, 1, .counter, 2⟩, ⟨.logical, 1, .counter, 3⟩, ⟨.rel, 1, .out, 1⟩]
     else [⟨.c2, 1, .counter, 2⟩, ⟨.c3, 1, .mux, 1⟩, ⟨.inp, 1, .mux, 2⟩, ⟨.rel, 1, .mux, 3⟩,
       ⟨.mux, 1, .out, 1⟩]) ++
    (if useEn then [⟨.logical, 1, .logical1, 1⟩, ⟨.en, 1, .logical1, 2⟩, ⟨.inp, 1, .logical2, 1⟩,
       ⟨.logical1, 1, .logical2, 2⟩, ⟨.logical2, 1, .counter, 3⟩]
     else if prog then [] else [⟨.logical, 1, .counter, 3⟩])
  let name : SyncV → String
    | .inp => if prog then "sync" else "In" | .en => "en" | .delay => "delay"
    | .c0 => "Constant" | .c1 => "Constant1" | .c2 => "Constant2" | .c3 => "Constant3"
    | .counter => "Counter" | .logical => "Logical" | .logical1 => "Logical1"
    | .logical2 => "Logical2" | .mux => "Mux" | .rel => "Relational" | .rel1 => "Relational1"
    | .out => if prog then "sync_out" else "Out" | .warn s => s!"warn period {s}"
  return Netlist.mk blocks wires name

end Casper.Blocks
