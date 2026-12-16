/-
Resolved numeric source model for `casper_library_bus/bus_replicate`.

`firstFanout` and `laterFanout` are the natural results of the source numeric
resolution (`floor` and `ceil` respectively). Their calculation by MATLAB or
opaque machine-float functions is a stated correspondence boundary. The loop,
forced final stage, modulo parent routing, child `bus_create`, retiming flags,
and cleanup are preserved. Every natural resolution result is represented,
including zero; no primitive correctness premise is introduced.
-/
import CasperLean.Blocks.Bus

namespace Casper.Blocks.BusReplicateResolved
open Casper.HW

/-- A scalar source configuration after numeric fanout resolution. Signed and
empty configuration inputs are handled by the public family adapter. -/
structure P where
  replication : ℕ
  latency : ℕ
  misc : Bool
  behavioral : Bool := false
  firstFanout : ℕ := 1
  laterFanout : ℕ := 1

def generate (p : P) : Except String (Netlist BR) := do
  if p.replication = 0 then throw "replication 0: block emptied (not modelled)"
  let R := p.replication
  let L := p.latency
  let mut blocks : List (BR × Prim) := [(.inp, .inport 1)]
  let mut wires : List (Wire BR) := []
  if p.misc then blocks := blocks ++ [(.misci, .inport 2)]
  if L > 0 then
    let mut prev := 1
    for s in List.range L do
      let rep := if s = 0 then p.firstFanout else p.laterFanout
      let req := if s = L - 1 then R else min (prev * rep) R
      for i in List.range req do
        let ret := if req = R ∧ s ≠ L - 1 then true else p.behavioral
        blocks := blocks ++ [(.din s i, .delay 1 ret)]
        wires := wires ++ [if s = 0 then ⟨.inp, 1, .din s i, 1⟩ else ⟨.din (s - 1) (i % prev), 1, .din s i, 1⟩]
      prev := req
    if p.misc then
      blocks := blocks ++ [(.dmisc, .delay L true)]
      wires := wires ++ [⟨.misci, 1, .dmisc, 1⟩]
  blocks := blocks ++ [(.bussify, .lib "casper_library_flow_control/bus_create" [("inputNum", toString R)] R 1
      (Netlist.sem 64 (busCreate R))),
    (.out, .outport 1)]
  for i in List.range R do
    wires := wires ++ [⟨if L > 0 then .din (L - 1) i else .inp, 1, .bussify, i + 1⟩]
  wires := wires ++ [⟨.bussify, 1, .out, 1⟩]
  if p.misc then
    blocks := blocks ++ [(.misco, .outport 2)]
    wires := wires ++ [⟨if L > 0 then .dmisc else .misci, 1, .misco, 1⟩]
  let name : BR → String
    | .inp => "in" | .misci => "misci" | .din s r => s!"din{s}_{r}" | .dmisc => "dmisc"
    | .bussify => "bussify" | .out => "out" | .misco => "misco"
  return (Netlist.mk blocks wires name).clean

/-- Preserve the exact results of the legacy machine-float resolver. -/
def ofLegacy (p : Casper.Blocks.BusReplicateP) : P where
  replication := p.replication
  latency := p.latency
  misc := p.misc
  behavioral := p.behavioral
  firstFanout := p.rps.floor.toUInt64.toNat
  laterFanout := p.rps.ceil.toUInt64.toNat

/-- Unconditional implementation bridge: every legacy result is preserved,
including the legacy zero-count error and malformed dangling-parent drawings.
This bridge does not assert correctness of the opaque float resolver. -/
theorem generate_ofLegacy (p : Casper.Blocks.BusReplicateP) :
    generate (ofLegacy p) = Casper.Blocks.busReplicate p := by
  rfl

/-- Forget the explicitly resolved fanouts for a legacy configuration. -/
def toLegacy (p : P) : Casper.Blocks.BusReplicateP :=
  ⟨p.replication, p.latency, p.misc, p.behavioral⟩

/-- Zero and one stage never consume numeric fanout resolution: zero stages
bypass the tree, and a sole stage is forced to the full replication count. -/
theorem generate_shallow_toLegacy (p : P) (hL : p.latency ≤ 1) :
    generate p = Casper.Blocks.busReplicate (toLegacy p) := by
  rcases p with ⟨R, L, misc, behavioral, first, later⟩
  have hL' : L = 0 ∨ L = 1 := by change L ≤ 1 at hL; omega
  rcases hL' with rfl | rfl <;> rfl

end Casper.Blocks.BusReplicateResolved
