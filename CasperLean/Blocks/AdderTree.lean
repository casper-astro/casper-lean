/-
  `casper_library_misc/adder_tree` (`adder_tree_init.m`, drawn): a binary tree of full-precision
  `AddSub`s, `latency` per stage, `ceil(log2 n_inputs)` stages; an odd operand at a stage goes
  through a `Delay` of the same latency; `sync` is delayed by `stages*latency`.
-/
import CasperLean.Core.Netlist

namespace Casper.Blocks

open Casper.HW

structure AdderTreeP where
  nInputs : ℤ := 3
  latency : ℤ := 1
  /-- `adder_tree_init`'s default is `off`; the library block's mask is set to `on`. -/
  firstStageHdl : Bool := false
  adderImp : String := "Fabric"
  dvalidEn : Bool := false
  floatingPoint : Bool := false
  deriving Repr

inductive AddV | sync | syncDelay | syncOut | din (i : ℕ) | dout | addr (k : ℕ) | dly (k : ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- `ceil(log2 n)` for `n ≥ 1`: the least `s` with `n ≤ 2^s`. -/
def ceilLog2 (n : ℕ) : ℕ := if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

/-- One stage of the tree: from the operands `prev` (in order) draw `addr`/`dly` blocks numbered
from `cnt + 1`; returns (blocks, wires, this stage's operands, next count). -/
def adderStage (lat : ℕ) (beh : Bool) (hw : String) (prev : List AddV) (cnt : ℕ) :
    List (AddV × Prim) × List (Wire AddV) × List AddV × ℕ := Id.run do
  let curN := prev.length
  let nAdds := curN / 2
  let newN := nAdds + curN % 2
  let mut blocks := []
  let mut wires := []
  let mut outs := []
  let mut c := cnt
  for j in [1:newN+1] do
    c := c + 1
    if j ≤ nAdds then
      blocks := blocks ++ [(.addr c, .addTree lat beh hw)]
      wires := wires ++ [⟨prev[2*j-2]!, 1, .addr c, 1⟩, ⟨prev[2*j-1]!, 1, .addr c, 2⟩]
      outs := outs ++ [AddV.addr c]
    else
      blocks := blocks ++ [(.dly c, .delay lat true)]
      wires := wires ++ [⟨prev[2*j-2]!, 1, .dly c, 1⟩]
      outs := outs ++ [AddV.dly c]
  return (blocks, wires, outs, c)

/-- `adder_tree_init`. Fixed point only (`floating_point` and `dvalid_en` are not modelled). -/
def adderTree (p : AdderTreeP) : Except String (Netlist AddV) := do
  if p.floatingPoint then throw "adder_tree: floating point not modelled"
  if p.dvalidEn then throw "adder_tree: dvalid_en not modelled"
  if p.nInputs < 1 then throw "adder_tree_init.m: Index exceeds the number of array elements"
  let n := p.nInputs.toNat
  let lat := p.latency.toNat
  let stages := ceilLog2 n
  let hw := if p.adderImp = "Behavioral" then "Fabric" else p.adderImp
  let beh := p.adderImp = "Behavioral"
  let firstHdl := if p.adderImp = "on" then true else p.firstStageHdl
  let mut blocks : List (AddV × Prim) :=
    [(.sync, .inport 1), (.syncDelay, .delay (stages * lat) true), (.syncOut, .outport 1)] ++
    (List.range n).map (fun i => (.din (i + 1), .inport (i + 2))) ++ [(.dout, .outport 2)]
  let mut wires : List (Wire AddV) := [⟨.sync, 1, .syncDelay, 1⟩, ⟨.syncDelay, 1, .syncOut, 1⟩]
  if stages = 0 then
    wires := wires ++ [⟨.din 1, 1, .dout, 1⟩]
  else
    let mut prev : List AddV := (List.range n).map fun i => .din (i + 1)
    let mut cnt := 0
    let mut stage := 0
    while prev.length > 1 do
      stage := stage + 1
      let (b, w, outs, c) := adderStage lat (if stage = 1 then firstHdl else beh) hw prev cnt
      blocks := blocks ++ b
      wires := wires ++ w
      prev := outs
      cnt := c
    wires := wires ++ [⟨prev[0]!, 1, .dout, 1⟩]
  let name : AddV → String
    | .sync => "sync" | .syncDelay => "sync_delay" | .syncOut => "sync_out"
    | .din i => s!"din{i}" | .dout => "dout" | .addr k => s!"addr{k}" | .dly k => s!"dly{k}"
  return (Netlist.mk blocks wires name).clean

end Casper.Blocks
