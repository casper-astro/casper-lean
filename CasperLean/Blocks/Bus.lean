/-
  Tier-0 CASPER blocks (bus plumbing), transcribed from their init scripts as netlists.

  Each generator mirrors its `*_init.m` line by line: the same parameter checks (an error is
  `Except.error`), the same blocks with the same names and parameters, the same wires. The
  drawings are compared against MATLAB in `validation/` (`DumpNl.lean`, `diff_netlists.py`).

  Source: casper-astro/mlib_devel `m2021a` @ 0b8150e7e, `casper_library/`.
-/
import CasperLean.Core.Netlist
import CasperLean.Blocks.Munge

namespace Casper.Blocks

open Casper.HW

/-- MATLAB `mat2str` of an integer row vector: a scalar without brackets. -/
def mat2str (l : List ℤ) : String :=
  match l with
  | [x] => toString x
  | _ => "[" ++ " ".intercalate (l.map toString) ++ "]"

/-! ### `bus_expand` (`bus_expand_init.m`) -/

inductive BE | busIn | slice (k : ℕ) | reint (k : ℕ) | out (k : ℕ)
  deriving DecidableEq, Repr

structure BusExpandP where
  /-- `mode = 'divisions of equal size'` (else arbitrary size). -/
  equal : Bool
  outputNum : ℤ
  outputWidth : List ℤ
  outputBinaryPt : List ℤ
  outputArithmeticType : List ℤ

def busExpand (p : BusExpandP) : Except String (Netlist BE) := do
  let mut ws := p.outputWidth
  let mut bps := p.outputBinaryPt
  let mut ats := p.outputArithmeticType
  if !p.equal then
    if (ws.length ≠ bps.length ∧ bps.length ≠ 1) ∨ (ws.length ≠ ats.length ∧ ats.length ≠ 1) then
      throw "Division width, binary point and arithmetic type vectors must be the same length"
    if ats.length = 1 then ats := List.replicate ws.length (ats.getD 0 0)
    if bps.length = 1 then bps := List.replicate ws.length (bps.getD 0 0)
  let n : ℤ := if p.equal then p.outputNum else ws.length
  if p.equal ∧ n ≤ 0 then throw "Need one or more outputs!"
  let vals := if p.equal then 1 else n.toNat
  let at? (l : List ℤ) (i : ℕ) : Except String ℤ :=
    match l[i]? with | some v => pure v | none => throw "Index exceeds the number of array elements"
  for d in List.range vals do
    let w ← at? ws d
    let bp ← at? bps d
    let t ← at? ats d
    if w ≤ 0 then throw "Need non-zero output width!"
    if bp > w then throw "Binary point > output width makes no sense!"
    if t ∉ [9, 2, 1, 0] then throw "Arithmetic type must be one of 0,1,2,9!"
    if t = 2 ∧ (w ≠ 1 ∨ bp ≠ 0) then throw "Division width must be 1 and binary point 0 for Boolean"
  let N := n.toNat
  let mut blocks : List (BE × Prim) := [(.busIn, .inport 1)]
  let mut wires : List (Wire BE) := []
  let mut acc : ℤ := 0
  let mut port := 1
  for q in List.range N do
    let idx := if p.equal then 0 else q
    let w ← at? ws idx
    let bp ← at? bps idx
    let t ← at? ats idx
    if t ≠ 9 then
      let k := N - q                            -- blockNum = outputNum + 1 - p
      blocks := blocks ++ [(.slice k, .sliceU w.toNat (-acc) (t = 2))]
      wires := wires ++ [⟨.busIn, 1, .slice k, 1⟩]
      let src := if t = 2 then BE.slice k else BE.reint k
      if t ≠ 2 then
        blocks := blocks ++ [(.reint k, .reinterpret (if t = 1 then .signed else .unsigned) bp)]
        wires := wires ++ [⟨.slice k, 1, .reint k, 1⟩]
      blocks := blocks ++ [(.out k, .outport port)]
      wires := wires ++ [⟨src, 1, .out k, 1⟩]
      port := port + 1
    acc := acc + w
  let name : BE → String
    | .busIn => "bus_in"
    | .slice k => s!"slice{k}"
    | .reint k => s!"reinterpret{k}"
    | .out k =>
      let s := s!"out{k}"
      let s := if k = 1 then "lsb_" ++ s else s
      if k = N then "msb_" ++ s else s
  return (Netlist.mk blocks wires name).clean

/-! ### `bus_create` (`bus_create_init.m`) -/

inductive BC | busOut | concat | inp (k : ℕ) | reint (k : ℕ)
  deriving DecidableEq, Repr

def busCreate (n : ℤ) : Except String (Netlist BC) := do
  let N := n.toNat
  let mut blocks : List (BC × Prim) := [(.busOut, .outport 1)]
  let mut wires : List (Wire BC) := []
  if n > 1 then
    blocks := blocks ++ [(.concat, .concat N)]
    wires := wires ++ [⟨.concat, 1, .busOut, 1⟩]
  for q in List.range N do
    let k := q + 1
    blocks := blocks ++ [(.inp k, .inport k), (.reint k, .reinterpret .unsigned 0)]
    wires := wires ++ [⟨.inp k, 1, .reint k, 1⟩,
      if n > 1 then ⟨.reint k, 1, .concat, k⟩ else ⟨.reint k, 1, .busOut, 1⟩]
  let name : BC → String
    | .busOut => "bus_out"
    | .concat => "concatenate"
    | .inp k => s!"in{k}"
    | .reint k => s!"reinterpret{k}"
  return (Netlist.mk blocks wires name).clean

/-! ### `munge` (`munge_init.m`), drawing part -/

inductive MG | din | reinterpretOut | dout | reinterpret | split | join
  deriving DecidableEq, Repr

structure MungeP where
  divisions : ℤ
  divSize : List ℤ
  order : List ℤ
  arithTypeOut : Arith := .unsigned
  binPtOut : ℤ := 0

def munge (p : MungeP) : Except String (Netlist MG) := do
  if p.divisions < 1 then throw "divisions < 1: block emptied (not modelled)"
  if p.divisions > 1 ∧ p.divSize.all (· < 1) then throw "Some divisions must have non-zero size"
  if p.divSize.length ≠ 1 ∧ p.divSize.length ≠ p.divisions.toNat then
    throw "Reported number of divisions does not match division description length"
  if p.order.any fun o => o < 0 ∨ o > p.divisions - 1 then
    throw "Output order elements must be in range"
  let dsMod := p.divSize.filter (· ≠ 0)
  let nMod := dsMod.length
  -- `find(div_size == 0)`, 0-based
  let zs := (List.range p.divSize.length).filter fun i => p.divSize.getD i 0 = 0
  let some ordMod := Casper.Munge.orderMod zs p.order
    | throw "Matrix index is out of range for deletion."
  let mut nBitsOut : ℤ := 0
  for o in ordMod do
    if o < 0 then throw "Index in position 1 is invalid (order entry < 0 after zero removal)"
    if dsMod.length = 1 then nBitsOut := nBitsOut + dsMod.getD 0 0 * (o + 1)
    else
      match dsMod[(o + 1 - 1).toNat]? with
      | some v => nBitsOut := nBitsOut + v
      | none => throw "Index exceeds the number of array elements"
  if nBitsOut < p.binPtOut then throw "binary point position greater than number of bits"
  let equal := dsMod.length = 1
  let inputNum : ℕ := if equal then nMod else ordMod.length
  let mut blocks : List (MG × Prim) :=
    [(.din, .inport 1), (.reinterpretOut, .reinterpret p.arithTypeOut p.binPtOut), (.dout, .outport 1)]
  let mut wires : List (Wire MG) := [⟨.reinterpretOut, 1, .dout, 1⟩]
  if p.divisions < 2 then
    wires := wires ++ [⟨.din, 1, .reinterpretOut, 1⟩]
  else
    let zeros := List.replicate nMod (0 : ℤ)
    blocks := blocks ++ [(.reinterpret, .reinterpret .unsigned 0),
      (.split, .lib "casper_library_flow_control/bus_expand"
        [("mode", if equal then "divisions of equal size" else "divisions of arbitrary size"),
         ("outputNum", toString nMod), ("outputWidth", mat2str dsMod),
         ("outputBinaryPt", mat2str zeros), ("outputArithmeticType", mat2str zeros)] 1 nMod
        (Netlist.sem 64 (busExpand ⟨equal, nMod, dsMod, zeros, zeros⟩))),
      (.join, .lib "casper_library_flow_control/bus_create" [("inputNum", toString inputNum)]
        inputNum 1 (Netlist.sem 64 (busCreate inputNum)))]
    wires := wires ++ [⟨.din, 1, .reinterpret, 1⟩, ⟨.reinterpret, 1, .split, 1⟩,
      ⟨.join, 1, .reinterpretOut, 1⟩]
    -- `split` has `nMod` outputs (`outputNum = divisions_mod`); a port beyond that is an error
    for (o, d) in ordMod.zip (List.range ordMod.length) do
      let sp := (o + 1).toNat
      if sp > nMod then throw s!"Invalid Simulink object name: split/{sp}"
      if d + 1 > inputNum then throw s!"Invalid Simulink object name: join/{d + 1}"
      wires := wires ++ [⟨.split, sp, .join, d + 1⟩]
  let name : MG → String
    | .din => "din" | .reinterpretOut => "reinterpret_out" | .dout => "dout"
    | .reinterpret => "reinterpret" | .split => "split" | .join => "join"
  return (Netlist.mk blocks wires name).clean

/-! ### `bus_replicate` (`bus_replicate_init.m`) -/

inductive BR | inp | misci | din (s r : ℕ) | dmisc | bussify | out | misco
  deriving DecidableEq, Repr

structure BusReplicateP where
  replication : ℕ
  latency : ℕ
  misc : Bool
  behavioral : Bool := false

/-- `rep` for each stage, from `rps = replication^(1/latency)` in double precision, as MATLAB
computes it: `floor` at stage 0, `ceil` after. -/
def BusReplicateP.rps (p : BusReplicateP) : Float :=
  Float.pow p.replication.toFloat (1.0 / p.latency.toFloat)

def busReplicate (p : BusReplicateP) : Except String (Netlist BR) := do
  if p.replication = 0 then throw "replication 0: block emptied (not modelled)"
  let R := p.replication
  let L := p.latency
  let mut blocks : List (BR × Prim) := [(.inp, .inport 1)]
  let mut wires : List (Wire BR) := []
  if p.misc then blocks := blocks ++ [(.misci, .inport 2)]
  if L > 0 then
    let mut prev := 1
    for s in List.range L do
      let rep := if s = 0 then p.rps.floor.toUInt64.toNat else p.rps.ceil.toUInt64.toNat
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

/-! ### `bit_reverse` (`bit_reverse_init.m`) -/

inductive BRev | inp | out | concat | bit (i : ℕ)
  deriving DecidableEq, Repr

def bitReverse (n : ℤ) : Except String (Netlist BRev) := do
  let mut blocks : List (BRev × Prim) := [(.inp, .inport 1), (.out, .outport 1)]
  let mut wires : List (Wire BRev) := []
  if n ≤ 1 then
    wires := [⟨.inp, 1, .out, 1⟩]
  else
    let N := n.toNat
    blocks := blocks ++ [(.concat, .concat N)]
    for i in List.range N do
      blocks := blocks ++ [(.bit i, .sliceL 1 i false)]
      wires := wires ++ [⟨.inp, 1, .bit i, 1⟩, ⟨.bit i, 1, .concat, i + 1⟩]
    wires := wires ++ [⟨.concat, 1, .out, 1⟩]
  let name : BRev → String
    | .inp => "in" | .out => "out" | .concat => "concat" | .bit i => s!"bit{i}"
  return (Netlist.mk blocks wires name).clean

/-! ### `ri_to_c` (static library contents) -/

inductive RC | re | im | forceRe | forceIm | concat | c
  deriving DecidableEq, Repr

def riToC : Netlist RC where
  blocks := [(.re, .inport 1), (.im, .inport 2), (.forceRe, .reinterpret .unsigned 0),
    (.forceIm, .reinterpret .unsigned 0), (.concat, .concat 2), (.c, .outport 1)]
  wires := [⟨.re, 1, .forceRe, 1⟩, ⟨.im, 1, .forceIm, 1⟩, ⟨.forceRe, 1, .concat, 1⟩,
    ⟨.forceIm, 1, .concat, 2⟩, ⟨.concat, 1, .c, 1⟩]
  name
    | .re => "re" | .im => "im" | .forceRe => "force_re" | .forceIm => "force_im"
    | .concat => "concat" | .c => "c"

end Casper.Blocks
