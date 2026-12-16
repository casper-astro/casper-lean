/-
  Bus arithmetic blocks from `casper_library_bus`, as their init scripts draw them:
  `bus_addsub`, `bus_scale`, `bus_mux`, `bus_relational`. Each splits its bus inputs with
  `bus_expand`, applies one Xilinx primitive per field, and rejoins with `bus_create`.

  Only the fixed-point, non-pipelined, synchronous paths are transcribed (`floating_point`,
  `pipeline_en` and `async`/`en` raise "not modelled").
-/
import CasperLean.Blocks.Bus
import CasperLean.Blocks.BusConvert

namespace Casper.Blocks

open Casper.Fixed Casper.HW

/-- MATLAB `num2str` of an integer row vector: each entry right-aligned in a field two wider
than the longest, then leading blanks trimmed (`num2str([8 8]) = '8  8'`). -/
def num2strVec (l : List ℤ) : String :=
  let w := (l.map (toString · |>.length)).foldl max 0 + 2
  let s := String.join (l.map fun x =>
    let t := toString x
    String.ofList (List.replicate (w - t.length) ' ') ++ t)
  String.ofList (s.toList.dropWhile (· = ' '))

/-- A `bus_expand` in "divisions of arbitrary size" mode, as these scripts draw it. -/
def debusPrim (ws bps tys : List ℤ) (fmt : List ℤ → String) (fmtW : List ℤ → String := fmt) : Prim :=
  .lib "casper_library_flow_control/bus_expand"
    [("mode", "divisions of arbitrary size"), ("outputWidth", fmtW ws),
     ("outputBinaryPt", fmt bps), ("outputArithmeticType", fmt tys)] 1 ws.length
    (Netlist.sem 64 (busExpand ⟨false, 0, ws, bps, tys⟩))

def bussifyPrim (n : ℕ) : Prim :=
  .lib "casper_library_flow_control/bus_create" [("inputNum", toString n)] n 1
    (Netlist.sem 64 (busCreate n))

/-- `'[' num2str(v) ']'`. -/
def bracketNum (l : List ℤ) : String := "[" ++ num2strVec l ++ "]"

/-! ### `bus_addsub` -/

structure BusAddsubP where
  opmode : List ℤ
  nBitsA : List ℤ
  binPtA : List ℤ
  typeA : List ℤ
  nBitsB : List ℤ
  binPtB : List ℤ
  typeB : List ℤ
  nBitsOut : List ℤ
  binPtOut : List ℤ
  typeOut : List ℤ
  overflow : List ℤ
  quantization : List ℤ
  latency : ℕ
  misc : Bool
  cmplx : Bool
  async : Bool := false
  floatingPoint : Bool := false
  pipelineEn : Bool := false

inductive BA | a | b | misci | aDebus | bDebus | addsub (i : ℕ) | dmisc | bussify | dout | misco
  deriving DecidableEq, Repr

def busAddsub (p : BusAddsubP) : Except String (Netlist BA) := do
  if p.floatingPoint ∨ p.pipelineEn ∨ p.async then throw "floating point/pipeline/async: not modelled"
  if p.nBitsA = [0] ∨ p.nBitsB = [0] then throw "zero width: block emptied (not modelled)"
  let la := [p.nBitsA.length, p.binPtA.length, p.typeA.length]
  let lb := [p.nBitsB.length, p.binPtB.length, p.typeB.length]
  let lo := [p.nBitsOut.length, p.binPtOut.length, p.typeOut.length, p.opmode.length,
    p.quantization.length, p.overflow.length]
  let comps := (la ++ lb ++ lo).eraseDups.mergeSort (· ≤ ·)
  -- the script `return`s here, after `delete_lines` and before `clean_blocks`
  if comps.length > 2 ∨ (comps.length = 2 ∧ comps.head? ≠ some 1) then
    throw "conflicting component numbers: init returns early, leaving the block unwired"
  let compa := la.foldl max 0
  let compb := lb.foldl max 0
  let compo := lo.foldl max 0
  let comp := max compa compb
  if compo > comp then throw "more output components than inputs: init returns early, leaving the block unwired"
  let dupIf (x : List ℤ) := if p.cmplx then dup x else x
  let ex (x : List ℤ) (c : ℕ) : Except String (List ℤ) := do pure (dupIf (← repTo x c))
  let nba ← ex p.nBitsA compa
  let bpa ← ex p.binPtA compa
  let tya ← ex p.typeA compa
  let nbb ← ex p.nBitsB compb
  let bpb ← ex p.binPtB compb
  let tyb ← ex p.typeB compb
  let nbo ← ex p.nBitsOut comp
  let bpo ← ex p.binPtOut comp
  let tyo ← ex p.typeOut comp
  let ovf ← ex p.overflow comp
  let opm ← ex p.opmode comp
  -- `quantization = repmat(quantization, 1, comp/leno)`: scaled by the length of `overflow`
  let qnt ← do
    let leno := p.overflow.length
    if leno = 0 ∨ comp % leno ≠ 0 then throw "Replication factors must be integers"
    let r := (List.replicate (comp / leno) p.quantization).flatten
    if p.cmplx then
      if r.length ≠ comp then throw "Number of elements must not change (reshape of quantization)"
      pure (dup r)
    else pure r
  let ca := if p.cmplx then 2 * compa else compa
  let cb := if p.cmplx then 2 * compb else compb
  let c := if p.cmplx then 2 * comp else comp
  if c % ca ≠ 0 ∨ c % cb ≠ 0 then throw "Replication factors must be integers"
  let mut blocks : List (BA × Prim) := [(.a, .inport 1), (.b, .inport 2)]
  if p.misc then blocks := blocks ++ [(.misci, .inport 3)]
  blocks := blocks ++ [(.aDebus, debusPrim nba bpa tya bracketNum),
    (.bDebus, debusPrim nbb bpb tyb bracketNum)]
  let mut wires : List (Wire BA) := [⟨.a, 1, .aDebus, 1⟩, ⟨.b, 1, .bDebus, 1⟩]
  let mut arith : Option Arith := none
  let mut quant : Option Quant := none
  let mut oflow : Option Ovf := none
  let mut sub : Option Bool := none
  for i in List.range c do
    if i ≥ qnt.length then throw "Index exceeds the number of array elements (quantization)"
    match tyo.getD i 0 with
    | 0 => arith := some .unsigned | 1 => arith := some .signed | _ => pure ()
    match qnt.getD i 0 with
    | 0 => quant := some .truncate | 1 => quant := some .roundInf | _ => pure ()
    match ovf.getD i 0 with
    | 0 => oflow := some .wrap | 1 => oflow := some .saturate
    | 2 => throw "Flag as error: not modelled" | _ => pure ()
    match opm.getD i 0 with
    | 0 => sub := some false | 1 => sub := some true | _ => pure ()
    let some a := arith | throw "Unrecognized function or variable 'arith_type'"
    let some q := quant | throw "Unrecognized function or variable 'quant'"
    let some o := oflow | throw "Unrecognized function or variable 'of'"
    let some s := sub | throw "Unrecognized function or variable 'm'"
    blocks := blocks ++ [(.addsub (i + 1),
      .addSub s a (nbo.getD i 0).toNat (bpo.getD i 0) q o p.latency)]
    wires := wires ++ [⟨.aDebus, i % ca + 1, .addsub (i + 1), 1⟩,
      ⟨.bDebus, i % cb + 1, .addsub (i + 1), 2⟩]
  if p.misc then
    blocks := blocks ++ [(.dmisc, .delay p.latency false)]
    wires := wires ++ [⟨.misci, 1, .dmisc, 1⟩]
  blocks := blocks ++ [(.bussify, bussifyPrim c), (.dout, .outport 1)]
  wires := wires ++ (List.range c).map (fun i => ⟨.addsub (i + 1), 1, .bussify, i + 1⟩) ++
    [⟨.bussify, 1, .dout, 1⟩]
  if p.misc then
    blocks := blocks ++ [(.misco, .outport 2)]
    wires := wires ++ [⟨.dmisc, 1, .misco, 1⟩]
  let name : BA → String
    | .a => "a" | .b => "b" | .misci => "misci" | .aDebus => "a_debus" | .bDebus => "b_debus"
    | .addsub i => s!"addsub{i}" | .dmisc => "dmisc" | .bussify => "op_bussify" | .dout => "dout"
    | .misco => "misco"
  return (Netlist.mk blocks wires name).clean

/-! ### `bus_scale` -/

structure BusScaleP where
  nBitsIn : List ℤ
  binPtIn : List ℤ
  typeIn : List ℤ
  scaleFactor : List ℤ
  cmplx : Bool
  misc : Bool

inductive BS | din | misci | debus | scale (i : ℕ) | bussify | dout | misco
  deriving DecidableEq, Repr

def busScale (p : BusScaleP) : Except String (Netlist BS) := do
  if p.nBitsIn.isEmpty then throw "empty n_bits_in: block emptied (not modelled)"
  let comp ← compCount [p.nBitsIn.length, p.binPtIn.length, p.typeIn.length,
    p.scaleFactor.length] "input"
  let ex (x : List ℤ) : Except String (List ℤ) := do
    let r ← repTo x comp
    pure (if p.cmplx then dup r else r)
  let nb ← ex p.nBitsIn
  let bp ← ex p.binPtIn
  let ty ← ex p.typeIn
  let sf ← ex p.scaleFactor
  let n := nb.length
  let mut blocks : List (BS × Prim) := [(.din, .inport 1)]
  if p.misc then blocks := blocks ++ [(.misci, .inport 2)]
  blocks := blocks ++ [(.debus, debusPrim nb bp ty mat2str)]
  let mut wires : List (Wire BS) := [⟨.din, 1, .debus, 1⟩]
  for i in List.range n do
    blocks := blocks ++ [(.scale (i + 1), .scale (sf.getD i 0))]
    wires := wires ++ [⟨.debus, i + 1, .scale (i + 1), 1⟩]
  blocks := blocks ++ [(.bussify, bussifyPrim n), (.dout, .outport 1)]
  wires := wires ++ (List.range n).map (fun i => ⟨.scale (i + 1), 1, .bussify, i + 1⟩) ++
    [⟨.bussify, 1, .dout, 1⟩]
  if p.misc then
    blocks := blocks ++ [(.misco, .outport 2)]
    wires := wires ++ [⟨.misci, 1, .misco, 1⟩]
  let name : BS → String
    | .din => "din" | .misci => "misci" | .debus => "debus" | .scale i => s!"scale{i}"
    | .bussify => "bussify" | .dout => "dout" | .misco => "misco"
  return (Netlist.mk blocks wires name).clean

/-! ### `bus_mux` -/

structure BusMuxP where
  nInputs : ℕ
  nBits : List ℤ
  cmplx : Bool
  misc : Bool
  latency : ℕ

inductive BM | sel | d (n : ℕ) | misci | selExpand | expand (n : ℕ) | mux (n : ℕ) | dmisc
  | bussify | out | misco
  deriving DecidableEq, Repr

/-- `ceil(log2(n))` for `n ≥ 1`. -/
def clog2 (n : ℕ) : ℕ := Nat.log2 (2 * n - 1)

def busMux (p : BusMuxP) : Except String (Netlist BM) := do
  if p.nInputs = 0 then throw "n_inputs 0: block emptied (not modelled)"
  let len := p.nBits.length
  let nb := if p.cmplx then p.nBits.map (2 * ·) else p.nBits
  let nMuxes := if p.nInputs = 1 then 1 else len
  let inputs := if p.nInputs = 1 then len else p.nInputs
  let zeros := List.replicate len (0 : ℤ)
  let selW := clog2 inputs
  let mut blocks : List (BM × Prim) := [(.sel, .inport 1)]
  for n in List.range p.nInputs do blocks := blocks ++ [(.d n, .inport (n + 2))]
  if p.misc then blocks := blocks ++ [(.misci, .inport (p.nInputs + 2))]
  blocks := blocks ++ [(.selExpand, .lib "casper_library_flow_control/bus_expand"
    [("mode", "divisions of equal size"), ("outputNum", toString nMuxes),
     ("outputWidth", toString selW), ("outputBinaryPt", "0"), ("outputArithmeticType", "0")]
    1 nMuxes (Netlist.sem 64 (busExpand ⟨true, nMuxes, [selW], [0], [0]⟩)))]
  let mut wires : List (Wire BM) := [⟨.sel, 1, .selExpand, 1⟩]
  for n in List.range p.nInputs do
    blocks := blocks ++ [(.expand n, debusPrim nb zeros zeros bracketNum mat2str)]
    wires := wires ++ [⟨.d n, 1, .expand n, 1⟩]
  for n in List.range nMuxes do
    blocks := blocks ++ [(.mux n, .mux inputs p.latency)]
    wires := wires ++ [⟨.selExpand, n + 1, .mux n, 1⟩]
    if p.nInputs = 1 then
      wires := wires ++ (List.range len).map fun i => ⟨.expand 0, i + 1, .mux 0, i + 2⟩
    else
      wires := wires ++ (List.range p.nInputs).map fun k => ⟨.expand k, n + 1, .mux n, k + 2⟩
  if p.misc then
    blocks := blocks ++ [(.dmisc, .delay p.latency true)]
    wires := wires ++ [⟨.misci, 1, .dmisc, 1⟩]
  blocks := blocks ++ [(.bussify, bussifyPrim nMuxes), (.out, .outport 1)]
  wires := wires ++ (List.range nMuxes).map (fun n => ⟨.mux n, 1, .bussify, n + 1⟩) ++
    [⟨.bussify, 1, .out, 1⟩]
  if p.misc then
    blocks := blocks ++ [(.misco, .outport 2)]
    wires := wires ++ [⟨.dmisc, 1, .misco, 1⟩]
  let name : BM → String
    | .sel => "sel" | .d n => s!"d{n}" | .misci => "misci" | .selExpand => "sel_expand"
    | .expand n => s!"expand{n}" | .mux n => s!"mux{n}" | .dmisc => "dmisc"
    | .bussify => "d_bussify" | .out => "out" | .misco => "misco"
  return (Netlist.mk blocks wires name).clean

/-! ### `bus_relational` -/

structure BusRelationalP where
  nBitsA : List ℤ
  binPtA : List ℤ
  typeA : List ℤ
  nBitsB : List ℤ
  binPtB : List ℤ
  typeB : List ℤ
  mode : String
  latency : ℕ
  misc : Bool
  en : Bool := false

inductive BRl | a | b | misci | aDebus | bDebus | rel (i : ℕ) | dmisc | bussify | out | misco
  deriving DecidableEq, Repr

def busRelational (p : BusRelationalP) : Except String (Netlist BRl) := do
  if p.en then throw "en: not modelled"
  if p.nBitsA.any (· ≤ 0) ∨ p.nBitsB.any (· ≤ 0) then throw "zero width: block emptied (not modelled)"
  let la := [p.nBitsA.length, p.binPtA.length, p.typeA.length]
  let lb := [p.nBitsB.length, p.binPtB.length, p.typeB.length]
  let comps := (la ++ lb).eraseDups.mergeSort (· ≤ ·)
  if comps.length > 2 ∨ (comps.length = 2 ∧ comps.head? ≠ some 1) then
    throw "conflicting component numbers: init returns early, leaving the block unwired"
  let compa := la.foldl max 0
  let compb := lb.foldl max 0
  let comp := max compa compb
  if comp % compa ≠ 0 ∨ comp % compb ≠ 0 then throw "Replication factors must be integers"
  let nba ← repTo p.nBitsA compa
  let bpa ← repTo p.binPtA compa
  let tya ← repTo p.typeA compa
  let nbb ← repTo p.nBitsB compb
  let bpb ← repTo p.binPtB compb
  let tyb ← repTo p.typeB compb
  let mut blocks : List (BRl × Prim) := [(.a, .inport 1), (.b, .inport 2)]
  if p.misc then blocks := blocks ++ [(.misci, .inport 3)]
  blocks := blocks ++ [(.aDebus, debusPrim nba bpa tya bracketNum),
    (.bDebus, debusPrim nbb bpb tyb bracketNum)]
  let mut wires : List (Wire BRl) := [⟨.a, 1, .aDebus, 1⟩, ⟨.b, 1, .bDebus, 1⟩]
  for i in List.range comp do
    blocks := blocks ++ [(.rel (i + 1), .relational p.mode p.latency)]
    wires := wires ++ [⟨.aDebus, i % compa + 1, .rel (i + 1), 1⟩,
      ⟨.bDebus, i % compb + 1, .rel (i + 1), 2⟩]
  if p.misc then
    blocks := blocks ++ [(.dmisc, .delay p.latency true)]
    wires := wires ++ [⟨.misci, 1, .dmisc, 1⟩]
  blocks := blocks ++ [(.bussify, bussifyPrim comp), (.out, .outport 1)]
  wires := wires ++ (List.range comp).map (fun i => ⟨.rel (i + 1), 1, .bussify, i + 1⟩) ++
    [⟨.bussify, 1, .out, 1⟩]
  if p.misc then
    blocks := blocks ++ [(.misco, .outport 2)]
    wires := wires ++ [⟨.dmisc, 1, .misco, 1⟩]
  let name : BRl → String
    | .a => "a" | .b => "b" | .misci => "misci" | .aDebus => "a_debus" | .bDebus => "b_debus"
    | .rel i => s!"relational{i}" | .dmisc => "dmisc" | .bussify => "bussify"
    | .out => p.mode | .misco => "misco"
  return (Netlist.mk blocks wires name).clean

end Casper.Blocks
