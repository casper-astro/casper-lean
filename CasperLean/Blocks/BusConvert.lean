/-
  `casper_library_bus/bus_convert` (`bus_convert_init.m`): split a bus, convert each field,
  rejoin. With `of = on` each field goes through `convert_of` (so it inherits F4) and the
  overflow flags are bussed onto a second output; otherwise each field is a Xilinx `Convert`
  (`USE_XILINX = 1`, so the `casper_library_misc/convert` branch is dead code).

  Every converter is drawn `Signed`: `type_out` is validated but never used.
-/
import CasperLean.Blocks.Bus
import CasperLean.Blocks.Convert

namespace Casper.Blocks

open Casper.Fixed Casper.HW Casper.Convert

structure BusConvertP where
  nBitsIn : List ℤ
  binPtIn : List ℤ
  typeIn : List ℤ
  cmplx : Bool
  nBitsOut : List ℤ
  binPtOut : List ℤ
  typeOut : List ℤ
  overflow : List ℤ
  quantization : List ℤ
  latency : ℕ
  misc : Bool
  of : Bool

inductive BV | din | misci | debus | conv (i : ℕ) | dmisc | bussify | ofBussify | dout | overflow
  | misco
  deriving DecidableEq, Repr

/-- `repmat(x, 1, n / length(x))`; MATLAB errors when the factor is not an integer. -/
def repTo (x : List ℤ) (n : ℕ) : Except String (List ℤ) :=
  if x.length = 0 ∨ n % x.length ≠ 0 then throw "Replication factors must be integers"
  else pure ((List.replicate (n / x.length) x).flatten)

/-- `reshape([x; x], 1, 2n)`: each entry twice. -/
def dup (x : List ℤ) : List ℤ := x.flatMap fun v => [v, v]

/-- The component count rule: lengths may differ only as 1 vs n. -/
def compCount (ls : List ℕ) (what : String) : Except String ℕ := do
  let u := ls.eraseDups.mergeSort (· ≤ ·)
  if u.length > 2 ∨ (u.length = 2 ∧ u.head? ≠ some 1) then
    throw s!"conflicting component number for {what} bus"
  pure (u.getLast?.getD 0)

/-- Per-field parameters after the script's `repmat` and complex expansion, in the order
`n_bits_in, bin_pt_in, type_in, n_bits_out, bin_pt_out, type_out, overflow, quantization`. -/
def BusConvertP.expand (p : BusConvertP) : Except String (List (List ℤ)) := do
  if p.nBitsIn.isEmpty then throw "empty n_bits_in: block emptied (not modelled)"
  let comp ← compCount [p.nBitsIn.length, p.binPtIn.length, p.typeIn.length] "input"
  let _ ← compCount [p.nBitsOut.length, p.binPtOut.length, p.typeOut.length,
    p.quantization.length, p.overflow.length] "output"
  [p.nBitsIn, p.binPtIn, p.typeIn, p.nBitsOut, p.binPtOut, p.typeOut, p.overflow,
      p.quantization].mapM fun x => do
    let r ← repTo x comp
    pure (if p.cmplx then dup r else r)

def busConvert (p : BusConvertP) : Except String (Netlist BV) := do
  let [nbi, bpi, tyi, nbo, bpo, tyo, ovf, qnt] ← p.expand | throw "unreachable"
  let n := nbi.length
  let mut blocks : List (BV × Prim) := [(.din, .inport 1)]
  if p.misc then blocks := blocks ++ [(.misci, .inport 2)]
  blocks := blocks ++ [(.debus, .lib "casper_library_flow_control/bus_expand"
      [("mode", "divisions of arbitrary size"), ("outputWidth", mat2str nbi),
       ("outputBinaryPt", mat2str bpi), ("outputArithmeticType", mat2str tyi)] 1 n
      (Netlist.sem 64 (busExpand ⟨false, 0, nbi, bpi, tyi⟩)))]
  let mut wires : List (Wire BV) := [⟨.din, 1, .debus, 1⟩]
  -- `quant` keeps its value from the previous field for a code outside 0..2
  let mut quant : Option Quant := none
  for i in List.range n do
    let t := tyo.getD i 0
    if t ≠ 0 ∧ t ≠ 1 then throw "bus_convert_init: unknown arithmetic type"
    match qnt.getD i 0 with
    | 0 => quant := some .truncate
    | 1 => quant := some .roundInf
    | 2 => quant := some .roundEven
    | _ => pure ()
    let some q := quant | throw "Unrecognized function or variable 'quant'"
    let o ← match ovf.getD i 0 with
      | 0 => pure Ovf.wrap | 1 => pure Ovf.saturate
      | 2 => throw "Flag as error: not modelled"
      | _ => throw "Unrecognized function or variable 'oflow'"
    let bi := nbi.getD i 0
    let pi := bpi.getD i 0
    let bo := nbo.getD i 0
    let po := bpo.getD i 0
    let conv : Prim :=
      if p.of then
        .lib "casper_library_misc/convert_of"
          [("bit_width_i", toString bi), ("binary_point_i", toString pi),
           ("bit_width_o", toString bo), ("binary_point_o", toString po),
           ("csp_latency", toString p.latency), ("overflow", ovfStr o), ("quantization",
             -- the `convert_of` popup spells this option in lower case
             if q = .roundEven then "Round  (unbiased: even values)" else quantStr q)]
          1 2 (Netlist.sem 64 (convertOfNl ⟨bi, pi, bo, po, q, o, p.latency⟩))
      else .xconvert .signed bo.toNat po q o p.latency
    blocks := blocks ++ [(.conv (i + 1), conv)]
    wires := wires ++ [⟨.debus, i + 1, .conv (i + 1), 1⟩]
  if p.misc then
    blocks := blocks ++ [(.dmisc, .delay p.latency true)]
    wires := wires ++ [⟨.misci, 1, .dmisc, 1⟩]
  blocks := blocks ++ [(.bussify, .lib "casper_library_flow_control/bus_create"
    [("inputNum", toString n)] n 1 (Netlist.sem 64 (busCreate n)))]
  wires := wires ++ (List.range n).map fun i => ⟨.conv (i + 1), 1, .bussify, i + 1⟩
  if p.of then
    blocks := blocks ++ [(.ofBussify, .lib "casper_library_flow_control/bus_create"
      [("inputNum", toString n)] n 1 (Netlist.sem 64 (busCreate n)))]
    wires := wires ++ (List.range n).map fun i => ⟨.conv (i + 1), 2, .ofBussify, i + 1⟩
  blocks := blocks ++ [(.dout, .outport 1)]
  wires := wires ++ [⟨.bussify, 1, .dout, 1⟩]
  let mut port := 1
  if p.of then
    blocks := blocks ++ [(.overflow, .outport 2)]
    wires := wires ++ [⟨.ofBussify, 1, .overflow, 1⟩]
    port := 2
  if p.misc then
    blocks := blocks ++ [(.misco, .outport (port + 1))]
    wires := wires ++ [⟨.dmisc, 1, .misco, 1⟩]
  let name : BV → String
    | .din => "din" | .misci => "misci" | .debus => "debus" | .conv i => s!"conv{i}"
    | .dmisc => "dmisc" | .bussify => "bussify" | .ofBussify => "of_bussify" | .dout => "dout"
    | .overflow => "overflow" | .misco => "misco"
  return (Netlist.mk blocks wires name).clean

end Casper.Blocks
