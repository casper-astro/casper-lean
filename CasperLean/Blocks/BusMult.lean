/-
  `casper_library_bus/bus_mult` (`bus_mult_init.m`) and `casper_library_bus/bus_negate`
  (`bus_negate_init.m`), transcribed from their init scripts.

  `bus_mult`: `a*b` lane by lane. Each input bus is replicated (`bus_replicate`, for fan-out
  control), split with `bus_expand`, multiplied field by field with a user-precision `Mult` (or a
  `cmult` when both inputs are complex), and rejoined with `bus_create`. Only the fixed-point
  path is transcribed (`floating_point` raises "not modelled").

  `bus_negate`: `-din` lane by lane, with a user-precision `Negate` per field.
-/
import CasperLean.Blocks.BusArith
import CasperLean.Blocks.Cmult

namespace Casper.Blocks

open Casper.Fixed Casper.HW

/-! ### `bus_mult` -/

structure BusMultP where
  nBitsA : List ℤ
  binPtA : List ℤ
  typeA : List ℤ
  cmplxA : Bool
  nBitsB : List ℤ
  binPtB : List ℤ
  typeB : List ℤ
  cmplxB : Bool
  nBitsOut : List ℤ
  binPtOut : List ℤ
  typeOut : List ℤ
  overflow : List ℤ
  quantization : List ℤ
  misc : Bool := true
  multLatency : ℕ := 3
  addLatency : ℕ := 1
  convLatency : ℕ := 1
  maxFanout : ℤ := 2
  fanLatency : ℤ := 0
  multiplierImplementation : String := "behavioral HDL"
  floatingPoint : Bool := false
  pipelineCmultEn : Bool := false
  pipelineLatency : ℕ := 2

inductive BMu | a | b | misci | repa | repb | aDebus | bDebus | mult (i : ℕ) | dmisc | bussify
  | out | misco
  deriving DecidableEq, Repr

/-- `ceil(x / y)` for positive naturals. -/
def cdiv (x y : ℕ) : ℕ := (x + y - 1) / y

/-- The `if` on a vector condition `n_bits_a == 0 | n_bits_b == 0`: true when every element is
(MATLAB broadcasts a scalar; other length mismatches are an error). -/
def allZeroOr (a b : List ℤ) : Except String Bool := do
  if a.length ≠ b.length ∧ a.length ≠ 1 ∧ b.length ≠ 1 then
    throw "Arrays have incompatible sizes for this operation"
  let n := max a.length b.length
  let at_ (l : List ℤ) (i : ℕ) : ℤ := if l.length = 1 then l.getD 0 0 else l.getD i 0
  pure ((List.range n).all fun i => at_ a i = 0 ∨ at_ b i = 0)

def busMult (p : BusMultP) : Except String (Netlist BMu) := do
  let name : BMu → String
    | .a => "a" | .b => "b" | .misci => "misci" | .repa => "repa" | .repb => "repb"
    | .aDebus => "a_debus" | .bDebus => "b_debus" | .mult i => s!"mult{i}" | .dmisc => "dmisc"
    | .bussify => "a*b_bussify" | .out => "a*b" | .misco => "misco"
  if p.floatingPoint then throw "floating point: not modelled"
  -- `if ((n_bits_a == 0 | n_bits_b == 0) & ~floating_point)`: nothing is drawn
  if ← allZeroOr p.nBitsA p.nBitsB then return Netlist.mk [] [] name
  if p.maxFanout < 1 then throw "Maximum fanout must be 1 or greater"
  let both := p.cmplxA ∧ p.cmplxB
  let dupLatency : ℤ := if both then p.fanLatency - 1 else p.fanLatency
  let maxFanout : ℤ := if both then p.maxFanout * 2 else p.maxFanout
  -- component counts
  let la := [p.nBitsA.length, p.binPtA.length, p.typeA.length]
  let lb := [p.nBitsB.length, p.binPtB.length, p.typeB.length]
  let lo := [p.nBitsOut.length, p.binPtOut.length, p.typeOut.length, p.quantization.length,
    p.overflow.length]
  let compa0 ← compCount la "a"
  let compb0 ← compCount lb "b"
  let _ ← compCount lo "output"
  let comp := max compa0 compb0
  -- autocomplete
  let mut compa := compa0
  let mut nba ← repTo p.nBitsA compa0
  let mut bpa ← repTo p.binPtA compa0
  let mut tya ← repTo p.typeA compa0
  if p.cmplxA ∧ ¬ p.cmplxB then
    compa := compa * 2
    nba := dup nba
    bpa := dup bpa
    tya := dup tya
  let mut compb := compb0
  let mut nbb ← repTo p.nBitsB compb0
  let mut bpb ← repTo p.binPtB compb0
  let mut tyb ← repTo p.typeB compb0
  if p.cmplxB ∧ ¬ p.cmplxA then
    compb := compb * 2
    nbb := dup nbb
    bpb := dup bpb
    tyb := dup tyb
  let mut compo := comp
  let mut nbo ← repTo p.nBitsOut comp
  let mut bpo ← repTo p.binPtOut comp
  let mut tyo ← repTo p.typeOut comp
  let mut ovf ← repTo p.overflow comp
  let mut qnt ← repTo p.quantization comp
  if p.cmplxA ≠ p.cmplxB then
    compo := comp * 2
    nbo := dup nbo
    bpo := dup bpo
    tyo := dup tyo
    ovf := dup ovf
    qnt := dup qnt
  -- fanout control
  let evenFan : ℕ := max 1 ((maxFanout / 2) * 2).toNat
  let maxFanouta := if p.cmplxA then evenFan else maxFanout.toNat
  let maxFanoutb := if p.cmplxB then evenFan else maxFanout.toNat
  -- `ceil(fa / max_fanout)` with `fa = compo / compa` (a real)
  let dupa := cdiv compo (compa * maxFanouta)
  let dupb := cdiv compo (compb * maxFanoutb)
  compa := compa * dupa
  nba := (List.replicate dupa nba).flatten
  bpa := (List.replicate dupa bpa).flatten
  tya := (List.replicate dupa tya).flatten
  compb := compb * dupb
  nbb := (List.replicate dupb nbb).flatten
  bpb := (List.replicate dupb bpb).flatten
  tyb := (List.replicate dupb tyb).flatten
  -- connection vectors (1-based ports of the debus blocks)
  let srcVec (c : ℕ) (spread : Bool) : List ℕ :=
    let r := cdiv compo c
    if spread then (List.range c).flatMap fun i => List.replicate r (i + 1)
    else (List.replicate r ((List.range c).map (· + 1))).flatten
  let aSrc := srcVec compa (p.cmplxB ∧ ¬ p.cmplxA)
  let bSrc := srcVec compb (p.cmplxA ∧ ¬ p.cmplxB)
  -- blocks
  let mut blocks : List (BMu × Prim) := [(.a, .inport 1), (.b, .inport 2)]
  if p.misc then blocks := blocks ++ [(.misci, .inport 3)]
  let repLat := (max 0 dupLatency).toNat
  let rep (d : ℕ) : Prim := .lib "casper_library_bus/bus_replicate"
    [("replication", toString d), ("csp_latency", toString repLat), ("misc", "off")] 1 1
    (Netlist.sem 64 (busReplicate ⟨d, repLat, false, false⟩))
  blocks := blocks ++ [(.repa, rep dupa), (.repb, rep dupb)]
  let mut wires : List (Wire BMu) := [⟨.a, 1, .repa, 1⟩, ⟨.b, 1, .repb, 1⟩]
  let debus (nb bp ty : List ℤ) : Prim :=
    if both then debusPrim (nb.map (2 * ·)) (bp.map (0 * ·)) (ty.map (0 * ·)) mat2str
    else debusPrim nb bp ty mat2str
  blocks := blocks ++ [(.aDebus, debus nba bpa tya), (.bDebus, debus nbb bpb tyb)]
  wires := wires ++ [⟨.repa, 1, .aDebus, 1⟩, ⟨.repb, 1, .bDebus, 1⟩]
  -- multiplication
  let (beh, emb) ← match p.multiplierImplementation with
    | "behavioral HDL" => pure (true, false)
    | "embedded multiplier core" => pure (false, true)
    | "standard core" => pure (false, false)
    | _ => throw "Unrecognized function or variable 'use_embedded'"
  let mut arith : Option Arith := none
  let mut quant : Option Quant := none
  let mut oflow : Option Ovf := none
  for i in List.range compo do
    match tyo.getD i 0 with
    | 0 => arith := some .unsigned | 1 => arith := some .signed
    | _ => throw "bus_mult_init: unknown arithmetic type"
    match qnt.getD i 0 with
    | 0 => quant := some .truncate | 1 => quant := some .roundInf | 2 => quant := some .roundEven
    | _ => pure ()
    match ovf.getD i 0 with
    | 0 => oflow := some .wrap | 1 => oflow := some .saturate
    | 2 => throw "Flag as error: not modelled" | _ => pure ()
    let some a := arith | throw "Unrecognized function or variable 'arith_type'"
    let some q := quant | throw "Unrecognized function or variable 'quant'"
    let some o := oflow | throw "Unrecognized function or variable 'of'"
    let ai := aSrc.getD i 1
    let bi := bSrc.getD i 1
    let nbOut := (nbo.getD i 0)
    let bpOut := bpo.getD i 0
    if both then
      let inLat : ℕ := if dupLatency ≥ 0 then 1 else 0
      let cp : CmultP := {
        nBitsA := nba.getD (ai - 1) 0
        binPtA := bpa.getD (ai - 1) 0
        nBitsB := nbb.getD (bi - 1) 0
        binPtB := bpb.getD (bi - 1) 0
        nBitsAb := nbOut
        binPtAb := bpOut
        quantization := q
        overflow := o
        multLatency := p.multLatency
        addLatency := p.addLatency
        convLatency := p.convLatency
        inLatency := inLat
        conjugated := false
        multiplierImplementation := p.multiplierImplementation }
      blocks := blocks ++ [(.mult (i + 1), .lib "casper_library_multipliers/cmult"
        [("n_bits_a", toString cp.nBitsA), ("bin_pt_a", toString cp.binPtA),
         ("n_bits_b", toString cp.nBitsB), ("bin_pt_b", toString cp.binPtB),
         ("n_bits_ab", toString nbOut), ("bin_pt_ab", toString bpOut),
         ("quantization", quantStr q), ("overflow", ovfStr o), ("conjugated", "off"),
         ("multiplier_implementation", p.multiplierImplementation),
         ("in_latency", toString inLat), ("mult_latency", toString p.multLatency),
         ("add_latency", toString p.addLatency), ("conv_latency", toString p.convLatency)]
        2 1 (Netlist.sem 64 (cmult cp)))]
    else
      -- the Xilinx `Mult` offers only Truncate and Round (+/- Inf): quantization 2 fails here
      if q = .roundEven then
        throw "Invalid setting in Xilinx Multiplier Block block (mask) for parameter 'quantization'"
      blocks := blocks ++ [(.mult (i + 1),
        .multUser a nbOut.toNat bpOut q o p.multLatency beh emb)]
    wires := wires ++ [⟨.aDebus, ai, .mult (i + 1), 1⟩, ⟨.bDebus, bi, .mult (i + 1), 2⟩]
  if p.misc then
    let lat : ℤ := if both then p.multLatency + p.addLatency + p.convLatency + p.fanLatency
      else p.multLatency + p.fanLatency
    blocks := blocks ++ [(.dmisc, .delay lat.toNat true)]
    wires := wires ++ [⟨.misci, 1, .dmisc, 1⟩]
  blocks := blocks ++ [(.bussify, bussifyPrim compo), (.out, .outport 1)]
  wires := wires ++ (List.range compo).map (fun i => ⟨.mult (i + 1), 1, .bussify, i + 1⟩) ++
    [⟨.bussify, 1, .out, 1⟩]
  if p.misc then
    blocks := blocks ++ [(.misco, .outport 2)]
    wires := wires ++ [⟨.dmisc, 1, .misco, 1⟩]
  return (Netlist.mk blocks wires name).clean

/-! ### `bus_negate` -/

structure BusNegateP where
  nBitsIn : List ℤ
  binPtIn : List ℤ
  cmplx : Bool
  overflow : List ℤ
  misc : Bool
  latency : ℕ
  floatingPoint : Bool := false

inductive BN | din | misci | debus | neg (i : ℕ) | dmisc | bussify | dout | misco
  deriving DecidableEq, Repr

def busNegate (p : BusNegateP) : Except String (Netlist BN) := do
  let name : BN → String
    | .din => "din" | .misci => "misci" | .debus => "debus" | .neg i => s!"neg{i}"
    | .dmisc => "dmisc" | .bussify => "bussify" | .dout => "dout" | .misco => "misco"
  if p.floatingPoint then throw "floating point: not modelled"
  -- `if n_bits_in == 0`: true when every entry is 0; nothing is drawn
  if p.nBitsIn.all (· = 0) then return Netlist.mk [] [] name
  let compi0 ← compCount [p.nBitsIn.length, p.binPtIn.length] "input"
  let comp := compi0
  let mut compi := compi0
  let mut nb ← repTo p.nBitsIn compi0
  let mut bp ← repTo p.binPtIn compi0
  if p.cmplx then
    compi := compi * 2
    nb := dup nb
    bp := dup bp
  let mut compo := comp
  let mut ovf ← repTo p.overflow comp
  if p.cmplx then
    compo := comp * 2
    ovf := dup ovf
  let mut blocks : List (BN × Prim) := [(.din, .inport 1)]
  if p.misc then blocks := blocks ++ [(.misci, .inport 2)]
  let ones := List.replicate compi (1 : ℤ)
  blocks := blocks ++ [(.debus, .lib "casper_library_flow_control/bus_expand"
    [("mode", "divisions of arbitrary size"), ("outputWidth", mat2str nb),
     ("outputBinaryPt", mat2str bp), ("outputArithmeticType", s!"ones(1,{compi})")] 1 compi
    (Netlist.sem 64 (busExpand ⟨false, 0, nb, bp, ones⟩)))]
  let mut wires : List (Wire BN) := [⟨.din, 1, .debus, 1⟩]
  let mut oflow : Option Ovf := none
  for i in List.range compo do
    match ovf.getD i 0 with
    | 0 => oflow := some .wrap | 1 => oflow := some .saturate
    | 2 => throw "Flag as error: not modelled" | _ => pure ()
    let some o := oflow | throw "Unrecognized function or variable 'of'"
    blocks := blocks ++ [(.neg (i + 1), .negate (nb.getD i 0).toNat (bp.getD i 0) o p.latency)]
    wires := wires ++ [⟨.debus, i + 1, .neg (i + 1), 1⟩]
  if p.misc then
    blocks := blocks ++ [(.dmisc, .delay p.latency false)]
    wires := wires ++ [⟨.misci, 1, .dmisc, 1⟩]
  blocks := blocks ++ [(.bussify, bussifyPrim compo), (.dout, .outport 1)]
  wires := wires ++ (List.range compo).map (fun i => ⟨.neg (i + 1), 1, .bussify, i + 1⟩) ++
    [⟨.bussify, 1, .dout, 1⟩]
  if p.misc then
    blocks := blocks ++ [(.misco, .outport 2)]
    wires := wires ++ [⟨.dmisc, 1, .misco, 1⟩]
  return (Netlist.mk blocks wires name).clean

end Casper.Blocks
