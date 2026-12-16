/-
  `casper_library_multipliers/cmult` (`cmult_init.m`): `ab = a·b` (or `a·conj(b)`) for complex
  inputs bussed as `re|im`. Four full-precision `Mult`s and two full-precision `AddSub`s compute
  the product exactly; two `Convert`s quantize it to `n_bits_ab`/`bin_pt_ab`.
-/
import CasperLean.Blocks.Bus
import CasperLean.Blocks.Timing

namespace Casper.Blocks

open Casper.Fixed Casper.HW

structure CmultP where
  nBitsA : ℤ := 18
  binPtA : ℤ := 17
  nBitsB : ℤ := 18
  binPtB : ℤ := 17
  nBitsAb : ℤ := 37
  binPtAb : ℤ := 14
  quantization : Quant := .truncate
  overflow : Ovf := .wrap
  floatingPoint : Bool := false
  multLatency : ℕ := 3
  addLatency : ℕ := 1
  convLatency : ℕ := 1
  inLatency : ℕ := 0
  pipelineCmultEn : Bool := false
  pipelineLatency : ℕ := 2
  conjugated : Bool := false
  async : Bool := false
  pipelinedEnable : Bool := true
  multiplierImplementation : String := "behavioral HDL"

inductive CM | a | b | en | aRep | bRep | aExp | bExp | rere | imim | imre | reim | pipe (k : ℕ)
  | addRe | addIm | convRe | convIm | riToC | ab | enRep (k : ℕ) | enExp (k : ℕ) | den | dvalid
  deriving DecidableEq, Repr

def cmult (p : CmultP) : Except String (Netlist CM) := do
  let name : CM → String
    | .a => "a" | .b => "b" | .aRep => "a_replicate" | .bRep => "b_replicate"
    | .aExp => "a_expand" | .bExp => "b_expand" | .rere => "rere" | .imim => "imim"
    | .imre => "imre" | .reim => "reim" | .pipe k => s!"pipeline{k}" | .addRe => "addsub_re"
    | .addIm => "addsub_im" | .convRe => "convert_re" | .convIm => "convert_im"
    | .riToC => "ri_to_c" | .ab => "ab" | .en => "en" | .enRep k => s!"en_replicate{k}"
    | .enExp k => s!"en_expand{k}" | .den => "den" | .dvalid => "dvalid"
  if p.floatingPoint then throw "floating point: not modelled"
  -- `n_bits == 0` and the `errordlg` checks return after `delete_lines`: nothing is drawn
  if p.nBitsA = 0 ∨ p.nBitsB = 0 ∨ p.nBitsA < p.binPtA ∨ p.nBitsB < p.binPtB ∨
      p.nBitsAb < p.binPtAb then
    return Netlist.mk [] [] name
  let (beh, emb) ← match p.multiplierImplementation with
    | "behavioral HDL" => pure (true, false)
    | "embedded multiplier core" => pure (false, true)
    | "standard core" => pure (false, false)
    | _ => throw "Unrecognized function or variable 'use_embedded'"
  let async := p.async
  let pe := p.pipelinedEnable
  -- Xilinx rejects an enable port on a pipelined primitive with latency 0 (first hit at `rere`)
  if async ∧ (p.multLatency = 0 ∨ p.addLatency = 0 ∨ p.convLatency = 0) then
    throw "Latency must be a positive integer if an enable port is specified."
  -- replication layer: `latency = in_latency` unless `async` without a pipelined enable
  let lat := if !async || pe then p.inLatency else 0
  let rep (x : ℤ) : List ℤ := List.replicate 4 x
  let replicateN (r l : ℕ) : Prim := .lib "casper_library_bus/bus_replicate"
    [("replication", toString r), ("csp_latency", toString l), ("misc", "off")] 1 1
    (Netlist.sem 64 (busReplicate ⟨r, l, false, false⟩))
  let replicate := replicateN 2 lat
  let expand (n bp : ℤ) : Prim := .lib "casper_library_flow_control/bus_expand"
    [("mode", "divisions of equal size"), ("outputNum", "4"), ("outputWidth", mat2str (rep n)),
     ("outputBinaryPt", mat2str (rep bp)), ("outputArithmeticType", mat2str (rep 1))] 1 4
    (Netlist.sem 64 (busExpand ⟨true, 4, rep n, rep bp, rep 1⟩))
  -- `en` fan-out into `n` Booleans
  let enExpand (n : ℕ) : Prim :=
    let ones : List ℤ := List.replicate n 1
    let zeros : List ℤ := List.replicate n 0
    let twos : List ℤ := List.replicate n 2
    .lib "casper_library_flow_control/bus_expand"
      [("mode", "divisions of equal size"), ("outputNum", toString n), ("outputWidth", mat2str ones),
       ("outputBinaryPt", mat2str zeros), ("outputArithmeticType", mat2str twos)] 1 n
      (Netlist.sem 64 (busExpand ⟨true, n, ones, zeros, twos⟩))
  let withEn (q : Prim) : Prim := if async then q.enabled else q
  let mult : Prim := withEn (.mult p.multLatency beh emb)
  let piped := emb ∧ p.pipelineCmultEn
  let pipe : Prim := .lib "casper_library_delays/pipeline"
    [("csp_latency", toString p.pipelineLatency)] 1 1 (Netlist.sem 64 (pipeline p.pipelineLatency))
  let conv : Prim := withEn (.xconvert .signed p.nBitsAb.toNat p.binPtAb p.quantization p.overflow p.convLatency)
  -- enable fan-out latencies: each stage's `en` is delayed by the stage before it when pipelined
  let lat1 := if pe then p.multLatency else 0
  let lat2 := if pe then p.addLatency else 0
  let rep2 := if pe then 3 else 2
  let blocks : List (CM × Prim) :=
    [(.a, .inport 1), (.b, .inport 2)] ++ (if async then [(.en, .inport 3)] else []) ++
    [(.aRep, replicate), (.bRep, replicate)] ++
    (if async then [(.enRep 0, replicateN 5 lat), (.enExp 0, enExpand 5)] else []) ++
    [(.aExp, expand p.nBitsA p.binPtA), (.bExp, expand p.nBitsB p.binPtB),
     (.rere, mult), (.imim, mult), (.imre, mult), (.reim, mult)] ++
    (if async then [(.enRep 1, replicateN 3 lat1), (.enExp 1, enExpand 3)] else []) ++
    (if piped then (List.range 4).map fun k => (.pipe k, pipe) else []) ++
    [(.addRe, withEn (.addFull (!p.conjugated) p.addLatency)),
     (.addIm, withEn (.addFull p.conjugated p.addLatency))] ++
    -- `en_replicate2` is drawn with replication 3 whatever `pipelined_enable` is
    (if async then [(.enRep 2, replicateN 3 lat2), (.enExp 2, enExpand rep2)] else []) ++
    [(.convRe, conv), (.convIm, conv)] ++
    -- `den` takes `latency`, which is still `add_latency` here (not `conv_latency`)
    (if async && pe then [(.den, .delay lat2 true)] else []) ++
    [(.riToC, .lib "casper_library_misc/ri_to_c" [] 2 1 (Netlist.sem 64 (pure riToC : Except String _))),
     (.ab, .outport 1)] ++
    (if async && pe then [(.dvalid, .outport 2)] else [])
  -- the products, through `pipeline0..3` when drawn
  let prod (m : CM) (k : ℕ) : CM := if piped then .pipe k else m
  let wires : List (Wire CM) :=
    [⟨.a, 1, .aRep, 1⟩, ⟨.b, 1, .bRep, 1⟩, ⟨.aRep, 1, .aExp, 1⟩, ⟨.bRep, 1, .bExp, 1⟩,
     ⟨.aExp, 1, .rere, 1⟩, ⟨.bExp, 1, .rere, 2⟩, ⟨.aExp, 2, .imim, 1⟩, ⟨.bExp, 2, .imim, 2⟩,
     ⟨.aExp, 4, .imre, 1⟩, ⟨.bExp, 3, .imre, 2⟩, ⟨.aExp, 3, .reim, 1⟩, ⟨.bExp, 4, .reim, 2⟩] ++
    (if piped then [⟨.rere, 1, .pipe 0, 1⟩, ⟨.imim, 1, .pipe 1, 1⟩, ⟨.imre, 1, .pipe 2, 1⟩,
      ⟨.reim, 1, .pipe 3, 1⟩] else []) ++
    [⟨prod .rere 0, 1, .addRe, 1⟩, ⟨prod .imim 1, 1, .addRe, 2⟩, ⟨prod .imre 2, 1, .addIm, 1⟩,
     ⟨prod .reim 3, 1, .addIm, 2⟩, ⟨.addRe, 1, .convRe, 1⟩, ⟨.addIm, 1, .convIm, 1⟩,
     ⟨.convRe, 1, .riToC, 1⟩, ⟨.convIm, 1, .riToC, 2⟩, ⟨.riToC, 1, .ab, 1⟩] ++
    (if async then
      [⟨.en, 1, .enRep 0, 1⟩, ⟨.enRep 0, 1, .enExp 0, 1⟩, ⟨.enExp 0, 1, .rere, 3⟩,
       ⟨.enExp 0, 2, .imim, 3⟩, ⟨.enExp 0, 3, .imre, 3⟩, ⟨.enExp 0, 4, .reim, 3⟩,
       ⟨.enExp 0, 5, .enRep 1, 1⟩, ⟨.enRep 1, 1, .enExp 1, 1⟩, ⟨.enExp 1, 1, .addRe, 3⟩,
       ⟨.enExp 1, 2, .addIm, 3⟩, ⟨.enExp 1, 3, .enRep 2, 1⟩, ⟨.enRep 2, 1, .enExp 2, 1⟩,
       ⟨.enExp 2, 1, .convRe, 2⟩, ⟨.enExp 2, 2, .convIm, 2⟩] else []) ++
    (if async && pe then [⟨.enExp 2, 3, .den, 1⟩, ⟨.den, 1, .dvalid, 1⟩] else [])
  return (Netlist.mk blocks wires name).clean

end Casper.Blocks
