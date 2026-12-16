/-
  `casper_library_misc/complex_conj` (`casper_library/complex_conj_init.m`).
  Source: casper-astro/mlib_devel m2021a at 0b8150e7eac330f9a32a30974579a92c6bc01218;
  source SHA-256 8c8bddcba71303596c159c2fbc12312254b1005c1a71f08e042ce484cf21788c.
  The nested semantics below execute the existing generated munge, bus_expand,
  bus_negate, and bus_create drawings. This transcription has not been newly
  compared against a Simulink dump or simulation. Existing busNegate semantics
  return an error in floating-point and flag-as-error modes; no claim about
  those child implementations is made here.
-/
import CasperLean.Blocks.BusMult

namespace Casper.Blocks
open Casper.HW

/-- Initializer mask, with source defaults. `customFloat` represents float_type=2. -/
structure ComplexConjP where
  nInputs : ℕ := 1
  nBits : ℕ := 18
  binPt : ℤ := 17
  floatingPoint : Bool := false
  customFloat : Bool := false
  expWidth : ℕ := 8
  fracWidth : ℕ := 24
  latency : ℕ := 1
  overflow : String := "Wrap"
  deriving Repr

inductive ComplexConjV | z | mungeIn | split | realDelay | imagNegate | join | mungeOut | out
  deriving DecidableEq, Repr

def complexConjName : ComplexConjV → String
  | .z => "z" | .mungeIn => "munge_in" | .split => "bus_expand"
  | .realDelay => "real_delay" | .imagNegate => "imag_negate" | .join => "bus_create"
  | .mungeOut => "munge_out" | .out => "z*"

def complexConjWidth (p : ComplexConjP) : ℕ :=
  if p.floatingPoint then (if p.customFloat then p.expWidth + p.fracWidth else 8+24) else p.nBits

def complexConjBp (p : ComplexConjP) : ℤ := if p.floatingPoint then 0 else p.binPt

def complexConjWidths (p : ComplexConjP) : List ℤ :=
  List.replicate (2*p.nInputs) (complexConjWidth p)

/-- Initializer order: all real fields followed by all imaginary fields. -/
def complexConjOrderIn (n : ℕ) : List ℤ :=
  (List.range n).map (fun i => (2*i : ℤ)) ++ (List.range n).map (fun i => (2*i+1 : ℤ))

/-- MATLAB column-major reshape interleaves the real and imaginary groups. -/
def complexConjOrderOut (n : ℕ) : List ℤ :=
  (List.range n).flatMap fun (i : ℕ) => [(i : ℤ),(n : ℤ)+(i : ℤ)]

def complexConjMunge (p : ComplexConjP) (ord : List ℤ) : Prim :=
  .lib "casper_library_flow_control/munge"
    [("divisions",toString (2*p.nInputs)), ("div_size",mat2str (complexConjWidths p)),
     ("order",mat2str ord)] 1 1
    (Netlist.sem 64 (munge ⟨2*p.nInputs, complexConjWidths p, ord, .unsigned, 0⟩))

def complexConjSplit (p : ComplexConjP) : Prim :=
  .lib "casper_library_flow_control/bus_expand"
    [("mode","divisions of equal size"),("outputNum","2"),
     ("outputWidth",toString (complexConjWidth p*p.nInputs)),
     ("outputBinaryPt","0"),("outputArithmeticType","0")] 1 2
    (Netlist.sem 64 (busExpand ⟨true,2,[complexConjWidth p*p.nInputs],[0],[0]⟩))

def complexConjNegate (p : ComplexConjP) (overflowCode : ℤ) : Prim :=
  let exp := if p.customFloat then p.expWidth else 8
  let frac := if p.customFloat then p.fracWidth else 24
  .lib "casper_library_bus/bus_negate"
    [("n_bits_in",mat2str (List.replicate p.nInputs (complexConjWidth p))),
     ("bin_pt_in",toString (complexConjBp p)),
     ("floating_point",if p.floatingPoint then "on" else "off"),
     ("float_type",if p.customFloat then "custom" else "single"),
     ("exp_width",toString exp),("frac_width",toString frac),
     ("cmplx","off"),("overflow",toString overflowCode),("misc","off"),
     ("csp_latency",toString p.latency)] 1 1
    (Netlist.sem 64 (busNegate
      {nBitsIn := List.replicate p.nInputs (complexConjWidth p),
       binPtIn := [complexConjBp p], cmplx := false, overflow := [overflowCode],
       misc := false, latency := p.latency, floatingPoint := p.floatingPoint}))

def complexConjJoin : Prim :=
  .lib "casper_library_flow_control/bus_create" [("inputNum","2")] 2 1
    (Netlist.sem 64 (busCreate 2))

/-- Nonempty drawing before the initializer's `clean_blocks`. -/
def complexConjRaw (p : ComplexConjP) (overflowCode : ℤ) : Netlist ComplexConjV :=
  Netlist.mk
    [(.z,.inport 1),(.mungeIn,complexConjMunge p (complexConjOrderIn p.nInputs)),
     (.split,complexConjSplit p),(.realDelay,.delay p.latency true),
     (.imagNegate,complexConjNegate p overflowCode),(.join,complexConjJoin),
     (.mungeOut,complexConjMunge p (complexConjOrderOut p.nInputs)),(.out,.outport 1)]
    [⟨.z,1,.mungeIn,1⟩,⟨.mungeIn,1,.split,1⟩,⟨.split,1,.realDelay,1⟩,
     ⟨.split,2,.imagNegate,1⟩,⟨.realDelay,1,.join,1⟩,⟨.imagNegate,1,.join,2⟩,
     ⟨.join,1,.mungeOut,1⟩,⟨.mungeOut,1,.out,1⟩]
    complexConjName

/-- Transcription of the nonempty initializer branch. Empty-state cleanup
requires a prior drawing and is deliberately outside this state-free model. -/
def complexConj (p : ComplexConjP) : Except String (Netlist ComplexConjV) := do
  if p.nInputs = 0 then throw "complex_conj: zero-input cleanup depends on the previous drawing"
  let oflow ← if p.overflow = "Wrap" then pure (0 : ℤ)
    else if p.overflow = "Saturate" then pure 1
    else if p.overflow = "Flag as error" then pure 2
    else throw "complex_conj: unrecognized overflow leaves of undefined"
  pure (complexConjRaw p oflow).clean

end Casper.Blocks
