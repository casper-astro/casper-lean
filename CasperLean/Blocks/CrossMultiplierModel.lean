/- Source-exact hierarchical execution and an independent word/stream contract.
The parent interpreter composes finite register banks, the accepted conjugating
graph evaluator, and the actual accepted conversion and complex packing runners.
It is not a claim about the monolithic Netlist.run of a MATLAB-generated parent. -/
import CasperLean.Blocks.CrossMultiplierStructure
import CasperLean.Blocks.Cmult4BitHdlConjContract
import CasperLean.Blocks.CToRiComplete
import CasperLean.Blocks.RiToCComplete
import CasperLean.Blocks.ConvertOfOptional
import CasperLean.Blocks.ConvertOfContract
import CasperLean.Blocks.BusCreateComplete

namespace Casper.Blocks.CrossMultiplier

open Casper.HW

abbrev Stream := Nat → Option TV
/-- One-based public ports: sync is 1, din_i is i+2. -/
abbrev Inputs := Nat → Stream

def tracePrefix (T : Nat) (s : Stream) : Array (Option TV) :=
  (List.range (T+1)).toArray.map s

def sample (xs : Array (Array (Option TV))) (p t : Nat) : Option TV :=
  (xs[p]?.bind (·[t]?)).getD none

@[simp] theorem prefix_at (T t : Nat) (s : Stream) (ht : t ≤ T) :
    (tracePrefix T s)[t]?.getD none = s t := by
  simp [tracePrefix, show t < T+1 by omega]

@[simp] theorem prefix_size (T : Nat) (s : Stream) : (tracePrefix T s).size = T+1 := by
  simp [tracePrefix]

/-- Exact operational register bank, with d stored optional slots. -/
def delayRun (d : Nat) (s : Stream) (t : Nat) : Option TV :=
  Cmult4BitHdlConj.observeBank d t (s t) (Cmult4BitHdlConj.finiteState d s t)

/-- Independent clock-indexed register contract. Absence is not a clock enable. -/
def delaySpec (d : Nat) (s : Stream) (t : Nat) : Option TV := do
  let now ← s t
  if d ≤ t then s (t-d) else some ⟨now.ty, 0⟩

/-- Source equal-width bus_expand slice: port k+1 counts from the actual MSB. -/
def expandRun (c : Config) (s : Stream) (k t : Nat) : Option TV := do
  let v ← s t
  (Prim.sliceU (2*c.inputWidth) (-((2*c.inputWidth*k : Nat) : Int)) false).evalComb [v]

def expandSpec (c : Config) (s : Stream) (k t : Nat) : Option TV := do
  let v ← s t
  if 2*c.inputWidth*k+2*c.inputWidth ≤ v.ty.w then
    some ⟨{w := 2*c.inputWidth},
      v.bits / 2^(v.ty.w-2*c.inputWidth*k-2*c.inputWidth) % 2^(2*c.inputWidth)⟩
  else none

/-- Actual accepted c_to_ri Netlist.run, evaluated on the required finite tracePrefix. -/
def splitRun (c : Config) (s : Stream) (imag : Bool) (t : Nat) : Option TV :=
  sample ((cToRiFull c.inputWidth c.inputPoint).run #[tracePrefix t s] t)
    (if imag then 1 else 0) t

def splitSpec (c : Config) (s : Stream) (imag : Bool) (t : Nat) : Option TV := do
  let v ← s t
  if c.inputWidth ≤ v.ty.w then
    some ⟨{w := c.inputWidth, arith := .signed, bp := c.inputPoint},
      v.bits / 2^(if imag then 0 else v.ty.w-c.inputWidth) % 2^c.inputWidth⟩
  else none

def componentRun (c : Config) (inp : Inputs) (i k : Nat) (imag : Bool) : Stream :=
  splitRun c (expandRun c (inp (i+2)) k) imag

def componentSpec (c : Config) (inp : Inputs) (i k : Nat) (imag : Bool) : Stream :=
  splitSpec c (expandSpec c (inp (i+2)) k) imag

def fourInputs (a b d e : Stream) : Cmult4BitHdlConj.Inputs
  | 1, t => a t
  | 2, t => b t
  | 3, t => d t
  | 4, t => e t
  | _, _ => none

def multiplierConfig (c : Config) : Cmult4BitHdlConj.Config :=
  ⟨c.multLatency, c.addLatency⟩

def multiplierInputsRun (c : Config) (inp : Inputs) (i j k : Nat) :
    Cmult4BitHdlConj.Inputs :=
  fourInputs (delayRun 1 (componentRun c inp i k false))
    (delayRun 1 (componentRun c inp i k true))
    (delayRun 1 (componentRun c inp j k false))
    (delayRun 1 (componentRun c inp j k true))

def multiplierInputsSpec (c : Config) (inp : Inputs) (i j k : Nat) :
    Cmult4BitHdlConj.Inputs :=
  fourInputs (delaySpec 1 (componentSpec c inp i k false))
    (delaySpec 1 (componentSpec c inp i k true))
    (delaySpec 1 (componentSpec c inp j k false))
    (delaySpec 1 (componentSpec c inp j k true))

def multiplyRun (c : Config) (inp : Inputs) (i j k : Nat) (imag : Bool) (t : Nat) :
    Option TV :=
  let result := Cmult4BitHdlConj.execute (multiplierConfig c)
    (multiplierInputsRun c inp i j k) t
  if imag then result.2 else result.1

/-- The accepted independent product/add-sub pipeline, never its graph evaluator. -/
def multiplySpec (c : Config) (inp : Inputs) (i j k : Nat) (imag : Bool) (t : Nat) :
    Option TV :=
  Cmult4BitHdlConj.componentSpec (multiplierConfig c)
    (multiplierInputsSpec c inp i j k) imag t

/-- Actual converter graph, retaining all optional input and inherited-type behavior.
The parent's TODO overflow output is deliberately not an exposed parent port. -/
def convertRun (c : Config) (s : Stream) (t : Nat) : Option TV :=
  sample ((Casper.ConvertOfFamily.generated c.convertConfig).run #[tracePrefix t s] t) 0 t

def convertSpec (c : Config) (s : Stream) (t : Nat) : Option TV :=
  if c.outputWidth = 0 then none else
    delaySpec c.convLatency (fun u =>
      (s u).map (Casper.ConvertOfFamily.Optional.dataValue c.convertConfig)) t

/-- The accepted actual ri_to_c graph; real is high and imaginary low. -/
def combineRun (r i : Stream) (t : Nat) : Option TV :=
  sample (riToC.run #[tracePrefix t r, tracePrefix t i] t) 0 t

def combineSpec (r i : Stream) (t : Nat) : Option TV := do
  let re ← r t
  let im ← i t
  some ⟨{w := re.ty.w+im.ty.w}, re.bits*2^im.ty.w+im.bits⟩

def laneRun (c : Config) (inp : Inputs) (i j k : Nat) : Stream :=
  combineRun (convertRun c (multiplyRun c inp i j k false))
    (convertRun c (multiplyRun c inp i j k true))

def laneSpec (c : Config) (inp : Inputs) (i j k : Nat) : Stream :=
  combineSpec (convertSpec c (multiplySpec c inp i j k false))
    (convertSpec c (multiplySpec c inp i j k true))

def unsignedWord (v : TV) : TV := ⟨{w := v.ty.w}, v.bits⟩

/-- bus_create's reinterprets and concat primitive, including its one-lane bypass.
The zero-lane branch is the source's cleaned, undriven output. -/
def packRun (xs : List (Option TV)) : Option TV :=
  do
    let values ← xs.mapM id
    match values with
    | [] => none
    | [v] => some (unsignedWord v)
    | _ => (Prim.concat values.length).evalComb (values.map unsignedWord)

/-- Independent MSB-first packing equation, without primitive evaluation. -/
def packSpec (xs : List (Option TV)) : Option TV :=
  do
    let values ← xs.mapM id
    if values.isEmpty then none else
      some ⟨{w := (values.map (·.ty.w)).sum},
        Casper.concat (values.map fun v => (v.bits,v.ty.w))⟩

def pairRun (c : Config) (inp : Inputs) (i j t : Nat) : Option TV :=
  packRun ((List.range c.aggregation).map fun k => laneRun c inp i j k t)

def pairSpec (c : Config) (inp : Inputs) (i j t : Nat) : Option TV :=
  packSpec ((List.range c.aggregation).map fun k => laneSpec c inp i j k t)

/-- Tagged pair identity is retained independently of equal output payloads. -/
def execute (c : Config) (inp : Inputs) (t : Nat) :
    Option TV × List ((Nat×Nat) × Option TV) :=
  (delayRun c.latency (inp 1) t,
   (pairs c.streams).map fun p => (p,pairRun c inp p.1 p.2 t))

/-- The public reference has explicit port/pair identity and independent data semantics. -/
def specification (c : Config) (inp : Inputs) (t : Nat) :
    Option TV × List ((Nat×Nat) × Option TV) :=
  (delaySpec c.latency (inp 1) t,
   (pairs c.streams).map fun p => (p,pairSpec c inp p.1 p.2 t))

def runPrefix (c : Config) (inp : Inputs) (n : Nat) :=
  (List.range n).map (execute c inp)

/-- Sync-only resolution preserves the raw sum even when inactive stage values are negative. -/
def executeResolution (r : Resolution) (inp : Inputs) (t : Nat) :
    Option TV × List ((Nat×Nat) × Option TV) :=
  match r with
  | .syncOnly d => (delayRun d (inp 1) t, [])
  | .data c => execute c inp t

end Casper.Blocks.CrossMultiplier
