import CasperLean.Blocks.CmultDsp48eArithmetic
import CasperLean.Blocks.CmultDsp48eStructure

/-! Executable clocked four-DSP circuit. The six register banks are updated
simultaneously from the previous state. `none` records pipeline fill in this
resolved model; it is neither a hardware validity port nor a vendor initial bit.
The output-converter registers are the executable `pipeline` recursion. -/
namespace Casper.CmultDsp48e

structure Event (α : Type) where
  origin : Nat
  value : α
  deriving DecidableEq, Repr

def Event.map (f : α → β) (e : Event α) : Event β :=
  ⟨e.origin, f e.value⟩

structure Output where
  width : Nat
  binPt : Nat
  re : Int
  im : Int
  errors : Bool × Bool
  deriving DecidableEq, Repr

def outputValue (c : Cfg) (p : Pair) : Output :=
  let v := cast c p
  ⟨outWidth c, outBP c, v.re, v.im, castErrors c p⟩

/-- Direct polynomial and component conversion. The specification selects
the modes from the original request independently of the drawing updates. -/
def contractValue (c : Cfg) (x : Inputs) : Output :=
  let p := polynomial c.conjugated (normalize c x)
  let q := quantize (if c.fullPrecision then "Truncate" else c.quantization)
    (c.aBP + c.bBP) (outBP c)
  let o := if c.fullPrecision then "Wrap" else c.overflow
  ⟨outWidth c, outBP c,
    limitCode o (outWidth c) (q p.re), limitCode o (outWidth c) (q p.im),
    flagCode o (outWidth c) (q p.re), flagCode o (outWidth c) (q p.im)⟩

structure State where
  input1 : Option (Event Operands)
  input2 : Option (Event Operands)
  product1 : Option (Event Pair)
  cascade : Option (Event Pair)
  product2 : Option (Event Pair)
  output : Option (Event Pair)
  deriving DecidableEq, Repr

def initial : State := ⟨none, none, none, none, none, none⟩

/-- PCIN and the second multiplier must denote the same source event. The
equality test is a model consistency check; it is not an extra hardware wire. -/
def combine (c : Cfg) (a b : Option (Event Pair)) : Option (Event Pair) := do
  let x ← a
  let y ← b
  if x.origin = y.origin then
    some ⟨x.origin, joinAlu c x.value y.value⟩
  else none

def transition (c : Cfg) (clock : Nat) (x : Inputs) (s : State) : State :=
  { input1 := some ⟨clock, normalize c x⟩
    input2 := s.input1
    product1 := s.input1.map (Event.map firstConvertedMul)
    cascade := s.product1.map (Event.map (firstAlu c))
    product2 := s.input2.map (Event.map secondConvertedMul)
    output := combine c s.cascade s.product2 }

/-- Actual executable state recursion, starting before input clock zero. -/
def state (c : Cfg) (input : Nat → Inputs) : Nat → State
  | 0 => initial
  | t + 1 => transition c t (input t) (state c input t)

/-- A finite number of simultaneous one-clock registers; zero is a bypass. -/
def pipeline (d : Nat) (input : Nat → Option α) (t : Nat) : Option α :=
  match d, t with
  | 0, t => input t
  | _ + 1, 0 => none
  | d + 1, t + 1 => pipeline d input t

/-- Every actual output-converter register, indexed from the input end. -/
def castState (c : Cfg) (input : Nat → Inputs) (t : Nat) :
    Fin c.castLatency → Option (Event Output) :=
  fun i => pipeline (i.val + 1)
    (fun n => (state c input n).output.map (Event.map (outputValue c))) t

def run (c : Cfg) (input : Nat → Inputs) (t : Nat) : Option (Event Output) :=
  pipeline c.castLatency
    (fun n => (state c input n).output.map (Event.map (outputValue c))) t

/-- Public specification reads the originating input directly, without state,
transition, pipeline, hardware, or run. -/
def spec (c : Cfg) (input : Nat → Inputs) (t : Nat) : Option (Event Output) :=
  if latency c ≤ t then
    some ⟨t - latency c, contractValue c (input (t - latency c))⟩
  else none

/-- Parameter replacement preserves unrelated saved vendor attributes. The
source initializer writes only existing parameter keys in its saved children. -/
def replaceParameter (key value : String) (parameters : List (String × String)) :
    List (String × String) :=
  parameters.map (fun entry => if entry.1 == key then (key, value) else entry)

/-- Concrete transcription of every child `set_param` in the pinned initializer.
Both casts receive quantization and overflow before latency. -/
def generatedParameters (c : Cfg) (name : String)
    (old : List (String × String)) : List (String × String) :=
  if name == "realign_a_re" || name == "realign_a_im" then
    replaceParameter "bin_pt" (toString c.aBP)
      (replaceParameter "n_bits" (toString c.aWidth) old)
  else if name == "realign_b_re" || name == "realign_b_im" then
    replaceParameter "bin_pt" (toString c.bBP)
      (replaceParameter "n_bits" (toString c.bWidth) old)
  else if name == "reinterp_c_re" || name == "reinterp_c_im" then
    replaceParameter "bin_pt" (toString (c.aBP + c.bBP)) old
  else if name == "cast_c_re" || name == "cast_c_im" then
    replaceParameter "latency" (toString c.castLatency)
      (replaceParameter "overflow" (castOverflow c)
        (replaceParameter "quantization" (castQuantization c)
          (replaceParameter "bin_pt" (toString (outBP c))
            (replaceParameter "n_bits" (toString (outWidth c)) old))))
  else if name == "alumode0" then
    replaceParameter "const" (toString (if c.conjugated then 3 else 0 : Nat)) old
  else if name == "alumode3" then
    replaceParameter "const" (toString (if c.conjugated then 0 else 3 : Nat)) old
  else old

/-- The concrete saved drawing after every represented initializer update. -/
def generatedNodes (c : Cfg) : List Structure.Node :=
  Structure.configuredNodes (generatedParameters c)

/-- No set_param changes a line or branch. -/
def generatedWires (_c : Cfg) : List Structure.Edge := Structure.wires

def generatedParameter (c : Cfg) (name key : String) : Option String := do
  let node ← (generatedNodes c).find? (fun n => n.name == name)
  node.parameters.lookup key

/-- Metadata of the eight fixed, zero-latency Convert sign-extension stages.
The separate arithmetic lemmas establish preservation of signed decoded values. -/
def extensionFormats (c : Cfg) : List (Option String × Option String × Option String) :=
  ["Convert", "Convert1", "Convert2", "Convert3", "Convert4", "Convert5", "Convert6", "Convert7"].map
    (fun name => (generatedParameter c name "n_bits", generatedParameter c name "bin_pt",
      generatedParameter c name "latency"))

/-- The finite DSP input-register setting alphabet. The saved drawing uses
one or two registers; zero is also an explicitly represented bypass setting. -/
def registerCount (value : String) : Option Nat :=
  if value == "0" then some 0 else
  if value == "1" then some 1 else
  if value == "2" then some 2 else none

/-- Decode the actual generated DSP register parameters. A/B paths must agree;
the multiplier and P register switches contribute one stage exactly when on. -/
def generatedRegisterPath (c : Cfg) (name : String) : Option Structure.RegisterPath := do
  let aText ← generatedParameter c name "pipeline_a"
  let bText ← generatedParameter c name "pipeline_b"
  let a ← registerCount aText
  let b ← registerCount bText
  let m ← generatedParameter c name "pipeline_mult"
  let p ← generatedParameter c name "pipeline_p"
  if a = b then
    some ⟨a, if m == "on" then 1 else 0, if p == "on" then 1 else 0⟩
  else none

/-- Derive both complex output paths from their generated register parameters.
The checks assert cascade/multiplier alignment and agreement of both outputs. -/
def generatedDspCycles (c : Cfg) : Option Nat := do
  let p0 ← generatedRegisterPath c "DSP48E_0"
  let p1 ← generatedRegisterPath c "DSP48E_1"
  let p2 ← generatedRegisterPath c "DSP48E_2"
  let p3 ← generatedRegisterPath c "DSP48E_3"
  if p0.cycles = p1.input + p1.multiply ∧
      p2.cycles = p3.input + p3.multiply ∧
      p0.cycles + p1.output = p2.cycles + p3.output then
    some (p0.cycles + p1.output)
  else none

end Casper.CmultDsp48e
