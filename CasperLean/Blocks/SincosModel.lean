import CasperLean.Blocks.SincosCoefficients

/-!
An executable, family-local interpreter for the represented ROM/Delay drawing.
It is deliberately distinct from `Casper.HW.Netlist.run`.  The primitive state
is a clocked register chain, with no current-input presence gate.  Source/vendor
correspondence and the optional-value convention are documented separately.
-/

namespace Casper.Blocks.SincosFamily

inductive Mode where
  | sine | cosine | both
  deriving DecidableEq, Repr

def modeName : Mode → String
  | .sine => "sine"
  | .cosine => "cosine"
  | .both => "sine and cosine"

def hasSine : Mode → Bool
  | .cosine => false
  | _ => true

def hasCosine : Mode → Bool
  | .sine => false
  | _ => true

/-- All resolved discrete choices.  `checked` below retains the integer domain;
this executable representation is used only after that adapter.  Depth zero
has no drawing.  Width zero is total here but rejected by the nonempty adapter. -/
structure Config where
  mode : Mode := .both
  negSin : Bool := false
  negCos : Bool := false
  symmetric : Bool := true
  handleSync : Bool := false
  depthBits : Nat := 0
  bitWidth : Nat := 16
  latency : Nat := 2
  deriving DecidableEq, Repr

def inputBase (c : Config) : Nat := if c.handleSync then 1 else 0
def thetaPort (c : Config) : Nat := inputBase c + 1
def dataPort (c : Config) : Waveform → Nat
  | .sine => inputBase c + 1
  | .cosine => inputBase c + 1 + (if c.mode = .both then 1 else 0)

def expression (c : Config) (w : Waveform) : Expression :=
  ⟨w, (match w with | .sine => c.negSin | .cosine => c.negCos), c.depthBits⟩

def binaryPoint (c : Config) : Int := coefficientBinPoint (c.bitWidth : Int) c.symmetric

def outputName (c : Config) : Waveform → String
  | .sine => if c.negSin then "-sine" else "sine"
  | .cosine => if c.negCos then "-cos" else "cos"

/-- A finite ROM image, independently of a waveform evaluator.  The function
domain is finite; `makeROM` materializes every entry as an ordinary list. -/
abbrev Images (c : Config) :=
  Waveform → Fin (2 ^ c.depthBits) → Fin (2 ^ c.bitWidth)

structure DataWord where
  bits : Nat
  width : Nat
  binaryPoint : Int
  signed : Bool := true
  deriving DecidableEq, Repr

def word (c : Config) (bits : Nat) : DataWord :=
  ⟨bits, c.bitWidth, binaryPoint c, true⟩

inductive InputValue (α : Type u) where
  | address (value : Nat)
  | sync (value : α)

abbrev Inputs (α : Type u) := Nat → Nat → Option (InputValue α)

inductive Payload (α : Type u) where
  | data (value : DataWord)
  | sync (value : α)

/-- `origin` is proof instrumentation, not an extra hardware port.  `none`
marks initialized registers; real events carry their original clock index. -/
structure Token (α : Type u) where
  payload : Payload α
  origin : Option Nat

def addressAt (ins : Inputs α) (port time : Nat) : Option Nat :=
  match ins port time with
  | some (.address a) => some a
  | _ => none

def syncAt (ins : Inputs α) (port time : Nat) : Option α :=
  match ins port time with
  | some (.sync s) => some s
  | _ => none

structure ROM where
  name : String
  inputPort : Nat
  outputPort : Nat
  outputName : String
  expr : Expression
  width : Nat
  binaryPoint : Int
  latency : Nat
  contents : List Nat
  deriving Repr

inductive Path where
  | rom (cell : ROM)
  | sync (inputPort outputPort latency : Nat)
  deriving Repr

def Path.port : Path → Nat
  | .rom r => r.outputPort
  | .sync _ p _ => p

structure Drawing where
  inputPorts : List Nat
  paths : List Path
  deriving Repr

def makeROM (c : Config) (images : Images c) (name : String) (w : Waveform) : ROM :=
  { name := name, inputPort := thetaPort c, outputPort := dataPort c w
    outputName := outputName c w, expr := expression c w
    width := c.bitWidth, binaryPoint := binaryPoint c, latency := c.latency
    contents := List.ofFn (fun k => (images w k).val) }

/-- Source-order construction, with contiguous output numbering. -/
def generate (c : Config) (images : Images c) : Drawing :=
  if c.depthBits = 0 then ⟨[], []⟩ else
  { inputPorts := (if c.handleSync then [1] else []) ++ [thetaPort c]
    paths := (if c.handleSync then [.sync 1 1 c.latency] else []) ++
      match c.mode with
      | .sine => [.rom (makeROM c images "rom0" .sine)]
      | .cosine => [.rom (makeROM c images "rom0" .cosine)]
      | .both => [.rom (makeROM c images "rom0" .sine),
                  .rom (makeROM c images "rom1" .cosine)] }

/-- Executable register-chain evaluation.  At a successor clock each stage
copies the preceding stage at the preceding clock; stage zero is combinational.
Every stage starts with `initial`.  Arbitrary missing samples propagate. -/
def pipeline (initial : β) (input : Nat → β) : Nat → Nat → β
  | 0, t => input t
  | _ + 1, 0 => initial
  | d + 1, t + 1 => pipeline initial input d t

def readROM (r : ROM) (ins : Inputs α) (t : Nat) : Option (Token α) := do
  let a ← addressAt ins r.inputPort t
  let bits ← r.contents[a]?
  return ⟨.data ⟨bits, r.width, r.binaryPoint, true⟩, some t⟩

def readSync (port : Nat) (ins : Inputs α) (t : Nat) : Option (Token α) := do
  let s ← syncAt ins port t
  return ⟨.sync s, some t⟩

def evalPath (path : Path) (ins : Inputs α) (syncInitial : α) (t : Nat) :
    Option (Token α) :=
  match path with
  | .rom r => pipeline (some ⟨.data ⟨0, r.width, r.binaryPoint, true⟩, none⟩)
      (readROM r ins) r.latency t
  | .sync p _ latency => pipeline (some ⟨.sync syncInitial, none⟩)
      (readSync p ins) latency t

/-- Actual path lookup uses requested public port numbers, so a hole has no
output.  No renumbering or vendor repair is performed. -/
def outputAt (drawing : Drawing) (ins : Inputs α) (syncInitial : α)
    (port t : Nat) : Option (Token α) :=
  (drawing.paths.find? (fun path => path.port == port)).bind
    (fun path => evalPath path ins syncInitial t)

/-- Finite execution, inclusive horizon, retaining each requested port label. -/
def run (drawing : Drawing) (ins : Inputs α) (syncInitial : α) (T : Nat) :
    List (Nat × List (Option (Token α))) :=
  drawing.paths.map (fun path =>
    (path.port, (List.range (T + 1)).map (evalPath path ins syncInitial)))

/-- Independent direct input-history delay specification. -/
def delaySpec (initial : β) (input : Nat → β) (latency t : Nat) : β :=
  if t < latency then initial else input (t - latency)

/-- Public requested port inventory, independently tabulated by function mode. -/
def publicPorts (c : Config) : List Nat :=
  if c.depthBits = 0 then [] else
  (if c.handleSync then [1] else []) ++
    match c.mode with
    | .sine => [dataPort c .sine]
    | .cosine => [dataPort c .cosine]
    | .both => [dataPort c .sine, dataPort c .cosine]

/-- Direct coefficient specification uses the finite image, not the ROM list
constructor or interpreter.  Out-of-range and absent addresses are explicit. -/
def coefficientSample (c : Config) (images : Images c) (ins : Inputs α)
    (w : Waveform) (t : Nat) : Option (Token α) := do
  let a ← addressAt ins (thetaPort c) t
  if h : a < 2 ^ c.depthBits then
    return ⟨.data (word c (images w ⟨a, h⟩).val), some t⟩
  else none

def dataSpec (c : Config) (images : Images c) (ins : Inputs α)
    (w : Waveform) (t : Nat) : Option (Token α) :=
  delaySpec (some ⟨.data (word c 0), none⟩)
    (coefficientSample c images ins w) c.latency t

def syncSpec (c : Config) (ins : Inputs α) (initial : α) (t : Nat) :
    Option (Token α) :=
  if t < c.latency then some ⟨.sync initial, none⟩ else
  (syncAt ins 1 (t - c.latency)).map (fun s => ⟨.sync s, some (t - c.latency)⟩)

def publicSpec (c : Config) (images : Images c) (ins : Inputs α) (initial : α)
    (port t : Nat) : Option (Token α) :=
  if c.depthBits = 0 then none else
  if c.handleSync && port == 1 then syncSpec c ins initial t else
  if hasSine c.mode && port == dataPort c .sine then dataSpec c images ins .sine t else
  if hasCosine c.mode && port == dataPort c .cosine then dataSpec c images ins .cosine t
  else none

def specRun (c : Config) (images : Images c) (ins : Inputs α) (initial : α)
    (T : Nat) : List (Nat × List (Option (Token α))) :=
  (publicPorts c).map (fun port =>
    (port, (List.range (T + 1)).map (publicSpec c images ins initial port)))

/-- Wire ordinary named input histories onto the source-requested port numbers.
No reset, enable, backpressure, or validity input exists in this family. -/
def portInputs (c : Config) (theta : Nat → Option Nat) (sync : Nat → Option α) :
    Inputs α := fun port t =>
  if port = thetaPort c then (theta t).map InputValue.address
  else if c.handleSync && port == 1 then (sync t).map InputValue.sync
  else none

def originOf (sample : Option (Token α)) : Option Nat := sample.bind Token.origin

theorem generate_zero (c : Config) (images : Images c) (h : c.depthBits = 0) :
    generate c images = ⟨[], []⟩ := by simp [generate, h]

theorem makeROM_expression (c : Config) (images : Images c) (name : String)
    (w : Waveform) : (makeROM c images name w).expr = expression c w := rfl

theorem makeROM_format (c : Config) (images : Images c) (name : String)
    (w : Waveform) :
    (makeROM c images name w).width = c.bitWidth ∧
    (makeROM c images name w).binaryPoint = binaryPoint c ∧
    (makeROM c images name w).latency = c.latency := ⟨rfl, rfl, rfl⟩

theorem makeROM_wiring (c : Config) (images : Images c) (name : String)
    (w : Waveform) :
    (makeROM c images name w).inputPort = thetaPort c ∧
    (makeROM c images name w).outputPort = dataPort c w ∧
    (makeROM c images name w).outputName = outputName c w := ⟨rfl, rfl, rfl⟩

theorem cosine_port_formula (c : Config) :
    dataPort c .cosine = (if c.handleSync then 1 else 0) + 1 +
      (if c.mode = .both then 1 else 0) := rfl

theorem contiguous_public_ports (c : Config) :
    publicPorts c = if c.depthBits = 0 then [] else
      if c.handleSync then (if c.mode = .both then [1, 2, 3] else [1, 2])
      else (if c.mode = .both then [1, 2] else [1]) := by
  cases hm : c.mode <;> cases hs : c.handleSync <;>
    simp [publicPorts, dataPort, inputBase, hm, hs]

theorem portInputs_theta (c : Config) (theta : Nat → Option Nat)
    (sync : Nat → Option α) (t : Nat) :
    addressAt (portInputs c theta sync) (thetaPort c) t = theta t := by
  cases h : theta t <;> simp [addressAt, portInputs, h]

theorem portInputs_sync (c : Config) (theta : Nat → Option Nat)
    (sync : Nat → Option α) (t : Nat) (hs : c.handleSync = true) :
    syncAt (portInputs c theta sync) 1 t = sync t := by
  cases h : sync t <;> simp [syncAt, portInputs, thetaPort, inputBase, hs, h]

end Casper.Blocks.SincosFamily
