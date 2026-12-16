import Std

/-!
The scalar, resolved fixed-point model of the pinned Datatype_Conv_Sine subsystem.
The source has no initializer or parameter rejection procedure. `resolveModel`
checks this model's explicit resolved-domain conditions; it does not predict
MATLAB or System Generator diagnostic behavior. Inherited type propagation,
primitive limits and physical register initialization remain external bridges.
-/
namespace Casper.DatatypeConvSine

structure RawConfig where
  thetaBits : Int
  fftBits : Int
  muxWidth : Int
  muxBinaryPoint : Int
  deriving DecidableEq, Repr

structure Config where
  thetaBits : Nat
  fftBits : Nat
  muxWidth : Nat
  muxBinaryPoint : Nat
  deriving DecidableEq, Repr

/-- The full-precision signed Mux9 type retains the constants' 20/17 format. -/
def Admissible (c : Config) : Prop :=
  0 < c.thetaBits ∧ 0 < c.fftBits ∧ 17 ≤ c.muxBinaryPoint ∧
  c.muxBinaryPoint + 3 ≤ c.muxWidth ∧ c.thetaBits ≤ c.muxWidth

instance instDecidableAdmissible (c : Config) : Decidable (Admissible c) := inferInstanceAs
  (Decidable (0 < c.thetaBits ∧ 0 < c.fftBits ∧ 17 ≤ c.muxBinaryPoint ∧
  c.muxBinaryPoint + 3 ≤ c.muxWidth ∧ c.thetaBits ≤ c.muxWidth))

def RawAdmissible (r : RawConfig) : Prop :=
  0 < r.thetaBits ∧ 0 < r.fftBits ∧ 17 ≤ r.muxBinaryPoint ∧
  r.muxBinaryPoint + 3 ≤ r.muxWidth ∧ r.thetaBits ≤ r.muxWidth

instance instDecidableRawAdmissible (r : RawConfig) : Decidable (RawAdmissible r) := inferInstanceAs
  (Decidable (0 < r.thetaBits ∧ 0 < r.fftBits ∧ 17 ≤ r.muxBinaryPoint ∧
  r.muxBinaryPoint + 3 ≤ r.muxWidth ∧ r.thetaBits ≤ r.muxWidth))

def RawConfig.toConfig (r : RawConfig) : Config :=
  ⟨r.thetaBits.toNat, r.fftBits.toNat, r.muxWidth.toNat,
    r.muxBinaryPoint.toNat⟩

def resolveModel (r : RawConfig) : Option Config :=
  if RawAdmissible r then some r.toConfig else none

/-- Saved mask values plus one explicitly chosen compatible inherited 20/17
    type. The source does not fix an input format or a Mux9 format default. -/
def nominalConfig : Config := ⟨17, 18, 20, 17⟩

/-- A legal resolved type exists for every pair of positive mask widths. -/
def productiveConfig (theta fft : Nat) : Config := ⟨theta, fft, theta + 20, 17⟩

def pow2 (n : Nat) : Nat := 2 ^ n
def scale (c : Config) : Int := (pow2 c.muxBinaryPoint : Int)

/-- Two's-complement decoding, with explicit modulo normalization. -/
def signedInteger (width bits : Nat) : Int :=
  let r := bits % pow2 width
  if r < pow2 (width - 1) then (r : Int) else (r : Int) - (pow2 width : Int)

structure InputFormat where
  width : Nat
  binaryPoint : Int
  signed : Bool
  deriving DecidableEq, Repr

def inputInteger (f : InputFormat) (bits : Nat) : Int :=
  if f.signed then signedInteger f.width bits else (bits % pow2 f.width : Nat)

/-- Exact left alignment after the external full-precision type is resolved.
    The precondition `f.binaryPoint ≤ c.muxBinaryPoint` excludes right shifting. -/
def alignInput (c : Config) (f : InputFormat) (bits : Nat) : Int :=
  inputInteger f bits * (pow2 ((c.muxBinaryPoint : Int) - f.binaryPoint).toNat : Int)

def CompatibleInput (c : Config) (f : InputFormat) : Prop :=
  0 < f.width ∧ f.binaryPoint ≤ (c.muxBinaryPoint : Int) ∧
  (f.width : Int) + ((c.muxBinaryPoint : Int) - f.binaryPoint) +
    (if f.signed then 0 else 1) ≤ (c.muxWidth : Int)

/-- Output value is `signedInteger width bits * 2^(-binaryPoint)` exactly. -/
structure Word where
  bits : Nat
  width : Nat
  binaryPoint : Nat
  signed : Bool
  deriving DecidableEq, Repr

def Word.integer (w : Word) : Int :=
  if w.signed then signedInteger w.width w.bits else (w.bits : Int)

def bit (b : Bool) : Nat := if b then 1 else 0

def relational17 (c : Config) (x : Int) : Bool := decide (x < -scale c)
def relational19 (c : Config) (x : Int) : Bool := decide (scale c < x)
def concat11 (above below : Bool) : Nat := 2 * bit above + bit below

/-- Mux9 data-port order is delayed input, negative one, positive one. -/
def select3 (selector : Nat) (delayed lower upper : Int) : Int :=
  if selector = 0 then delayed else
  if selector = 1 then lower else
  if selector = 2 then upper else 0

def mux9 (c : Config) (selector : Nat) (delayed : Int) : Int :=
  select3 selector delayed (-scale c) (scale c)

def encodeMux (c : Config) (x : Int) : Nat := (x % (pow2 c.muxWidth : Int)).toNat
def slice32 (c : Config) (raw : Nat) : Nat := (raw / pow2 (c.muxWidth - 1)) % 2
def slice34 (c : Config) (raw : Nat) : Nat := (raw / pow2 (c.muxWidth - 3)) % 8
def slice37 (c : Config) (raw : Nat) : Nat := raw % pow2 c.thetaBits
def relational18 (top : Nat) : Bool := decide (top = 1)
def constant27 (c : Config) : Nat := pow2 c.thetaBits - 1
def mux10 (c : Config) (correction : Bool) (low : Nat) : Nat :=
  if correction then constant27 c else low
def concat10 (c : Config) (sign low : Nat) : Nat := sign * pow2 c.thetaBits + low
def convert6 (c : Config) (packed : Nat) : Word :=
  ⟨packed % pow2 c.fftBits, c.fftBits, 0, true⟩
def reinterpret10 (c : Config) (w : Word) : Word :=
  { w with binaryPoint := c.fftBits - 1 }

structure Slices where
  raw : Nat
  sign : Nat
  top : Nat
  low : Nat
  deriving DecidableEq, Repr

def evalSlices (c : Config) (clipped : Int) : Slices :=
  let raw := encodeMux c clipped
  ⟨raw, slice32 c raw, slice34 c raw, slice37 c raw⟩

def evalPack (c : Config) (s : Slices) : Nat :=
  concat10 c s.sign (mux10 c (relational18 s.top) s.low)

def evalTail (c : Config) (clipped : Int) : Word :=
  reinterpret10 c (convert6 c (evalPack c (evalSlices c clipped)))

/-- Combinational evaluation after the three aligned one-clock registers. -/
def evalScalar (c : Config) (x : Int) : Word :=
  evalTail c (mux9 c (concat11 (relational19 c x) (relational17 c x)) x)

def evalFixedInput (c : Config) (f : InputFormat) (bits : Nat) : Word :=
  evalScalar c (alignInput c f bits)

/- Independent mathematical contract. It uses no executable node, stage,
   register, transition or evaluation function. -/
def minInteger (a b : Int) : Int := if a ≤ b then a else b
def maxInteger (a b : Int) : Int := if a ≤ b then b else a
def clippedSpec (c : Config) (x : Int) : Int :=
  maxInteger (-(pow2 c.muxBinaryPoint : Int))
    (minInteger x (pow2 c.muxBinaryPoint : Int))

def rawSpec (c : Config) (x : Int) : Nat :=
  (clippedSpec c x % (pow2 c.muxWidth : Int)).toNat

def packedSpec (c : Config) (x : Int) : Nat :=
  let r := rawSpec c x
  ((r / pow2 (c.muxWidth - 1)) % 2) * pow2 c.thetaBits +
    (if (r / pow2 (c.muxWidth - 3)) % 8 = 1
     then pow2 c.thetaBits - 1 else r % pow2 c.thetaBits)

def publicSpec (c : Config) (x : Int) : Word :=
  ⟨packedSpec c x % pow2 c.fftBits, c.fftBits, c.fftBits - 1, true⟩

structure TaggedInput where
  origin : Nat
  value : Int
  deriving DecidableEq, Repr

structure TaggedOutput where
  origin : Nat
  word : Word
  deriving DecidableEq, Repr

/-- Three physical register paths are represented separately. Origins are ghost
    annotations, not a source port. `none` is modeled absence, not HDL X/valid. -/
structure State where
  delay7 : Option TaggedInput
  relational17 : Option Bool
  relational19 : Option Bool
  deriving DecidableEq, Repr

def initialState : State := ⟨none, none, none⟩

def latch (c : Config) (t : Nat) (input : Option Int) : State :=
  ⟨input.map (fun x => ⟨t, x⟩), input.map (relational17 c),
    input.map (relational19 c)⟩

def emitStaged (c : Config) (s : State) : Option TaggedOutput :=
  match s.delay7, s.relational17, s.relational19 with
  | some d, some below, some above =>
    some ⟨d.origin, evalTail c (mux9 c (concat11 above below) d.value)⟩
  | _, _, _ => none

/- Static structural representation, transcribed from system_27.xml. The two
   scopes and the four scope-only slices are observational sinks. -/
structure Node where
  sid : Nat
  name : String
  kind : String
  latency : Nat
  deriving DecidableEq, Repr

def sourceNodes : List Node :=
  [⟨28,"In1","Inport",0⟩, ⟨29,"Concat10","Concat",0⟩,
   ⟨30,"Concat11","Concat",0⟩, ⟨31,"Constant26","Constant",0⟩,
   ⟨32,"Constant27","Constant",0⟩, ⟨33,"Constant28","Constant",0⟩,
   ⟨34,"Constant29","Constant",0⟩, ⟨35,"Convert6","Convert",0⟩,
   ⟨36,"Delay7","Delay",1⟩, ⟨37,"Mux10","Mux",0⟩,
   ⟨38,"Mux9","Mux",0⟩, ⟨39,"Reinterpret10","Reinterpret",0⟩,
   ⟨40,"Relational17","Relational",1⟩, ⟨41,"Relational18","Relational",0⟩,
   ⟨42,"Relational19","Relational",1⟩, ⟨43,"Scope19","Scope",0⟩,
   ⟨44,"Scope20","Scope",0⟩, ⟨45,"Slice32","Slice",0⟩,
   ⟨46,"Slice33","Slice",0⟩, ⟨47,"Slice34","Slice",0⟩,
   ⟨48,"Slice35","Slice",0⟩, ⟨49,"Slice36","Slice",0⟩,
   ⟨50,"Slice37","Slice",0⟩, ⟨51,"Slice38","Slice",0⟩,
   ⟨52,"out0","Outport",0⟩]

structure Wire where
  source : Nat
  destination : Nat
  port : Nat
  deriving DecidableEq, Repr

def sourceWires : List Wire :=
  [⟨34,38,3⟩, ⟨34,40,2⟩, ⟨40,30,2⟩, ⟨42,30,1⟩, ⟨30,38,1⟩,
   ⟨36,38,2⟩, ⟨33,38,4⟩, ⟨33,42,2⟩, ⟨38,44,5⟩, ⟨38,46,1⟩,
   ⟨38,51,1⟩, ⟨38,48,1⟩, ⟨38,49,1⟩, ⟨38,43,1⟩, ⟨38,50,1⟩,
   ⟨38,47,1⟩, ⟨38,45,1⟩, ⟨45,29,1⟩, ⟨47,41,1⟩, ⟨31,41,2⟩,
   ⟨41,37,1⟩, ⟨37,29,2⟩, ⟨50,37,2⟩, ⟨32,37,3⟩, ⟨29,35,1⟩,
   ⟨35,39,1⟩, ⟨39,43,2⟩, ⟨39,52,1⟩, ⟨48,44,1⟩, ⟨49,44,2⟩,
   ⟨51,44,3⟩, ⟨46,44,4⟩, ⟨28,36,1⟩, ⟨28,40,1⟩, ⟨28,42,1⟩]

def publicInputs : List String := ["In1"]
def publicOutputs : List String := ["out0"]
def controlPorts : List String := []
def maskParameters : List (String × Int) := [("theta_binary_bits",17), ("fft_bits",18)]
def registerNodes : List Nat := [36,40,42]
def sourceRevision : String := "a56efef5066d816749dc5829c07173ad4dae4bdf"
def catalogEntry : String := "casper_library_delays/Datatype_Conv_Sine"

inductive Signal where
  | integer : Int → Signal
  | bits : Nat → Signal
  | flag : Bool → Signal
  | word : Word → Signal
  deriving DecidableEq, Repr

def Signal.asInteger : Signal → Option Int
  | .integer x => some x
  | _ => none

def Signal.asBits : Signal → Option Nat
  | .bits x => some x
  | _ => none

def Signal.asFlag : Signal → Option Bool
  | .flag x => some x
  | _ => none

def Signal.asWord : Signal → Option Word
  | .word x => some x
  | _ => none

/-- The interpreter obtains every combinational input from the source wiring. -/
def driver (destination port : Nat) : Option Nat :=
  (sourceWires.find? (fun w => w.destination == destination && w.port == port)).map
    (fun w => w.source)

/-- Fuel bounds graph traversal, not clock operation. Every public path has
    depth at most ten; twelve levels cover every combinational path. Registered
    nodes read their stored values and do not traverse their current inputs.
    Scope blocks are sinks, hence they have no signal output. -/
def evalNode (c : Config) (s : State) (current : Option Int) :
    Nat → Nat → Option Signal
  | 0, _ => none
  | fuel + 1, sid =>
    let get := fun port => (driver sid port).bind (evalNode c s current fuel)
    match sid with
    | 28 => current.map Signal.integer
    | 29 => do
      let sign ← (← get 1).asBits
      let low ← (← get 2).asBits
      return .bits (concat10 c sign low)
    | 30 => do
      let above ← (← get 1).asFlag
      let below ← (← get 2).asFlag
      return .bits (concat11 above below)
    | 31 => some (.bits 1)
    | 32 => some (.bits (constant27 c))
    | 33 => some (.integer (scale c))
    | 34 => some (.integer (-scale c))
    | 35 => do
      let packed ← (← get 1).asBits
      return .word (convert6 c packed)
    | 36 => s.delay7.map (fun d => .integer d.value)
    | 37 => do
      let correction ← (← get 1).asFlag
      let low ← (← get 2).asBits
      let ones ← (← get 3).asBits
      return .bits (if correction then ones else low)
    | 38 => do
      let selector ← (← get 1).asBits
      let delayed ← (← get 2).asInteger
      let lower ← (← get 3).asInteger
      let upper ← (← get 4).asInteger
      return .integer (select3 selector delayed lower upper)
    | 39 => do
      let w ← (← get 1).asWord
      return .word (reinterpret10 c w)
    | 40 => s.relational17.map Signal.flag
    | 41 => do
      let top ← (← get 1).asBits
      let one ← (← get 2).asBits
      return .flag (decide (top = one))
    | 42 => s.relational19.map Signal.flag
    | 45 => do
      let x ← (← get 1).asInteger
      return .bits (slice32 c (encodeMux c x))
    | 46 => do
      let x ← (← get 1).asInteger
      return .bits (slice34 c (encodeMux c x))
    | 47 => do
      let x ← (← get 1).asInteger
      return .bits (slice34 c (encodeMux c x))
    | 48 => do
      let x ← (← get 1).asInteger
      return .bits ((encodeMux c x / pow2 (c.muxWidth - 1)) % 2)
    | 49 => do
      let x ← (← get 1).asInteger
      return .bits ((encodeMux c x / pow2 (c.muxWidth - 2)) % 2)
    | 50 => do
      let x ← (← get 1).asInteger
      return .bits (slice37 c (encodeMux c x))
    | 51 => do
      let x ← (← get 1).asInteger
      return .bits ((encodeMux c x / pow2 (c.muxWidth - 3)) % 2)
    | 52 => get 1
    | _ => none

def netlistOutput (c : Config) (s : State) (current : Option Int) : Option Word :=
  (evalNode c s current 12 52).bind Signal.asWord

def emit (c : Config) (s : State) (current : Option Int) : Option TaggedOutput := do
  let d ← s.delay7
  let w ← netlistOutput c s current
  return ⟨d.origin, w⟩

def registerPort (c : Config) (input : Option Int) (sid port : Nat) : Option Int :=
  ((driver sid port).bind (evalNode c initialState input 1)).bind Signal.asInteger

/-- Clock capture also follows the pinned graph, including the two comparator
    constant ports; it is not an independently assumed aligned-register model. -/
def latchGraph (c : Config) (t : Nat) (input : Option Int) : State :=
  ⟨(registerPort c input 36 1).map (fun x => ⟨t, x⟩),
   (do let x ← registerPort c input 40 1
       let lower ← registerPort c input 40 2
       return decide (x < lower)),
   (do let x ← registerPort c input 42 1
       let upper ← registerPort c input 42 2
       return decide (upper < x))⟩

def step (c : Config) (s : State) (t : Nat) (input : Option Int) :
    State × Option TaggedOutput :=
  (latchGraph c t input, emit c s input)

def stateAtFrom (c : Config) (start : State) (input : Nat → Option Int) : Nat → State
  | 0 => start
  | t + 1 => (step c (stateAtFrom c start input t) t (input t)).1

def stateAt (c : Config) (input : Nat → Option Int) : Nat → State :=
  stateAtFrom c initialState input

def run (c : Config) (input : Nat → Option Int) (t : Nat) : Option TaggedOutput :=
  (step c (stateAt c input t) t (input t)).2

/-- A finite-prefix runner uses the same clock-indexed execution as `run`. -/
def runPrefix (c : Config) (input : Nat → Option Int) (length : Nat) :
    List (Option TaggedOutput) :=
  (List.range length).map (run c input)

end Casper.DatatypeConvSine
