import CasperLean.Blocks.ComplexAddSubArithmetic

/-! Finite-register interpreter for the resolved m2025a SLX SID 6 circuit.
This is not Netlist.run. The adapter does not execute MATLAB/vendor validation. -/
namespace Casper.ComplexAddSub

structure RawConfig where
  bitWidth : Int
  addLatency : Int
  inputWidthA : Int
  inputWidthB : Int
  deriving DecidableEq, Repr

structure Config where
  width : Nat
  latency : Nat
  inputWidthA : Nat
  inputWidthB : Nat
  width_pos : 0 < width
  inputA_fits : width ≤ inputWidthA
  inputB_fits : width ≤ inputWidthB

inductive ConfigError where
  | nonpositiveBitWidth | negativeLatency | inputTooNarrowA | inputTooNarrowB
  deriving DecidableEq, Repr

/-- Explicit adapter diagnostic order; the source has no mask validation. -/
def resolve (p : RawConfig) : Except ConfigError Config :=
  if hw : 0 < p.bitWidth then
    if hl : 0 ≤ p.addLatency then
      if ha : p.bitWidth ≤ p.inputWidthA then
        if hb : p.bitWidth ≤ p.inputWidthB then
          .ok ⟨p.bitWidth.toNat, p.addLatency.toNat,
            p.inputWidthA.toNat, p.inputWidthB.toNat,
            by omega, by omega, by omega⟩
        else .error .inputTooNarrowB
      else .error .inputTooNarrowA
    else .error .negativeLatency
  else .error .nonpositiveBitWidth

def defaults : RawConfig := ⟨18, 2, 36, 36⟩

/-- Unsigned packed bit patterns. The source slices need not be disjoint. -/
abbrev Word (width : Nat) := Fin (2 ^ width)

structure Sample (c : Config) where
  a : Option (Word c.inputWidthA)
  b : Option (Word c.inputWidthB)

structure Components where
  ar : Int
  ai : Int
  br : Int
  bi : Int
  deriving DecidableEq, Repr

def highSigned (w m bits : Nat) : Int :=
  Fixed.ofBits true w ((bits / 2 ^ (m - w)) % 2 ^ w)

def lowSigned (w bits : Nat) : Int := Fixed.ofBits true w (bits % 2 ^ w)

def decodeInputs (c : Config) (a : Word c.inputWidthA) (b : Word c.inputWidthB) :
    Components :=
  ⟨highSigned c.width c.inputWidthA a.val, lowSigned c.width a.val,
   highSigned c.width c.inputWidthB b.val, lowSigned c.width b.val⟩

inductive Component where
  | ar | ai | br | bi
  deriving DecidableEq, Repr

inductive Lane where
  | add | sub | sub2 | add3
  deriving DecidableEq, Repr

inductive Operation where
  | addition | subtraction
  deriving DecidableEq, Repr

structure ArithmeticNode where
  lhs : Component
  rhs : Component
  operation : Operation
  deriving DecidableEq, Repr

structure Circuit where
  width : Nat
  arithmeticLatency : Nat
  conversionLatency : Nat
  arithmetic : Lane → ArithmeticNode
  plusReal : Lane
  plusImag : Lane
  minusReal : Lane
  minusImag : Lane

/-- Actual source operators and output wiring, including reversed subtraction. -/
def generate (c : Config) : Circuit where
  width := c.width
  arithmeticLatency := c.latency
  conversionLatency := c.latency
  arithmetic
    | .add => ⟨.ar, .br, .addition⟩
    | .sub => ⟨.br, .ar, .subtraction⟩
    | .sub2 => ⟨.ai, .bi, .subtraction⟩
    | .add3 => ⟨.ai, .bi, .addition⟩
  plusReal := .add
  plusImag := .sub2
  minusReal := .add3
  minusImag := .sub

def readComponent (x : Components) : Component → Int
  | .ar => x.ar | .ai => x.ai | .br => x.br | .bi => x.bi

def evalNode (x : Components) (n : ArithmeticNode) : Int :=
  match n.operation with
  | .addition => readComponent x n.lhs + readComponent x n.rhs
  | .subtraction => readComponent x n.lhs - readComponent x n.rhs

abbrev Lanes (α : Type) := Lane → α

def evalArithmetic (g : Circuit) (x : Components) : Lanes Int :=
  fun lane => evalNode x (g.arithmetic lane)

/-- Scale(-1) changes BP from W-1 to W; conversion drops exactly one bit. -/
def evalConversion (g : Circuit) (x : Lanes Int) : Lanes Nat :=
  fun lane => convertBits g.width (x lane)

structure Output where
  plus : Nat
  minus : Nat
  deriving DecidableEq, Repr

structure Format where
  width : Nat
  signed : Bool
  binaryPoint : Int
  deriving DecidableEq, Repr

def componentFormat (c : Config) : Format := ⟨c.width, true, (c.width : Int) - 1⟩
def arithmeticFormat (c : Config) : Format := ⟨c.width + 1, true, (c.width : Int) - 1⟩
def scaledFormat (c : Config) : Format := ⟨c.width + 1, true, c.width⟩
def outputFormat (c : Config) : Format := ⟨2 * c.width, false, 0⟩

structure PublicFrame where
  format : Format
  values : Output
  deriving DecidableEq, Repr

def evalPacking (g : Circuit) (x : Lanes Nat) : Output :=
  ⟨pack g.width (x g.plusReal) (x g.plusImag),
   pack g.width (x g.minusReal) (x g.minusImag)⟩

/-- Ghost identity, not an additional public port. -/
structure Tagged (α : Type) where
  origin : Nat
  value : α

def mapTag (f : α → β) (x : Tagged α) : Tagged β := ⟨x.origin, f x.value⟩

def ingress (c : Config) (t : Nat) (u : Sample c) : Option (Tagged (Lanes Int)) := do
  let a ← u.a
  let b ← u.b
  pure ⟨t, evalArithmetic (generate c) (decodeInputs c a b)⟩

/-- Exactly L registers; index zero is newest. -/
abbrev Registers (L : Nat) (α : Type) := Fin L → Option α

def emptyRegisters (L : Nat) : Registers L α := fun _ => none

def shiftRegisters (q : Registers L α) (x : Option α) : Registers L α :=
  fun i => if h : i.val = 0 then x else q ⟨i.val - 1, by omega⟩

def emitRegisters (L : Nat) (q : Registers L α) (x : Option α) : Option α :=
  if h : L = 0 then x else q ⟨L - 1, by omega⟩

def delayState (L : Nat) (input : Nat → Option α) : Nat → Registers L α
  | 0 => emptyRegisters L
  | t + 1 => shiftRegisters (delayState L input t) (input t)

def delayStream (L : Nat) (input : Nat → Option α) (t : Nat) : Option α :=
  emitRegisters L (delayState L input t) (input t)

structure State (c : Config) where
  arithmetic : Registers c.latency (Tagged (Lanes Int))
  conversion : Registers c.latency (Tagged (Lanes Nat))

def initialState (c : Config) : State c :=
  ⟨emptyRegisters c.latency, emptyRegisters c.latency⟩

/-- One clock transition; all four lanes of each bank advance together. -/
def step (c : Config) (t : Nat) (u : Sample c) (s : State c) :
    State c × Option (Tagged Output) :=
  let x := ingress c t u
  let y := (emitRegisters c.latency s.arithmetic x).map
    (mapTag (evalConversion (generate c)))
  let z := (emitRegisters c.latency s.conversion y).map
    (mapTag (evalPacking (generate c)))
  (⟨shiftRegisters s.arithmetic x, shiftRegisters s.conversion y⟩, z)

def runState (c : Config) (input : Nat → Sample c) : Nat → State c
  | 0 => initialState c
  | t + 1 => (step c t (input t) (runState c input t)).1

/-- Covered executable entry point: source-wired operations and finite state. -/
def run (c : Config) (input : Nat → Sample c) (t : Nat) : Option (Tagged Output) :=
  (step c t (input t) (runState c input t)).2

def publicRun (c : Config) (input : Nat → Sample c) (t : Nat) : Option Output :=
  (run c input t).map Tagged.value

/-- Both packed ports have the same fixed source metadata. -/
def typedRun (c : Config) (input : Nat → Sample c) (t : Nat) : Option PublicFrame :=
  (publicRun c input t).map (fun value => ⟨outputFormat c, value⟩)

/-- Independent direct formula. No generator, eval, step, or runner is called. -/
def contractValue (c : Config) (a : Word c.inputWidthA) (b : Word c.inputWidthB) : Output :=
  let ar := highSigned c.width c.inputWidthA a.val
  let ai := lowSigned c.width a.val
  let br := highSigned c.width c.inputWidthB b.val
  let bi := lowSigned c.width b.val
  let code := fun z : Int => (halfEven z % (2 : Int) ^ c.width).toNat
  ⟨code (ar + br) * 2 ^ c.width + code (ai - bi),
   code (ai + bi) * 2 ^ c.width + code (br - ar)⟩

def contractAt (c : Config) (t : Nat) (u : Sample c) : Option (Tagged Output) := do
  let a ← u.a
  let b ← u.b
  pure ⟨t, contractValue c a b⟩

def specification (c : Config) (input : Nat → Sample c) (t : Nat) :
    Option (Tagged Output) :=
  if 2 * c.latency ≤ t then contractAt c (t - 2 * c.latency) (input (t - 2 * c.latency))
  else none

def runPrefix (c : Config) (input : Nat → Sample c) (N : Nat) :
    Fin N → Option (Tagged Output) := fun i => run c input i.val

/-! The SID 6 graph, including both instances of each child. Child nodes use
their local SID suffix within the scope of the parent Reference SID. Ports
are one-based, including omitted Port attributes. The SLX is static. -/

inductive Device where
  | input (port width : Nat)
  | output (port width : Nat)
  | split (bits : Format)
  | full (op : Operation) (bits : Format) (latency : Nat)
  | scale (exponent : Int) (bits : Format)
  | roundEvenWrap (bits : Format) (latency : Nat)
  | join
  | slice (offset width : Nat)
  | reinterpret (bits : Format)
  | concat (lowWidth : Nat)

structure Wire where
  src : Nat
  srcPort : Nat
  dst : Nat
  dstPort : Nat

abbrev Nodes := List (Nat × Device)
abbrev Wires := List Wire

structure Graph where
  nodes : List (Nat × Nodes)
  wires : List (Nat × Wires)

def splitNodes (c : Config) (m : Nat) : Nodes :=
  [(1, .input 1 m), (2, .reinterpret (componentFormat c)), (3, .reinterpret (componentFormat c)),
   (4, .slice 0 c.width), (5, .slice (m - c.width) c.width),
   (6, .output 1 c.width), (7, .output 2 c.width)]

def packNodes (c : Config) : Nodes :=
  [(1, .input 1 c.width), (2, .input 2 c.width), (3, .concat c.width),
   (4, .reinterpret ⟨c.width, false, 0⟩), (5, .reinterpret ⟨c.width, false, 0⟩),
   (6, .output 1 (outputFormat c).width)]

def generatedNodes (c : Config) : List (Nat × Nodes) :=
  let g := generate c
  let arithmetic := fun lane => Device.full (g.arithmetic lane).operation
    (arithmeticFormat c) g.arithmeticLatency
  let scale := Device.scale (-1) (scaledFormat c)
  let convert := Device.roundEvenWrap (componentFormat c) g.conversionLatency
  let split := Device.split (componentFormat c)
  [(6, [(7, .input 1 c.inputWidthA), (8, .input 2 c.inputWidthB),
        (9, arithmetic .add), (10, arithmetic .sub), (11, arithmetic .sub2), (12, arithmetic .add3),
        (13, convert), (14, convert), (15, convert), (16, convert),
        (17, scale), (18, scale), (19, scale), (20, scale),
        (546, split), (547, split), (548, .join), (549, .join),
        (25, .output 1 (outputFormat c).width), (26, .output 2 (outputFormat c).width)]),
   (546, splitNodes c c.inputWidthA), (547, splitNodes c c.inputWidthB),
   (548, packNodes c), (549, packNodes c)]

def splitWires : Wires :=
  [⟨1,1,4,1⟩, ⟨1,1,5,1⟩, ⟨4,1,2,1⟩, ⟨5,1,3,1⟩, ⟨3,1,6,1⟩, ⟨2,1,7,1⟩]

def packWires : Wires :=
  [⟨1,1,5,1⟩, ⟨2,1,4,1⟩, ⟨5,1,3,1⟩, ⟨4,1,3,2⟩, ⟨3,1,6,1⟩]

def operandWire (dst port : Nat) : Component → Wire
  | .ar => ⟨546,1,dst,port⟩
  | .ai => ⟨546,2,dst,port⟩
  | .br => ⟨547,1,dst,port⟩
  | .bi => ⟨547,2,dst,port⟩

def converterSID : Lane → Nat
  | .add => 13 | .sub => 14 | .sub2 => 15 | .add3 => 16

def laneWires (g : Circuit) (lane : Lane) : Wires :=
  let n := g.arithmetic lane
  let sid := converterSID lane
  [operandWire (sid - 4) 1 n.lhs, operandWire (sid - 4) 2 n.rhs,
   ⟨sid - 4,1,sid + 4,1⟩, ⟨sid + 4,1,sid,1⟩]

def generatedWires (c : Config) : List (Nat × Wires) :=
  let g := generate c
  [(6, [⟨7,1,546,1⟩, ⟨8,1,547,1⟩] ++
       laneWires g .add ++ laneWires g .sub ++ laneWires g .sub2 ++ laneWires g .add3 ++
       [⟨converterSID g.plusReal,1,548,1⟩, ⟨converterSID g.plusImag,1,548,2⟩,
        ⟨converterSID g.minusReal,1,549,1⟩, ⟨converterSID g.minusImag,1,549,2⟩,
        ⟨548,1,25,1⟩, ⟨549,1,26,1⟩]),
   (546, splitWires), (547, splitWires), (548, packWires), (549, packWires)]

def generatedGraph (c : Config) : Graph := ⟨generatedNodes c, generatedWires c⟩

/-- Follow the actual drivers for one sample. The two register delays are
accounted for by the history theorem. Scale moves the binary point only.
A missing node or driver, or exhausting the traversal bound, yields none. -/
def Graph.read (g : Graph) (a b : Nat) : Nat → Nat → Nat → Nat → Option Int
  | 0, _, _, _ => none
  | fuel + 1, scope, sid, port => do
    let nodes ← g.nodes.lookup scope
    let node ← nodes.lookup sid
    let incoming := fun system dst pin => do
      let wires ← g.wires.lookup system
      let w ← wires.find? (fun e => e.dst == dst && e.dstPort == pin)
      g.read a b fuel system w.src w.srcPort
    let arg := incoming scope sid
    match node with
    | .input p _ =>
      if scope == 6 then some (if p == 1 then a else b)
      else incoming 6 scope p
    | .output .. => arg 1
    | .split _ => g.read a b fuel sid (if port == 1 then 6 else 7) 1
    | .join => g.read a b fuel sid 6 1
    | .full op _ _ =>
      let x ← arg 1
      let y ← arg 2
      return if op == .addition then x + y else x - y
    | .scale .. => arg 1
    | .roundEvenWrap fmt _ => return convertCode fmt.width (← arg 1)
    | .slice offset w => return ↑(((← arg 1).toNat / 2 ^ offset) % 2 ^ w)
    | .reinterpret fmt =>
      let x ← arg 1
      return if fmt.signed then Fixed.ofBits true fmt.width x.toNat else ↑(Fixed.toBits fmt.width x)
    | .concat w => return ↑(pack w (← arg 1).toNat (← arg 2).toNat)

/-- One traversal per public output. The longest path visits 15 devices. -/
def graphValue (c : Config) (a : Word c.inputWidthA) (b : Word c.inputWidthB) : Option Output := do
  let read := (generatedGraph c).read a.val b.val 15 6
  return ⟨(← read 25 1).toNat, (← read 26 1).toNat⟩

end Casper.ComplexAddSub
