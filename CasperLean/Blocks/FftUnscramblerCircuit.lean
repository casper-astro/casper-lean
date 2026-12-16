import CasperLean.Blocks.SquareTransposer
import CasperLean.Blocks.ReorderFamilyCircuit

/-!
# Source-shaped FFT-unscrambler interpreter

The generated parent packs streams into one bus per lane, runs the accepted
square-transposer circuit, runs the accepted reorder circuit, then slices each
lane bus back into stream words. The public interface is stream-major. Floating
and fixed-point encodings are opaque bit strings here: the parent performs no
FFT arithmetic. Input words have the resolved integral complex-word width;
this includes odd widths arising from half-integral component-width scalars.

The synchronous Constant has no explicit source `const` argument. Its resolved
Boolean value is therefore an explicit parameter, not a proved vendor default.
The config resolver separately connects these structural values to the pinned
parent initializer. No theorem here asserts physical HDL correspondence.
-/

namespace Casper.FftUnscrambler

open Casper.Blocks

structure CircuitConfig where
  logLanes : Nat
  streams : Nat
  wordWidth : Nat
  async : Bool
  synchronousEnable : Bool
  reorder : ReorderFamily.Resolved

def complexWidth (c : CircuitConfig) : Nat := c.wordWidth

def laneCount (c : CircuitConfig) : Nat := SquareTransposer.laneCount c.logLanes

def busWidth (c : CircuitConfig) : Nat := complexWidth c * c.streams

/-- The exact parent-to-child dimension equalities required by source wiring. -/
structure ConfigCompatible (c : CircuitConfig) : Prop where
  lanes : c.reorder.lanes = laneCount c
  bits : c.reorder.raw.nBits.toNat = busWidth c

def radix (width : Nat) : Nat := 2 ^ width

/-- Low digit first arithmetic encoder; public packing reverses its input. -/
def packLow (width : Nat) : List Nat → Nat
  | [] => 0
  | word :: rest => word % radix width + radix width * packLow width rest

/-- Low digit first arithmetic decoder, using quotient and remainder. -/
def unpackLow (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | count + 1, bits => bits % radix width :: unpackLow width count (bits / radix width)

/-- The first source bus_create port occupies the most significant word. -/
def packMSB (width : Nat) (words : List Nat) : Nat := packLow width words.reverse

def unpackMSB (width count bits : Nat) : List Nat := (unpackLow width count bits).reverse

structure Input where
  data : Nat → Nat → Nat → Nat
  sync : Nat → Bool
  enable : Nat → Bool

def packedInput (c : CircuitConfig) (input : Input) (time lane : Nat) : Nat :=
  packMSB (complexWidth c) ((List.range c.streams).map (fun stream => input.data time stream lane))

def transposerInput (c : CircuitConfig) (input : Input) : SquareTransposer.CircuitInput Nat :=
  { data := packedInput c input, sync := input.sync, enable := input.enable }

def transposerAt (c : CircuitConfig) (input : Input) (time : Nat) :
    SquareTransposer.CircuitOutput Nat c.logLanes :=
  SquareTransposer.runAt c.logLanes c.async 0 (transposerInput c input) time

def laneIndex (c : CircuitConfig) (lane : Nat) : Fin (laneCount c) :=
  ⟨lane % laneCount c, Nat.mod_lt _ (SquareTransposer.laneCount_pos c.logLanes)⟩

def packedWord (c : CircuitConfig) (bits : Nat) : ReorderFamily.Word :=
  ⟨bits, busWidth c, false, 0⟩

def reorderInput (c : CircuitConfig) (input : Input) (time : Nat) : ReorderFamily.Input :=
  { sync := (transposerAt c input time).sync
    en := if c.async then (transposerAt c input time).valid.getD false else c.synchronousEnable
    data := fun lane => packedWord c ((transposerAt c input time).data (laneIndex c lane)) }

/-- Each output is an unsigned raw complex word with binary point zero. -/
def debusWord (c : CircuitConfig) (stream : Nat) (word : ReorderFamily.Word) :
    ReorderFamily.Word :=
  ⟨((unpackMSB (complexWidth c) c.streams word.bits)[stream]?).getD 0,
    complexWidth c, false, 0⟩

def decodeData (c : CircuitConfig) (words : List ReorderFamily.Word) :
    List ReorderFamily.Word :=
  (List.range c.streams).flatMap (fun stream => words.map (debusWord c stream))

structure Output where
  data : List ReorderFamily.Word
  sync : Bool
  valid : Option Bool
  deriving DecidableEq, Repr

def observe (c : CircuitConfig) (child : ReorderFamily.Output) : Output :=
  { data := decodeData c child.data
    sync := if c.async then child.syncOut && child.valid else child.syncOut
    valid := if c.async then some child.valid else none }

def reorderAt (c : CircuitConfig) (input : Input)
    (vendorInitial : Nat → ReorderFamily.LaneData) (time : Nat) : ReorderFamily.Output :=
  ReorderFamily.circuitAt c.reorder (reorderInput c input) vendorInitial time

/-- Actual composed circuit execution; it does not call the public specification. -/
def runAt (c : CircuitConfig) (input : Input)
    (vendorInitial : Nat → ReorderFamily.LaneData) (time : Nat) : Output :=
  observe c (reorderAt c input vendorInitial time)

/-- A named public data port, stream first and lane second. Its index in the
flat data-only public list is stream * laneCount + lane when compatible. -/
def publicLane (c : CircuitConfig) (input : Input)
    (vendorInitial : Nat → ReorderFamily.LaneData) (time stream lane : Nat) : ReorderFamily.Word :=
  debusWord c stream (((reorderAt c input vendorInitial time).data[lane]?).getD (packedWord c 0))

def runPrefix (c : CircuitConfig) (input : Input)
    (vendorInitial : Nat → ReorderFamily.LaneData) (length : Nat) : List Output :=
  (List.range length).map (runAt c input vendorInitial)

inductive PublicValue where
  | control (value : Bool)
  | word (value : ReorderFamily.Word)
  deriving DecidableEq, Repr

def publicValues (output : Output) : List PublicValue :=
  [.control output.sync] ++ output.data.map PublicValue.word ++
    (output.valid.toList.map PublicValue.control)

end Casper.FftUnscrambler
