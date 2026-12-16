import CasperLean.Blocks.BiRealUnscr4xArithmetic
import CasperLean.Blocks.BiRealUnscr4xControls
import CasperLean.Blocks.ReorderFamilyContract
import CasperLean.Blocks.MirrorSpectrumFullContract

/-! Source-shaped composed clock interpreter. Reorder RAM/counter machines are
the accepted executable children. The parent contains no guessed frame-sort
operator. All buses are present at every clock; provenance absence records
startup cells and is not a physical valid signal. -/
namespace Casper.BiRealUnscr4x

abbrev Stream := Fin 4
structure Inputs where
  sync : Nat → Bool
  en : Nat → Bool
  even : Nat → Nat
  odd : Nat → Nat

def busWidth (c : Config) : Nat := (packedWidth c.raw).toNat
def busWord (c : Config) (bits : Nat) : Casper.ReorderFamily.Word :=
  ⟨bits % 2 ^ busWidth c, busWidth c, false, 0⟩
def zeroMemory (c : Config) : Nat → Casper.ReorderFamily.LaneData :=
  fun _ _ => busWord c 0
def inputEnable (c : Config) (x : Inputs) (t : Nat) : Bool :=
  if asynchronous c.raw then x.en t else true
def reorderInput (c : Config) (x : Inputs) (odd : Bool) (t : Nat) : Casper.ReorderFamily.Input :=
  ⟨x.sync t, inputEnable c x t, fun _ => busWord c (if odd then x.odd t else x.even t)⟩
def reorderBits (c : Config) (w : Casper.ReorderFamily.WireTrace) (lane t : Nat) : Nat :=
  ((w.output t).data[lane]?.getD (busWord c 0)).bits

structure FrontWires where
  even : Casper.ReorderFamily.WireTrace
  odd : Casper.ReorderFamily.WireTrace

def front (c : Config) (x : Inputs) : FrontWires :=
  ⟨Casper.ReorderFamily.executionWires c.even (reorderInput c x false) (zeroMemory c),
   Casper.ReorderFamily.executionWires c.odd (reorderInput c x true) (zeroMemory c)⟩

def counterReset (c : Config) (f : FrontWires) (t : Nat) : Bool :=
  if asynchronous c.raw then (f.even.output t).syncOut && (f.even.output t).valid
  else (f.even.output t).syncOut
def counterEnable (c : Config) (f : FrontWires) (t : Nat) : Bool :=
  if asynchronous c.raw then (f.even.output t).valid else true
def oddEnable (c : Config) (f : FrontWires) (t : Nat) : Bool :=
  if asynchronous c.raw then (f.odd.output t).valid else true

inductive Operand where
  | even | delayedOdd
  deriving DecidableEq, Repr
inductive Compare where
  | zero | half
  deriving DecidableEq, Repr
structure MuxPath where
  compare : Compare
  low : Operand
  high : Operand
  register : Nat
  deriving DecidableEq, Repr

/-- The four actual r0/r1 and even/d0 operand connections, not an ideal FFT map. -/
def muxPath (k : Stream) : MuxPath :=
  if k.val = 0 then ⟨.half, .even, .delayedOdd, 1⟩
  else if k.val = 1 then ⟨.zero, .delayedOdd, .even, 1⟩
  else if k.val = 2 then ⟨.zero, .even, .delayedOdd, 1⟩
  else ⟨.half, .delayedOdd, .even, 1⟩

structure MuxWires where
  oddDelay : Nat → Nat
  count : Nat → Nat
  mux : Nat → Stream → Nat

def readOperand (f : FrontWires) (c : Config) (oddDelayed : Nat → Nat)
    (operand : Operand) (t : Nat) : Nat :=
  match operand with
  | .even => reorderBits c f.even 0 t
  | .delayedOdd => oddDelayed t
def selector (c : Config) (count : Nat → Nat) (kind : Compare) (t : Nat) : Bool :=
  match kind with
  | .zero => count t == 0
  | .half => count t == halfSize c.raw
def runMux (c : Config) (f : FrontWires) (oddDelayed count : Nat → Nat)
    (path : MuxPath) (t : Nat) : Nat :=
  Controls.tap path.register 0 (fun s =>
    readOperand f c oddDelayed (if selector c count path.compare s then path.high else path.low) s) t
def muxes (c : Config) (f : FrontWires) : MuxWires :=
  let oddDelayed := Controls.holdDelay 1 0 (oddEnable c f) (reorderBits c f.odd 0)
  let count := Controls.counter c.raw.fftSize.toNat (counterReset c f) (counterEnable c f)
  ⟨oddDelayed, count, fun t k => runMux c f oddDelayed count (muxPath k) t⟩

def childLatency (c : Config) : Nat := c.hilbert.addLatency + c.hilbert.convLatency
def arithmeticPipe (c : Config) (a b : Nat → Nat) (t : Nat) : Nat × Nat :=
  Controls.tap c.hilbert.convLatency (0, 0)
    (Controls.tap c.hilbert.addLatency (0, 0) (fun s => hilbertPair c.hilbert (a s) (b s))) t

structure HilbertWires where
  first : Nat → Nat × Nat
  second : Nat → Nat × Nat
  misc : Nat → Bool
  enable : Nat → Bool
  firstFanout : Nat → Nat × Nat
  secondFanout : Nat → Nat × Nat

def hilberts (c : Config) (f : FrontWires) (m : MuxWires) : HilbertWires :=
  let first := arithmeticPipe c (fun t => m.mux t 0) (fun t => m.mux t 1)
  let second := arithmeticPipe c (fun t => m.mux t 2) (fun t => m.mux t 3)
  let misc := Controls.tap (childLatency c) false (Controls.tap 1 false (fun t => (f.even.output t).valid))
  ⟨first, second, misc, Controls.tap 1 false misc,
   if asynchronous c.raw then Controls.tap 1 (0, 0) first else first,
   if asynchronous c.raw then Controls.tap 1 (0, 0) second else second⟩

def halfEnable (c : Config) (h : HilbertWires) (t : Nat) : Bool :=
  if asynchronous c.raw then h.enable t else true
def shiftedSync (c : Config) (f : FrontWires) : Nat → Bool :=
  Controls.tap (syncPipelineLatency c.raw).toNat false (fun t => (f.even.output t).syncOut)
def delayedSync (c : Config) (f : FrontWires) (h : HilbertWires) : Nat → Bool :=
  if 52 < halfSize c.raw then
    Controls.syncCountdown (halfSize c.raw) (shiftedSync c f) (halfEnable c h)
  else Controls.holdDelay (halfSize c.raw) false (halfEnable c h) (shiftedSync c f)

structure DelayWires where
  first : Nat → Nat × Nat
  sync : Nat → Bool
  unqualifiedSync : Nat → Bool

def delays (c : Config) (f : FrontWires) (h : HilbertWires) : DelayWires :=
  let sd := delayedSync c f h
  ⟨Controls.holdDelay (halfSize c.raw) (0, 0) (halfEnable c h) h.firstFanout,
   fun t => if asynchronous c.raw then sd t && h.enable t else sd t,
   sd⟩

def directBus (d : DelayWires) (h : HilbertWires) (k : Stream) (t : Nat) : Nat :=
  if k.val = 0 then (d.first t).1 else if k.val = 1 then (d.first t).2
  else if k.val = 2 then (h.secondFanout t).1 else (h.secondFanout t).2

def reverseInput (c : Config) (d : DelayWires) (h : HilbertWires) (t : Nat) : Casper.ReorderFamily.Input :=
  ⟨d.sync t, halfEnable c h t, fun k => busWord c
    (if k = 0 then (d.first t).1 else if k = 1 then (d.first t).2
     else if k = 2 then (h.secondFanout t).1 else (h.secondFanout t).2)⟩

def reverseWires (c : Config) (d : DelayWires) (h : HilbertWires) : Casper.ReorderFamily.WireTrace :=
  Casper.ReorderFamily.executionWires c.output (reverseInput c d h) (zeroMemory c)
def reverseEnable (c : Config) (r : Casper.ReorderFamily.WireTrace) (t : Nat) : Bool :=
  if asynchronous c.raw then (r.output t).valid else true
def mirrorInputs (c : Config) (d : DelayWires) (h : HilbertWires)
    (r : Casper.ReorderFamily.WireTrace) : CasperLean.MirrorSpectrumFull.Inputs :=
  { sync := d.sync, en := h.enable,
    direct := fun t k => directBus d h k t,
    reordered := fun t k => Controls.holdDelay 1 0 (reverseEnable c r)
      (reorderBits c r k.val) t }
def mirrorWidths (c : Config) : CasperLean.MirrorSpectrumFull.InputWidths :=
  ⟨fun _ => busWidth c, fun _ => busWidth c⟩

structure Wires where
  front : FrontWires
  muxes : MuxWires
  hilberts : HilbertWires
  delays : DelayWires
  reverse : Casper.ReorderFamily.WireTrace
  outputs : Nat → CasperLean.MirrorSpectrumFull.Outputs

def executeFront (c : Config) (f : FrontWires) (m : MuxWires) (h : HilbertWires)
    (d : DelayWires) (r : Casper.ReorderFamily.WireTrace) : Wires :=
  ⟨f, m, h, d, r,
   CasperLean.MirrorSpectrumFull.run c.mirror (mirrorWidths c) (mirrorInputs c d h r)⟩
def executeDelay (c : Config) (f : FrontWires) (m : MuxWires) (h : HilbertWires) : Wires :=
  let d := delays c f h
  executeFront c f m h d (reverseWires c d h)
def executeMux (c : Config) (f : FrontWires) : Wires :=
  let m := muxes c f
  executeDelay c f m (hilberts c f m)
def execute (c : Config) (x : Inputs) : Wires := executeMux c (front c x)
def run (c : Config) (x : Inputs) (t : Nat) : CasperLean.MirrorSpectrumFull.Outputs :=
  (execute c x).outputs t

inductive Result where
  | unchanged | maskError | empty
  | outside (reason : Boundary)
  | output (value : CasperLean.MirrorSpectrumFull.Outputs)
def runResolved (r : RawConfig) (x : Inputs) (t : Nat) : Result :=
  match compile r with
  | .unchanged => .unchanged
  | .maskError => .maskError
  | .empty => .empty
  | .outside why => .outside why
  | .live c => .output (run c x t)

theorem mux_source_connections :
    muxPath 0 = ⟨.half, .even, .delayedOdd, 1⟩ ∧
    muxPath 1 = ⟨.zero, .delayedOdd, .even, 1⟩ ∧
    muxPath 2 = ⟨.zero, .even, .delayedOdd, 1⟩ ∧
    muxPath 3 = ⟨.half, .delayedOdd, .even, 1⟩ := by decide

theorem execute_components (c : Config) (x : Inputs) :
    (execute c x).front = front c x ∧
    (execute c x).muxes = muxes c (front c x) ∧
    (execute c x).hilberts = hilberts c (front c x) (muxes c (front c x)) := by
  exact ⟨rfl, rfl, rfl⟩


/-! ## Generated parent graph

This is the complete successful parent drawing at the fixed source pin. The
three reorder, two Hilbert, two half-frame-delay and mirror cells are subsystem
instances with the exact parent-side ports; their internal implementations are
the imported child contracts. Explicit cell inventories are independent of edge
incidence, so a zero-input constant, a terminator, or a zero-port cell cannot be
silently dropped by constructing the inventory from the wires. This parent has
no zero-port cell in either mode. Saved-child repair and callback scheduling
precede this successful drawing and are not added as fictitious hardware cells.
-/
inductive GraphNode where
  | sync | even | odd | sync_out | pol1_out | pol2_out | pol3_out | pol4_out
  | reorder_even | reorder_odd | t0 | t1 | t2 | count | c0 | r0
  | c1 | r1 | d0 | d2 | mux0 | mux1 | mux2 | mux3
  | sync_delay | hilbert0 | hilbert1 | delay0 | delay1 | mirror_spectrum | reorder_out | t3
  | t4 | d3 | d4 | d5 | d6 | en | dvalid | l0
  | d1 | l1 | den0 | den1 | den2 | den3 | den4 | den5
  | dd0 | dd1 | dd2 | dd3 | dd4 | dd5 | en_even | en_odd
  | en_out
  deriving DecidableEq, Repr

def graphNodeName : GraphNode → String
  | .sync => "sync"
  | .even => "even"
  | .odd => "odd"
  | .sync_out => "sync_out"
  | .pol1_out => "pol1_out"
  | .pol2_out => "pol2_out"
  | .pol3_out => "pol3_out"
  | .pol4_out => "pol4_out"
  | .reorder_even => "reorder_even"
  | .reorder_odd => "reorder_odd"
  | .t0 => "t0"
  | .t1 => "t1"
  | .t2 => "t2"
  | .count => "count"
  | .c0 => "c0"
  | .r0 => "r0"
  | .c1 => "c1"
  | .r1 => "r1"
  | .d0 => "d0"
  | .d2 => "d2"
  | .mux0 => "mux0"
  | .mux1 => "mux1"
  | .mux2 => "mux2"
  | .mux3 => "mux3"
  | .sync_delay => "sync_delay"
  | .hilbert0 => "hilbert0"
  | .hilbert1 => "hilbert1"
  | .delay0 => "delay0"
  | .delay1 => "delay1"
  | .mirror_spectrum => "mirror_spectrum"
  | .reorder_out => "reorder_out"
  | .t3 => "t3"
  | .t4 => "t4"
  | .d3 => "d3"
  | .d4 => "d4"
  | .d5 => "d5"
  | .d6 => "d6"
  | .en => "en"
  | .dvalid => "dvalid"
  | .l0 => "l0"
  | .d1 => "d1"
  | .l1 => "l1"
  | .den0 => "den0"
  | .den1 => "den1"
  | .den2 => "den2"
  | .den3 => "den3"
  | .den4 => "den4"
  | .den5 => "den5"
  | .dd0 => "dd0"
  | .dd1 => "dd1"
  | .dd2 => "dd2"
  | .dd3 => "dd3"
  | .dd4 => "dd4"
  | .dd5 => "dd5"
  | .en_even => "en_even"
  | .en_odd => "en_odd"
  | .en_out => "en_out"

structure GraphWire where
  source : GraphNode
  sourcePort : Nat
  target : GraphNode
  targetPort : Nat
  deriving DecidableEq, Repr

def commonGraphNodes : List GraphNode :=
  [.sync, .even, .odd, .sync_out, .pol1_out, .pol2_out, .pol3_out, .pol4_out, .reorder_even, .reorder_odd, .t0, .t1, .t2, .count, .c0, .r0, .c1, .r1, .d0, .d2, .mux0, .mux1, .mux2, .mux3, .sync_delay, .hilbert0, .hilbert1, .delay0, .delay1, .mirror_spectrum, .reorder_out, .t3, .t4, .d3, .d4, .d5, .d6]

def asyncGraphNodes : List GraphNode :=
  [.en, .dvalid, .l0, .d1, .l1, .den0, .den1, .den2, .den3, .den4, .den5, .dd0, .dd1, .dd2, .dd3, .dd4, .dd5]

def syncGraphNodes : List GraphNode :=
  [.en_even, .en_odd, .en_out]

/-- Actual placements, including constant and terminating cells. -/
def generatedNodes (r : RawConfig) : List GraphNode :=
  commonGraphNodes ++ if asynchronous r then asyncGraphNodes else syncGraphNodes

/-- Independent inventory predicate; it does not use `generatedNodes` or wires. -/
def NodeRequired (r : RawConfig) : GraphNode → Prop
  | .en | .dvalid | .l0 | .d1 | .l1 | .den0 | .den1 | .den2 | .den3 | .den4 | .den5 | .dd0 | .dd1 | .dd2 | .dd3 | .dd4 | .dd5 => asynchronous r = true
  | .en_even | .en_odd | .en_out => asynchronous r = false
  | _ => True

def graphInputArity (r : RawConfig) : GraphNode → Nat
  | .sync | .even | .odd | .en | .c0 | .c1 | .en_even | .en_odd | .en_out => 0
  | .reorder_even | .reorder_odd | .mux0 | .mux1 | .mux2 | .mux3 => 3
  | .reorder_out => 6
  | .r0 | .r1 | .l0 | .l1 => 2
  | .hilbert0 | .hilbert1 => if asynchronous r then 3 else 2
  | .mirror_spectrum => if asynchronous r then 10 else 9
  | .count | .d0 | .sync_delay | .delay0 | .delay1 | .d3 | .d4 | .d5 | .d6 =>
      if asynchronous r then 2 else 1
  | _ => 1

def graphOutputArity (r : RawConfig) : GraphNode → Nat
  | .sync_out | .pol1_out | .pol2_out | .pol3_out | .pol4_out | .dvalid
  | .t0 | .t1 | .t2 | .t3 | .t4 => 0
  | .reorder_even | .reorder_odd => 3
  | .reorder_out => 6
  | .hilbert0 | .hilbert1 => if asynchronous r then 3 else 2
  | .mirror_spectrum => if asynchronous r then 6 else 5
  | _ => 1

def commonGraphWires : List GraphWire :=
  [
    ⟨.even, 1, .reorder_even, 3⟩,
    ⟨.sync, 1, .reorder_even, 1⟩,
    ⟨.odd, 1, .reorder_odd, 3⟩,
    ⟨.sync, 1, .reorder_odd, 1⟩,
    ⟨.reorder_odd, 1, .t0, 1⟩,
    ⟨.reorder_odd, 2, .t1, 1⟩,
    ⟨.reorder_even, 2, .t2, 1⟩,
    ⟨.c0, 1, .r0, 1⟩,
    ⟨.count, 1, .r0, 2⟩,
    ⟨.c1, 1, .r1, 2⟩,
    ⟨.count, 1, .r1, 1⟩,
    ⟨.reorder_odd, 3, .d0, 1⟩,
    ⟨.reorder_even, 1, .d2, 1⟩,
    ⟨.r0, 1, .mux0, 1⟩,
    ⟨.r0, 1, .mux3, 1⟩,
    ⟨.r1, 1, .mux1, 1⟩,
    ⟨.r1, 1, .mux2, 1⟩,
    ⟨.reorder_even, 3, .mux0, 2⟩,
    ⟨.reorder_even, 3, .mux1, 3⟩,
    ⟨.reorder_even, 3, .mux2, 2⟩,
    ⟨.reorder_even, 3, .mux3, 3⟩,
    ⟨.d0, 1, .mux0, 3⟩,
    ⟨.d0, 1, .mux1, 2⟩,
    ⟨.d0, 1, .mux2, 3⟩,
    ⟨.d0, 1, .mux3, 2⟩,
    ⟨.d2, 1, .sync_delay, 1⟩,
    ⟨.mux0, 1, .hilbert0, 1⟩,
    ⟨.mux1, 1, .hilbert0, 2⟩,
    ⟨.mux2, 1, .hilbert1, 1⟩,
    ⟨.mux3, 1, .hilbert1, 2⟩,
    ⟨.delay0, 1, .mirror_spectrum, 2⟩,
    ⟨.delay1, 1, .mirror_spectrum, 4⟩,
    ⟨.mirror_spectrum, 1, .sync_out, 1⟩,
    ⟨.mirror_spectrum, 2, .pol1_out, 1⟩,
    ⟨.mirror_spectrum, 3, .pol2_out, 1⟩,
    ⟨.mirror_spectrum, 4, .pol3_out, 1⟩,
    ⟨.mirror_spectrum, 5, .pol4_out, 1⟩,
    ⟨.delay0, 1, .reorder_out, 3⟩,
    ⟨.delay1, 1, .reorder_out, 4⟩,
    ⟨.reorder_out, 1, .t3, 1⟩,
    ⟨.reorder_out, 2, .t4, 1⟩,
    ⟨.reorder_out, 3, .d3, 1⟩,
    ⟨.reorder_out, 4, .d4, 1⟩,
    ⟨.reorder_out, 5, .d5, 1⟩,
    ⟨.reorder_out, 6, .d6, 1⟩,
    ⟨.d3, 1, .mirror_spectrum, 3⟩,
    ⟨.d4, 1, .mirror_spectrum, 5⟩,
    ⟨.d5, 1, .mirror_spectrum, 7⟩,
    ⟨.d6, 1, .mirror_spectrum, 9⟩]

def asyncGraphWires : List GraphWire :=
  [
    ⟨.en, 1, .reorder_even, 2⟩,
    ⟨.en, 1, .reorder_odd, 2⟩,
    ⟨.reorder_even, 1, .l0, 1⟩,
    ⟨.reorder_even, 2, .l0, 2⟩,
    ⟨.l0, 1, .count, 1⟩,
    ⟨.reorder_even, 2, .count, 2⟩,
    ⟨.reorder_even, 2, .d1, 1⟩,
    ⟨.reorder_odd, 2, .d0, 2⟩,
    ⟨.sync_delay, 1, .l1, 1⟩,
    ⟨.d1, 1, .hilbert0, 3⟩,
    ⟨.d1, 1, .hilbert1, 3⟩,
    ⟨.hilbert0, 3, .den0, 1⟩,
    ⟨.den0, 1, .sync_delay, 2⟩,
    ⟨.hilbert0, 3, .den1, 1⟩,
    ⟨.den1, 1, .l1, 2⟩,
    ⟨.hilbert0, 3, .den2, 1⟩,
    ⟨.hilbert0, 3, .den3, 1⟩,
    ⟨.hilbert1, 3, .den4, 1⟩,
    ⟨.hilbert1, 3, .den5, 1⟩,
    ⟨.hilbert0, 1, .dd0, 1⟩,
    ⟨.hilbert0, 2, .dd1, 1⟩,
    ⟨.hilbert1, 1, .dd2, 1⟩,
    ⟨.hilbert1, 2, .dd3, 1⟩,
    ⟨.hilbert1, 1, .dd4, 1⟩,
    ⟨.hilbert1, 2, .dd5, 1⟩,
    ⟨.dd0, 1, .delay0, 1⟩,
    ⟨.dd1, 1, .delay1, 1⟩,
    ⟨.den2, 1, .delay0, 2⟩,
    ⟨.den3, 1, .delay1, 2⟩,
    ⟨.dd2, 1, .mirror_spectrum, 6⟩,
    ⟨.dd3, 1, .mirror_spectrum, 8⟩,
    ⟨.l1, 1, .mirror_spectrum, 1⟩,
    ⟨.den4, 1, .mirror_spectrum, 10⟩,
    ⟨.mirror_spectrum, 6, .dvalid, 1⟩,
    ⟨.dd4, 1, .reorder_out, 5⟩,
    ⟨.dd5, 1, .reorder_out, 6⟩,
    ⟨.l1, 1, .reorder_out, 1⟩,
    ⟨.den5, 1, .reorder_out, 2⟩,
    ⟨.reorder_out, 2, .d3, 2⟩,
    ⟨.reorder_out, 2, .d4, 2⟩,
    ⟨.reorder_out, 2, .d5, 2⟩,
    ⟨.reorder_out, 2, .d6, 2⟩]

def syncGraphWires : List GraphWire :=
  [
    ⟨.en_even, 1, .reorder_even, 2⟩,
    ⟨.en_odd, 1, .reorder_odd, 2⟩,
    ⟨.reorder_even, 1, .count, 1⟩,
    ⟨.hilbert0, 1, .delay0, 1⟩,
    ⟨.hilbert0, 2, .delay1, 1⟩,
    ⟨.hilbert1, 1, .mirror_spectrum, 6⟩,
    ⟨.hilbert1, 2, .mirror_spectrum, 8⟩,
    ⟨.sync_delay, 1, .mirror_spectrum, 1⟩,
    ⟨.hilbert1, 1, .reorder_out, 5⟩,
    ⟨.hilbert1, 2, .reorder_out, 6⟩,
    ⟨.sync_delay, 1, .reorder_out, 1⟩,
    ⟨.en_out, 1, .reorder_out, 2⟩]

/-- Every `add_line` in the completed parent, with the four loop iterations
for d3..d6 expanded. No implicit external driver is assumed. -/
def generatedWires (r : RawConfig) : List GraphWire :=
  commonGraphWires ++ if asynchronous r then asyncGraphWires else syncGraphWires

def GraphWire.PortsValid (r : RawConfig) (w : GraphWire) : Prop :=
  0 < w.sourcePort ∧ w.sourcePort ≤ graphOutputArity r w.source ∧
  0 < w.targetPort ∧ w.targetPort ≤ graphInputArity r w.target

def publicOutputNode : String → Option GraphNode
  | "sync_out" => some .sync_out
  | "pol1_out" => some .pol1_out
  | "pol2_out" => some .pol2_out
  | "pol3_out" => some .pol3_out
  | "pol4_out" => some .pol4_out
  | "dvalid" => some .dvalid
  | _ => none

def generatedLatency (r : RawConfig) : GraphNode → Option Int
  | .d2 => some (syncPipelineLatency r)
  | .d0 | .d1 | .d3 | .d4 | .d5 | .d6
  | .dd0 | .dd1 | .dd2 | .dd3 | .dd4 | .dd5
  | .den0 | .den1 | .den2 | .den3 | .den4 | .den5
  | .mux0 | .mux1 | .mux2 | .mux3 => some 1
  | .r0 | .r1 | .l0 | .l1 => some 0
  | _ => none

def generatedReorder (r : RawConfig) : GraphNode → Option Casper.ReorderFamily.RawConfig
  | .reorder_even => some (reorderRaw r .even)
  | .reorder_odd => some (reorderRaw r .odd)
  | .reorder_out => some (reorderRaw r .output)
  | _ => none

def generatedHilbert (r : RawConfig) : GraphNode → Option Casper.Blocks.HilbertFamily.Parameters
  | .hilbert0 | .hilbert1 => some (hilbertRaw r)
  | _ => none

def generatedMirror (r : RawConfig) : GraphNode → Option CasperLean.MirrorSpectrumFull.RawConfig
  | .mirror_spectrum => some (mirrorRaw r)
  | _ => none

inductive DelayBackend where
  | srl | bram | syncCounter
  deriving DecidableEq, Repr

structure GeneratedDelay where
  backend : DelayBackend
  depth : Nat
  bramLatency : Option Int
  async : Bool
  deriving DecidableEq, Repr

/-- Both half-frame children use the selected backend and the forwarded parent
latency; the separate sync delay follows its own long-delay threshold. -/
def generatedDelay (r : RawConfig) : GraphNode → Option GeneratedDelay
  | .delay0 | .delay1 => some
      ⟨if usesBram r then .bram else .srl, halfSize r,
        if usesBram r then some (delayBramLatency r) else none, asynchronous r⟩
  | .sync_delay => some
      ⟨if 52 < halfSize r then .syncCounter else .srl, halfSize r, none, asynchronous r⟩
  | _ => none

def graphMuxNode (k : Stream) : GraphNode :=
  if k.val = 0 then .mux0 else if k.val = 1 then .mux1
  else if k.val = 2 then .mux2 else .mux3
def graphCompareNode : Compare → GraphNode
  | .zero => .r1
  | .half => .r0
def graphOperandNode : Operand → GraphNode
  | .even => .reorder_even
  | .delayedOdd => .d0
def graphOperandPort : Operand → Nat
  | .even => 3
  | .delayedOdd => 1

structure GeneratedGraph where
  nodes : List GraphNode
  wires : List GraphWire
  deriving Repr

def generatedGraph (c : Config) : GeneratedGraph :=
  ⟨generatedNodes c.raw, generatedWires c.raw⟩

/-- An explicit parent-level route to each public output. Subsystem-internal
routes are supplied by the corresponding child contracts. -/
def publicOutputPath (r : RawConfig) (name : String) : List GraphNode :=
  if name = "sync_out" then
    [.sync, .reorder_even, .d2, .sync_delay] ++
      (if asynchronous r then [.l1] else []) ++ [.mirror_spectrum, .sync_out]
  else if name = "dvalid" then
    [.en, .reorder_even, .d1, .hilbert1, .den4, .mirror_spectrum, .dvalid]
  else if name = "pol1_out" then
    [.even, .reorder_even, .mux0, .hilbert0] ++
      (if asynchronous r then [.dd0] else []) ++ [.delay0, .mirror_spectrum, .pol1_out]
  else if name = "pol2_out" then
    [.even, .reorder_even, .mux1, .hilbert0] ++
      (if asynchronous r then [.dd1] else []) ++ [.delay1, .mirror_spectrum, .pol2_out]
  else if name = "pol3_out" then
    [.even, .reorder_even, .mux2, .hilbert1] ++
      (if asynchronous r then [.dd2] else []) ++ [.mirror_spectrum, .pol3_out]
  else if name = "pol4_out" then
    [.even, .reorder_even, .mux3, .hilbert1] ++
      (if asynchronous r then [.dd3] else []) ++ [.mirror_spectrum, .pol4_out]
  else
    []

def publicOutputOrigin (name : String) : GraphNode :=
  if name = "sync_out" then .sync else if name = "dvalid" then .en else .even

def PathConnected (r : RawConfig) (path : List GraphNode) : Prop :=
  path ≠ [] ∧ ∀ edge ∈ path.zip path.tail,
    ∃ w ∈ generatedWires r, w.source = edge.1 ∧ w.target = edge.2

/-! ### Nested static long-sync subsystem

The linked `sync_delay` and `sync_delay_en` masks initialize only BitWidth and
UseCounter. Their static SLX systems are the countdown graphs below, not calls
to `sync_delay_init.m`. The zero-port Warning cells are required placements even
though they occur in no wire. The long parent branch always selects UseCounter.
-/
inductive StaticSyncNode where
  | input | enable | one | zero | depth | useCounter | counter
  | logical | logical1 | logical2 | mux | equal | nonzero
  | warningLogical | warningLogical1 | warningRelational | output
  deriving DecidableEq, Repr

def staticSyncNodeName : StaticSyncNode → String
  | .input => "In"
  | .enable => "en"
  | .one => "Constant"
  | .zero => "Constant1"
  | .depth => "Constant2"
  | .useCounter => "Constant3"
  | .counter => "Counter"
  | .logical => "Logical"
  | .logical1 => "Logical1"
  | .logical2 => "Logical2"
  | .mux => "Mux"
  | .equal => "Relational"
  | .nonzero => "Relational1"
  | .warningLogical => "warn period Logical0"
  | .warningLogical1 => "warn period Logical10"
  | .warningRelational => "warn period Relational10"
  | .output => "Out"

def staticSyncCommonNodes : List StaticSyncNode :=
  [.input, .one, .zero, .depth, .useCounter, .counter, .logical, .mux,
   .equal, .nonzero, .warningLogical, .warningRelational, .output]

def staticSyncNodes (enabled : Bool) : List StaticSyncNode :=
  staticSyncCommonNodes ++ if enabled then
    [.enable, .logical1, .logical2, .warningLogical1] else []

/-- The inventory is independent of the list of generated nodes and wires. -/
def staticSyncRequired (enabled : Bool) : StaticSyncNode → Prop
  | .enable | .logical1 | .logical2 | .warningLogical1 => enabled = true
  | _ => True

def staticSyncInputArity : StaticSyncNode → Nat
  | .input | .enable | .one | .zero | .depth | .useCounter
  | .warningLogical | .warningLogical1 | .warningRelational => 0
  | .counter | .mux => 3
  | .logical | .logical1 | .logical2 | .equal | .nonzero => 2
  | .output => 1

def staticSyncOutputArity : StaticSyncNode → Nat
  | .warningLogical | .warningLogical1 | .warningRelational | .output => 0
  | _ => 1

structure StaticSyncWire where
  source : StaticSyncNode
  sourcePort : Nat
  target : StaticSyncNode
  targetPort : Nat
  deriving DecidableEq, Repr

def staticSyncCommonWires : List StaticSyncWire :=
  [⟨.counter, 1, .nonzero, 1⟩, ⟨.counter, 1, .equal, 2⟩,
   ⟨.zero, 1, .nonzero, 2⟩, ⟨.one, 1, .equal, 1⟩,
   ⟨.depth, 1, .counter, 2⟩, ⟨.input, 1, .counter, 1⟩,
   ⟨.input, 1, .logical, 1⟩, ⟨.input, 1, .mux, 2⟩,
   ⟨.nonzero, 1, .logical, 2⟩, ⟨.equal, 1, .mux, 3⟩,
   ⟨.useCounter, 1, .mux, 1⟩, ⟨.mux, 1, .output, 1⟩]

def staticSyncWires (enabled : Bool) : List StaticSyncWire :=
  staticSyncCommonWires ++ if enabled then
    [⟨.enable, 1, .logical1, 2⟩, ⟨.logical, 1, .logical1, 1⟩,
     ⟨.input, 1, .logical2, 1⟩, ⟨.logical2, 1, .counter, 3⟩,
     ⟨.logical1, 1, .logical2, 2⟩]
  else [⟨.logical, 1, .counter, 3⟩]

def StaticSyncWire.PortsValid (w : StaticSyncWire) : Prop :=
  0 < w.sourcePort ∧ w.sourcePort ≤ staticSyncOutputArity w.source ∧
  0 < w.targetPort ∧ w.targetPort ≤ staticSyncInputArity w.target

/-- These are the nodes present inside the parent's chosen long sync child.
Short delays instead use the separate SRL child and contain none of these cells. -/
def nestedSyncNodes (r : RawConfig) : List StaticSyncNode :=
  if 52 < halfSize r then staticSyncNodes (asynchronous r) else []
def nestedSyncWires (r : RawConfig) : List StaticSyncWire :=
  if 52 < halfSize r then staticSyncWires (asynchronous r) else []

def staticSyncPathConnected (enabled : Bool) (path : List StaticSyncNode) : Prop :=
  path ≠ [] ∧ ∀ edge ∈ path.zip path.tail,
    ∃ w ∈ staticSyncWires enabled, w.source = edge.1 ∧ w.target = edge.2

end Casper.BiRealUnscr4x

