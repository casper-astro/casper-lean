import Std

/-!
Executable stream circuit for SID 717 at the pinned m2025a source.
Each stateful primitive is an explicit recurrence. This is a represented circuit,
not an invocation of the repository's separate Netlist.run interpreter.
-/

namespace Casper.Blocks.XengTvg

abbrev Stream (α : Type) := Nat → α

structure Format where
  width : Nat
  binPt : Int
  signed : Bool
  deriving DecidableEq

structure Config where
  antBits : Int
  xIntBits : Nat
  syncPeriod : Nat
  dataFormat : Format
  constantNibble : Fin 16
  deriving DecidableEq

inductive Arithmetic where
  | fixed | floating
  deriving DecidableEq

structure RawConfig where
  antBits : Int
  xIntBits : Int
  syncPeriod : Int
  dataWidth : Int
  dataBinPt : Int
  signed : Bool
  arithmetic : Arithmetic
  constantNibble : Fin 16
  deriving DecidableEq

inductive ResolutionError where
  | negativeIntegrationBit | negativeSyncBit | nonpositiveDataWidth | mixedFloatingPoint
  deriving DecidableEq

/-- Resolved-model domain checking, not a nonexistent xeng MATLAB validator. -/
def resolve (r : RawConfig) : Except ResolutionError Config :=
  if r.xIntBits < 0 then .error .negativeIntegrationBit
  else if r.syncPeriod < 0 then .error .negativeSyncBit
  else if r.dataWidth ≤ 0 then .error .nonpositiveDataWidth
  else if r.arithmetic = .floating then .error .mixedFloatingPoint
  else .ok ⟨r.antBits, r.xIntBits.toNat, r.syncPeriod.toNat,
    ⟨r.dataWidth.toNat, r.dataBinPt, r.signed⟩, r.constantNibble⟩

def defaultConfig : Config := ⟨2, 5, 15, ⟨16, 0, false⟩, ⟨1, by decide⟩⟩

/-- Full precision common fixed-point format; generated inputs are unsigned 16.0. -/
def outputBinPt (f : Format) : Nat := f.binPt.toNat
def inputShift (f : Format) : Nat := (Int.ofNat (outputBinPt f) - f.binPt).toNat
def outputWidth (f : Format) : Nat :=
  max (f.width + inputShift f) (16 + outputBinPt f + if f.signed then 1 else 0)
def outputFormat (f : Format) : Format :=
  ⟨outputWidth f, Int.ofNat (outputBinPt f), f.signed⟩

def decode (f : Format) (bits : BitVec f.width) : Int :=
  if f.signed && decide (2 ^ (f.width - 1) ≤ bits.toNat)
  then Int.ofNat bits.toNat - Int.ofNat (2 ^ f.width)
  else Int.ofNat bits.toNat

def promoteInput (f : Format) (bits : BitVec f.width) : Int :=
  decode f bits * Int.ofNat (2 ^ inputShift f)

def promoteCode (f : Format) (code : Nat) : Int :=
  Int.ofNat code * Int.ofNat (2 ^ outputBinPt f)

inductive Origin where
  | startup
  | input (clock : Nat)
  | ramp (clock : Nat)
  | constant
  | table (clock row : Nat)
  deriving DecidableEq

structure Packet where
  numerator : Int
  origin : Origin
  deriving DecidableEq

structure Input (f : Format) where
  selector : Nat
  sync : Bool
  data : BitVec f.width
  valid : Bool
  registers : Fin 8 → BitVec 32

structure Output where
  sync : Bool
  data : Option Packet
  valid : Bool
  deriving DecidableEq

def startup : Packet := ⟨0, .startup⟩

/-- A stage stores its previous sample and has the resolved zero startup value. -/
def delay (cycles : Nat) (initial : α) (signal : Stream α) : Stream α :=
  match cycles with
  | 0 => signal
  | n + 1 => fun t => match t with
    | 0 => initial
    | k + 1 => delay n initial signal k

/-- Free-running counter. Reset dominates enable; delta models modular down-counting. -/
def counter (width initial delta : Nat) (reset enable : Stream Bool) : Stream Nat
  | 0 => initial % 2 ^ width
  | t + 1 => if reset t then initial % 2 ^ width
    else if enable t then (counter width initial delta reset enable t + delta) % 2 ^ width
    else counter width initial delta reset enable t

def bitAt (value bit : Nat) : Bool := decide (value / 2 ^ bit % 2 = 1)

/-- edge_detect Both / Active High: XNOR of inverted current and delayed input. -/
def edgeBoth (signal : Stream Bool) : Stream Bool :=
  fun t => !((!signal t) ^^ (delay 1 false signal t))

def useTvg (input : Stream (Input f)) : Stream Bool :=
  delay 1 false (delay 1 false (fun t => decide ((input t).selector ≠ 0)))

/-- Modular interpretation also represents the unresolved unsigned start -1 at s=0. -/
def syncStart (s : Nat) : Nat := (2 ^ s + 2 ^ (s + 1) - 2) % 2 ^ (s + 1)

def syncCounter (c : Config) : Stream Nat :=
  counter (c.syncPeriod + 1) (syncStart c.syncPeriod) 1 (fun _ => false) (fun _ => true)

def generatedSync (c : Config) : Stream Bool :=
  edgeBoth (fun t => bitAt (syncCounter c t) c.syncPeriod)

def selectedSync (c : Config) (input : Stream (Input c.dataFormat)) : Stream Bool :=
  fun t => if useTvg input t then generatedSync c t else (input t).sync

def selectedValid (input : Stream (Input f)) : Stream Bool :=
  fun t => if useTvg input t then true else (input t).valid

def integrationCounter (c : Config) (input : Stream (Input c.dataFormat)) : Stream Nat :=
  counter (c.xIntBits + 1) 0 1 (selectedSync c input) (fun _ => true)

def antennaEdge (c : Config) (input : Stream (Input c.dataFormat)) : Stream Bool :=
  edgeBoth (fun t => bitAt (integrationCounter c input t) c.xIntBits)

def upCounter (c : Config) (input : Stream (Input c.dataFormat)) : Stream Nat :=
  counter 4 0 1 (delay 1 false (selectedSync c input)) (antennaEdge c input)

def rowCounter (c : Config) (input : Stream (Input c.dataFormat)) : Stream Nat :=
  counter 3 0 1 (delay 1 false (selectedSync c input)) (antennaEdge c input)

def downCounter (c : Config) (input : Stream (Input c.dataFormat)) : Stream Nat :=
  counter 4 15 15 (delay 1 false (selectedSync c input)) (antennaEdge c input)

def packRamp (up down : Nat) : Nat := ((up * 16 + down) * 16 + up) * 16 + down
def constantCode (nibble : Fin 16) : Nat := ((nibble.val * 16 + 10) * 16 + 4) * 16 + 14
def tableCode (registers : Fin 8 → BitVec 32) (row : Nat) : Nat :=
  (registers ⟨row % 8, Nat.mod_lt _ (by decide)⟩).toNat % 65536

def inputPacket (c : Config) (input : Stream (Input c.dataFormat)) : Stream Packet :=
  fun t => ⟨promoteInput c.dataFormat (input t).data, .input t⟩

def rampPacket (c : Config) (input : Stream (Input c.dataFormat)) : Stream Packet :=
  fun t => ⟨promoteCode c.dataFormat (packRamp (upCounter c input t) (downCounter c input t)), .ramp t⟩

def tablePacket (c : Config) (input : Stream (Input c.dataFormat)) : Stream Packet :=
  fun t => ⟨promoteCode c.dataFormat (tableCode (input t).registers (rowCounter c input t)),
    .table t (rowCounter c input t)⟩

def constantPacket (c : Config) : Packet :=
  ⟨promoteCode c.dataFormat (constantCode c.constantNibble), .constant⟩

/-- All unsigned selectors are represented. Unused codes have modeled absent data. -/
def muxData (selector : Nat) (pass ramp fixed table : Packet) : Option Packet :=
  match selector with
  | 0 => some pass
  | 1 => some ramp
  | 2 => some fixed
  | 3 => some table
  | _ => none

def dataMux (c : Config) (input : Stream (Input c.dataFormat)) : Stream (Option Packet) :=
  delay 1 (some startup) (fun t =>
    muxData (delay 1 0 (fun k => (input k).selector) t)
      (delay 2 startup (inputPacket c input) t)
      (delay 1 startup (rampPacket c input) t)
      (constantPacket c)
      (delay 1 startup (tablePacket c input) t))

/-- Public output of the represented source circuit at a clock, including startup. -/
def runCircuit (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat) : Output :=
  ⟨delay 1 false (delay 1 false (delay 1 false (selectedSync c input))) t,
    dataMux c input t,
    delay 1 false (delay 1 false (delay 1 false (selectedValid input))) t⟩

/-- The explicit state visible at the stateful source nodes before clock t. -/
structure CircuitState where
  syncCount : Nat
  integrationCount : Nat
  up : Nat
  row : Nat
  down : Nat
  selector : Nat
  useGenerator : Bool
  previousIntegrationBit : Bool
  previousSyncBit : Bool
  output : Output
  deriving DecidableEq

def stateAt (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat) : CircuitState :=
  ⟨syncCounter c t, integrationCounter c input t, upCounter c input t,
    rowCounter c input t, downCounter c input t,
    delay 1 0 (fun k => (input k).selector) t, useTvg input t,
    delay 1 false (fun k => bitAt (integrationCounter c input k) c.xIntBits) t,
    delay 1 false (fun k => bitAt (syncCounter c k) c.syncPeriod) t,
    runCircuit c input t⟩

theorem counter_initial (w n d : Nat) (r e : Stream Bool) :
    counter w n d r e 0 = n % 2 ^ w := rfl

theorem run_initial (c : Config) (input : Stream (Input c.dataFormat)) :
    runCircuit c input 0 = ⟨false, some startup, false⟩ := rfl

/-- valid_in is a sideband, never a data-pipeline or counter-bank enable. -/
theorem valid_does_not_stall (c : Config) (input : Stream (Input c.dataFormat))
    (valid : Stream Bool) (t : Nat) :
    (runCircuit c (fun k => { input k with valid := valid k }) t).data =
      (runCircuit c input t).data ∧
    integrationCounter c (fun k => { input k with valid := valid k }) t =
      integrationCounter c input t ∧
    upCounter c (fun k => { input k with valid := valid k }) t =
      upCounter c input t := ⟨rfl, rfl, rfl⟩

end Casper.Blocks.XengTvg
