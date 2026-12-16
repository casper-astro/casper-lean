import CasperLean.Blocks.SpeadUnpackConfig

/-! Executable register-level transcription of the rebuilt pinned spead_unpack.
Clock t observes pre-transition registers; the transition samples raw input t.
Origin tags are proof instrumentation and do not affect a hardware value/control.
The interpreter here is `run`, not the repository's generic Netlist.run. -/
namespace Casper.Blocks.SpeadUnpack

abbrev Word := BitVec 64

structure Input where
  data : Word := 0
  valid : Bool := false
  eof : Bool := false
  deriving DecidableEq, Repr, Inhabited

structure Tagged where
  data : Word := 0
  origin : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

structure RawStage where
  sample : Input := default
  origin : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

def RawStage.word (r : RawStage) : Tagged := ⟨r.sample.data, r.origin⟩

structure Field where
  value : Nat := 0
  origin : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

def lowField (c : Config) (w : Tagged) : Field :=
  ⟨w.data.toNat % 2 ^ c.lowBits, w.origin⟩

def identifier (c : Config) (w : Word) : Nat :=
  (w.toNat / 2 ^ (64 - c.idBits)) % 2 ^ c.idBits

structure Controller where
  armed : Bool := false
  count : Nat := 0
  previousBusy : Bool := false
  deriving DecidableEq, Repr, Inhabited

def busy (c : Config) (q : Controller) : Bool :=
  q.armed && decide (q.count < c.headerLimit)

def finished (c : Config) (q : Controller) : Bool :=
  q.previousBusy && !(busy c q)

def updateController (c : Config) (q : Controller) (start valid : Bool) : Controller :=
  { armed := if finished c q then false else if start then true else q.armed
    count := if start then 0 else if busy c q && valid then q.count + 1 else q.count
    previousBusy := busy c q }

def pushCell {α : Type} {n : Nat} (v : α) (old : Fin (n + 1) → α)
    (j : Fin (n + 1)) : α :=
  if h : j.val = 0 then v else old ⟨j.val - 1, by omega⟩

def itemIndex (c : Config) (j : Fin c.itemCount) : Fin (c.itemCount + 1) :=
  ⟨c.itemCount - 1 - j.val, by have := j.isLt; omega⟩

structure State (c : Config) where
  control : Controller
  raw1 : RawStage
  raw2 : RawStage
  raw3 : RawStage
  bank : Fin (c.itemCount + 1) → Tagged
  field1 : Fin c.itemCount → Field
  field2 : Fin c.itemCount → Field
  itemError : Fin c.itemCount → Bool
  firstDelay : Word
  headerError : Bool
  lengthError1 : Bool
  dataCount : Nat
  valid1 : Bool
  valid2 : Bool
  eof1 : Bool
  eof2 : Bool
  done1 : Bool

def initial (c : Config) : State c :=
  { control := default, raw1 := default, raw2 := default, raw3 := default
    bank := fun _ => default, field1 := fun _ => default, field2 := fun _ => default
    itemError := fun _ => false, firstDelay := 0, headerError := false, lengthError1 := false
    dataCount := 0, valid1 := false, valid2 := false
    eof1 := false, eof2 := false, done1 := false }

def capture (c : Config) (s : State c) : Bool := busy c s.control && s.raw1.sample.valid
def start (s : State c) (i : Input) : Bool := s.raw1.sample.eof && !i.eof
def eofPulse (s : State c) : Bool := s.raw1.sample.eof && !s.raw2.sample.eof

/-- The generated Concat appends three zero bits to the full payload counter.
It adds no latency and does not truncate the byte count to the header width. -/
def payloadBytes (wordCount : Nat) : Nat := wordCount * 8

/- The physical circuit always has four compulsory item outputs. The total
   observer also accepts malformed Config values and treats a missing slot as 0;
   resolve establishes itemCount ≥ 5 for every successful family member. -/
def lengthErrorTotal (c : Config) (s : State c) : Bool :=
  decide (payloadBytes s.dataCount ≠
    (if h : 3 < c.itemCount then (s.field2 ⟨3, h⟩).value else 0)) && s.eof1

def step (c : Config) (t : Nat) (s : State c) (i : Input) : State c :=
  { control := updateController c s.control (start s i) s.raw1.sample.valid
    raw1 := ⟨i, some t⟩, raw2 := s.raw1, raw3 := s.raw2
    bank := if capture c s then pushCell s.raw1.word s.bank else s.bank
    field1 := fun j => lowField c (s.bank (itemIndex c j))
    field2 := s.field1
    itemError := fun j => decide (identifier c (s.bank (itemIndex c j)).data ≠
      c.expectedIds[j.val]!)
    firstDelay := (s.bank ⟨c.itemCount, by omega⟩).data
    headerError := decide (s.firstDelay.toNat ≠ c.expectedHeader)
    lengthError1 := lengthErrorTotal c s
    dataCount := if busy c s.control then 0 else if s.raw1.sample.valid then
      (s.dataCount + 1) % 2 ^ c.dataBits else s.dataCount
    valid1 := s.raw1.sample.valid && !(busy c s.control)
    valid2 := s.valid1
    eof1 := eofPulse s, eof2 := s.eof1
    done1 := finished c s.control }

def run (c : Config) (u : Nat → Input) : Nat → State c
  | 0 => initial c
  | t + 1 => step c t (run c u t) (u t)

structure Output (c : Config) where
  pktStart : Bool
  data64 : Word
  dataOrigin : Option Nat
  valid64 : Bool
  eof64 : Bool
  fields : Fin c.itemCount → Field
  headerError : Bool
  lengthError : Bool
  itemErrors : Fin c.itemCount → Bool
  combinedError : Bool

def anyItemError (c : Config) (f : Fin c.itemCount → Bool) : Bool :=
  (List.ofFn f).any id

def observe (c : Config) (s : State c) : Output c :=
  { pktStart := s.done1, data64 := s.raw3.sample.data, dataOrigin := s.raw3.origin
    valid64 := s.valid2, eof64 := s.eof2, fields := s.field2
    headerError := s.headerError, lengthError := lengthErrorTotal c s
    itemErrors := s.itemError
    combinedError := (s.lengthError1 || s.headerError || anyItemError c s.itemError) && s.eof2 }

inductive PortValue where
  | bit (value : Bool)
  | unsigned (width value : Nat)
  deriving DecidableEq, Repr

def itemPorts (c : Config) (o : Output c) : List PortValue :=
  (List.ofFn fun j : Fin c.itemCount =>
    if c.combineErrors then [PortValue.unsigned c.lowBits (o.fields j).value]
    else [PortValue.unsigned c.lowBits (o.fields j).value, .bit (o.itemErrors j)]).flatten

def publicPorts (c : Config) (o : Output c) : List PortValue :=
  [.bit o.pktStart, .unsigned 64 o.data64.toNat, .bit o.valid64, .bit o.eof64] ++
  (if c.combineErrors then [.bit o.combinedError] else [.bit o.headerError, .bit o.lengthError]) ++
  itemPorts c o

theorem initial_data (c : Config) : (observe c (run c u 0)).data64 = 0 := rfl
theorem initial_valid (c : Config) : (observe c (run c u 0)).valid64 = false := rfl
theorem initial_origins (c : Config) : (observe c (run c u 0)).dataOrigin = none := rfl

end Casper.Blocks.SpeadUnpack
