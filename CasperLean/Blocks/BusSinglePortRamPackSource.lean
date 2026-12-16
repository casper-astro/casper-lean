/- Resolved-integer packing suffix of doubles2unsigned.m, pinned at
0b8150e7eac330f9a32a30974579a92c6bc01218, SHA256
72576f63f879b7e2aa1d70c4a788a6e9e465f37317091a8e504dabd1429bfa65.

Input columns are the resolved uint64(cols_int), after opaque Float
quantization/saturation/wrapping. Float-created bit masks are a fallible callback.
The final uint64-to-double/Xilinx word interpretation is a separate boundary.
`writes` records zero-based destination indices as ghost audit data only.
-/
import CasperLean.Blocks.BusSinglePortRamSourceLoop

namespace Casper.Blocks

abbrev BusSpramPackColumn (rows : ℕ) := Fin rows → UInt64
abbrev BusSpramPackMask := ℕ → Except String UInt64

/-- MATLAB unsigned integer addition saturates at the word maximum. -/
def busSpramPackAdd (a b : UInt64) : UInt64 :=
  UInt64.ofNat (min (a.toNat+b.toNat) (2^64-1))

/-- Integer bitshift discards bits outside the uint64 storage word. -/
def busSpramPackLeft (a : UInt64) (bits : ℕ) : UInt64 :=
  UInt64.ofNat (a.toNat*2^bits)
def busSpramPackRight (a : UInt64) (bits : ℕ) : UInt64 :=
  UInt64.ofNat (a.toNat/2^bits)

structure BusSpramPackState (rows : ℕ) where
  bits : ℕ
  wordCount : ℕ
  word : BusSpramPackColumn rows
  raw : BusSpramPackColumn rows
  rawBits : ℕ
  columns : Array (BusSpramPackColumn rows)
  writes : List ℕ

/-- Exact zero-based destination corresponding to source
`words_required - word_count` before incrementing word_count. -/
def busSpramPackDest {rows : ℕ} (s : BusSpramPackState rows) : ℕ :=
  s.columns.size-s.wordCount-1

/-- Full-word source branch: mask, shift, add, store, advance count, reset
partial word, then shift/mask the remaining raw bits. Errors retain this order. -/
def busSpramPackFull {rows : ℕ} (width : ℕ) (mask : BusSpramPackMask)
    (s : BusSpramPackState rows) : Except String (BusSpramPackState rows) := do
  let safe := width-s.bits
  let extra := s.rawBits-safe
  let m ← mask safe
  let word := fun r => busSpramPackAdd (s.word r) (busSpramPackLeft (s.raw r &&& m) s.bits)
  let s' := {s with
    bits := 0
    wordCount := s.wordCount+1
    word := fun _ => 0
    rawBits := extra
    columns := s.columns.set! (busSpramPackDest s) word
    writes := busSpramPackDest s::s.writes}
  if 0<extra then
    let m' ← mask extra
    return {s' with raw:=(fun r => busSpramPackRight (s.raw r) safe &&& m')}
  else return s'

/-- The second source `if` is evaluated after the full-word branch, including
when that branch just left a short remainder. It is not an `else if`. -/
def busSpramPackPartial {rows : ℕ} (width : ℕ) (s : BusSpramPackState rows) :
    BusSpramPackState rows :=
  if 0<s.rawBits ∧ s.bits+s.rawBits<width then
    {s with
      bits := s.bits+s.rawBits
      rawBits := 0
      word := fun r => busSpramPackAdd (busSpramPackLeft (s.raw r) s.bits) (s.word r)}
  else s

def busSpramPackAdvance {rows : ℕ} (width : ℕ) (mask : BusSpramPackMask)
    (s : BusSpramPackState rows) : Except String (BusSpramPackState rows) := do
  let s' ← if width ≤ s.bits+s.rawBits then busSpramPackFull width mask s else pure s
  return busSpramPackPartial width s'

def busSpramPackBody {rows : ℕ} (width : ℕ) (mask : BusSpramPackMask)
    (_ : Unit) (s : BusSpramPackState rows) : Except String (ForInStep (BusSpramPackState rows)) := do
  if s.rawBits=0 then return .done s
  return .yield (← busSpramPackAdvance width mask s)

/-- Actual unbounded source while loop on raw_bits. -/
def busSpramPackWhile {rows : ℕ} (width : ℕ) (mask : BusSpramPackMask)
    (s : BusSpramPackState rows) : Except String (BusSpramPackState rows) :=
  forIn ({} : Lean.Loop) s (busSpramPackBody width mask)

/-- The source loads columns in reverse order, retaining the partial word
between adjacent columns. The sole final flush follows the last column. -/
def busSpramPackColumns {rows : ℕ} (width : ℕ) (mask : BusSpramPackMask)
    (inputs : List (ℕ × BusSpramPackColumn rows)) (s : BusSpramPackState rows) :
    Except String (BusSpramPackState rows) :=
  inputs.foldlM (fun s input => busSpramPackWhile width mask
    {s with raw:=input.2,rawBits:=input.1}) s

def busSpramPackFlush {rows : ℕ} (s : BusSpramPackState rows) : BusSpramPackState rows :=
  if s.bits≠0 then
    {s with
      columns := s.columns.set! (busSpramPackDest s) s.word
      writes := busSpramPackDest s::s.writes}
  else s

def busSpramPack {rows : ℕ} (width : ℕ) (mask : BusSpramPackMask)
    (inputs : List (ℕ × BusSpramPackColumn rows)) : Except String (BusSpramPackState rows) := do
  let n := busSpramBankCount (inputs.map Prod.fst).sum width
  let s : BusSpramPackState rows := ⟨0,0,fun _=>0,fun _=>0,0,Array.replicate n (fun _=>0),[]⟩
  return busSpramPackFlush (← busSpramPackColumns width mask inputs.reverse s)

end Casper.Blocks
