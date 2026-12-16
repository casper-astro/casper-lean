import CasperLean.Blocks.LastTapAsync

/-!
Physical packed-bus adapters for every resolved tap count. Word pairs are
stored in MSB-first tap order, with real above imaginary inside each pair.
The zero-pair bus has width zero in this model; vendor acceptance of the
fixed top-level Concat's empty tail remains a separate correspondence boundary.
-/

namespace Casper.Blocks.LastTapAsync.Packing

abbrev WordPair (width : Nat) := BitVec width × BitVec width
abbrev Words (width count : Nat) := Fin count → WordPair width

/-- A recursive width avoids hiding dependent casts in the packing algorithm. -/
def busWidth (width : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (width + width) + busWidth width n

theorem busWidth_closed (width count : Nat) :
    busWidth width count = (width + width) * count := by
  induction count with
  | zero => rfl
  | succ count ih =>
      simp only [busWidth, ih, Nat.mul_succ]
      omega

def prepend (first : WordPair width) (rest : Words width count) :
    Words width (count + 1) := Fin.cases first rest

/-- Executable concatenation: the first tap pair occupies the highest bits. -/
def pack (width : Nat) : (count : Nat) → Words width count → BitVec (busWidth width count)
  | 0, _ => BitVec.ofNat 0 0
  | n + 1, words =>
      packComplex (words 0).1 (words 0).2 ++ pack width n (fun i => words i.succ)

/-- Executable inverse using upper and lower bit slices, never an assumed decoder. -/
def unpack (width : Nat) : (count : Nat) → BitVec (busWidth width count) → Words width count
  | 0, _ => fun i => Fin.elim0 i
  | n + 1, bus =>
      Fin.cases
        (splitComplex (bus.extractLsb' (busWidth width n) (width + width)))
        (unpack width n (bus.extractLsb' 0 (busWidth width n)))

theorem pack_prepend (first : WordPair width) (rest : Words width count) :
    pack width (count + 1) (prepend first rest) =
      packComplex first.1 first.2 ++ pack width count rest := rfl

theorem unpack_pack (width count : Nat) (words : Words width count) :
    unpack width count (pack width count words) = words := by
  induction count with
  | zero =>
      funext i
      exact Fin.elim0 i
  | succ count ih =>
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [unpack, pack, Fin.cases_zero]
        change splitComplex
          ((packComplex (words 0).1 (words 0).2 ++
            pack width count (fun k => words k.succ)).extractLsb'
              (busWidth width count) (width + width)) = words 0
        rw [BitVec.extractLsb'_append_eq_left
          (a := packComplex (words 0).1 (words 0).2)
          (b := pack width count (fun k => words k.succ))]
        exact split_packComplex _ _
      · simp only [unpack, pack, Fin.cases_succ]
        change unpack width count
          ((packComplex (words 0).1 (words 0).2 ++
            pack width count (fun k => words k.succ)).extractLsb'
              0 (busWidth width count)) j = words j.succ
        rw [BitVec.extractLsb'_append_eq_right
          (a := packComplex (words 0).1 (words 0).2)
          (b := pack width count (fun k => words k.succ))]
        exact congrFun (ih (fun k => words k.succ)) j

theorem pack_unpack (width count : Nat) (bus : BitVec (busWidth width count)) :
    pack width count (unpack width count bus) = bus := by
  induction count with
  | zero => exact (BitVec.of_length_zero (x := bus)).symm
  | succ count ih =>
      change
        packComplex
          (splitComplex (bus.extractLsb' (busWidth width count) (width + width))).1
          (splitComplex (bus.extractLsb' (busWidth width count) (width + width))).2 ++
        pack width count (unpack width count (bus.extractLsb' 0 (busWidth width count))) = bus
      rw [pack_splitComplex, ih]
      exact BitVec.extractLsb'_append_extractLsb'

theorem unpack_prepend (first : WordPair width) (rest : Words width count) :
    unpack width (count + 1) (packComplex first.1 first.2 ++ pack width count rest) =
      prepend first rest := by
  rw [← pack_prepend]
  exact unpack_pack _ _ _

/-- Public flat-width form: exactly two component words per tap. -/
def packFlat (width count : Nat) (words : Words width count) :
    BitVec ((width + width) * count) :=
  (pack width count words).cast (busWidth_closed width count)

def unpackFlat (width count : Nat) (bus : BitVec ((width + width) * count)) :
    Words width count :=
  unpack width count (bus.cast (busWidth_closed width count).symm)

theorem unpackFlat_packFlat (width count : Nat) (words : Words width count) :
    unpackFlat width count (packFlat width count words) = words := by
  simp [unpackFlat, packFlat, BitVec.cast_cast, BitVec.cast_eq, unpack_pack]

theorem packFlat_unpackFlat (width count : Nat)
    (bus : BitVec ((width + width) * count)) :
    packFlat width count (unpackFlat width count bus) = bus := by
  simp [unpackFlat, packFlat, pack_unpack, BitVec.cast_cast, BitVec.cast_eq]

theorem empty_bus (width : Nat) (words : Words width 0) :
    pack width 0 words = BitVec.ofNat 0 0 := rfl

/-- All supported physical taps_in buses are represented, and none alias. -/
theorem packed_bijection (width count : Nat) :
    (∀ words, unpackFlat width count (packFlat width count words) = words) ∧
    (∀ bus, packFlat width count (unpackFlat width count bus) = bus) :=
  ⟨unpackFlat_packFlat width count, packFlat_unpackFlat width count⟩

def tapsBus (c : Config) (input : Input c) :
    BitVec ((c.productWidth + c.productWidth) * (c.taps - 1)) :=
  packFlat c.productWidth (c.taps - 1) input.taps

theorem tapsBus_roundtrip (c : Config) (input : Input c) :
    unpackFlat c.productWidth (c.taps - 1) (tapsBus c input) = input.taps :=
  unpackFlat_packFlat _ _ _

/-- Decoding the packed public tail gives exactly the vector consumed by the
clocked integer tree. Every product-width bit pattern is admitted. -/
theorem tailPairs_from_bus (c : Config) (input : Input c) :
    List.ofFn (fun i =>
      let words := unpackFlat c.productWidth (c.taps - 1) (tapsBus c input) i
      tapPair c words.1 words.2) = tailPairs c input := by
  rw [tapsBus_roundtrip]
  rfl

/-- The five actual public ports with their complete packed bus widths. -/
structure BusInput (c : Config) where
  din : BitVec (c.dataWidth + c.dataWidth)
  sync : Bool
  coeff : BitVec c.coeffWidth
  dvin : Bool
  tapsIn : BitVec ((c.productWidth + c.productWidth) * (c.taps - 1))

def encodeInput (c : Config) (input : Input c) : BusInput c :=
  { din := inputBus c input
    sync := input.sync
    coeff := input.coeff
    dvin := input.dvin
    tapsIn := tapsBus c input }

def decodeInput (c : Config) (input : BusInput c) : Input c :=
  { dinRe := (splitComplex input.din).1
    dinIm := (splitComplex input.din).2
    coeff := input.coeff
    taps := unpackFlat c.productWidth (c.taps - 1) input.tapsIn
    sync := input.sync
    dvin := input.dvin }

theorem decode_encodeInput (c : Config) (input : Input c) :
    decodeInput c (encodeInput c input) = input := by
  cases input
  simp [decodeInput, encodeInput, inputBus, tapsBus, split_packComplex,
    unpackFlat_packFlat]

theorem encode_decodeInput (c : Config) (input : BusInput c) :
    encodeInput c (decodeInput c input) = input := by
  cases input
  simp [decodeInput, encodeInput, inputBus, tapsBus, pack_splitComplex,
    packFlat_unpackFlat]

/-- A physical-bus entry point for the exact same clocked represented circuit. -/
def runPacked (c : Config) (input : Nat → BusInput c) (t : Nat) : Output :=
  runCircuit c (fun n => decodeInput c (input n)) t

theorem runPacked_encoded (c : Config) (input : Nat → Input c) (t : Nat) :
    runPacked c (fun n => encodeInput c (input n)) t = runCircuit c input t := by
  simp only [runPacked, decode_encodeInput]

/-- The public packed-port interpreter refines the independent history contract. -/
theorem packed_stream_contract (c : Config) (input : Nat → BusInput c) (t : Nat) :
    runPacked c input t = specification c (fun n => decodeInput c (input n)) t :=
  stream_contract c (fun n => decodeInput c (input n)) t

/-- The actual full-width multiplier words, before interpretation by the tree. -/
def productWords (c : Config) (re im : BitVec c.dataWidth)
    (coeff : BitVec c.coeffWidth) : WordPair c.productWidth :=
  (productWord c.raw.debug re coeff, productWord c.raw.debug im coeff)

theorem productWords_decode (c : Config) (re im : BitVec c.dataWidth)
    (coeff : BitVec c.coeffWidth) :
    tapPair c (productWords c re im coeff).1 (productWords c re im coeff).2 =
      product c re im coeff := rfl

def zeroWords (width : Nat) : WordPair width :=
  (BitVec.ofNat width 0, BitVec.ofNat width 0)

theorem zeroWords_decode (c : Config) :
    tapPair c (zeroWords c.productWidth).1 (zeroWords c.productWidth).2 = zeroPair := by
  cases h : c.raw.debug <;> simp [tapPair, decode, decodeWord, zeroWords, zeroPair, h]

def multiplierWords (c : Config) (input : Nat → Input c) (t : Nat) : WordPair c.productWidth :=
  clockPipe c.multDelay (zeroWords c.productWidth)
    (fun n => productWords c (input n).dinRe (input n).dinIm (input n).coeff) t

theorem multiplierWords_decode (c : Config) (input : Nat → Input c) (t : Nat) :
    tapPair c (multiplierWords c input t).1 (multiplierWords c input t).2 =
      multiplierStream c input t := by
  simp only [multiplierWords, multiplierStream, clockPipe_contract]
  by_cases h : c.multDelay ≤ t
  · simp only [h, ↓reduceIte]
    exact productWords_decode _ _ _ _
  · simp only [h, ↓reduceIte]
    exact zeroWords_decode c

/-- The top-level Concat is current multiplier output above current taps_in.
Only the multiplier path has the initial `multDelay` register bank. -/
def treeBus (c : Config) (input : Nat → Input c) (t : Nat) :
    BitVec (busWidth c.productWidth ((c.taps - 1) + 1)) :=
  packComplex (multiplierWords c input t).1 (multiplierWords c input t).2 ++
    pack c.productWidth (c.taps - 1) (input t).taps

theorem treeBus_width (c : Config) :
    busWidth c.productWidth ((c.taps - 1) + 1) =
      (c.productWidth + c.productWidth) * c.taps := by
  rw [busWidth_closed, Nat.sub_add_cancel (by have h := c.taps_pos; omega)]

theorem treeBus_roundtrip (c : Config) (input : Nat → Input c) (t : Nat) :
    unpack c.productWidth ((c.taps - 1) + 1) (treeBus c input t) =
      prepend (multiplierWords c input t) (input t).taps :=
  unpack_prepend _ _

/-- Complete physical-to-typed input bridge, retaining tap order and both
component identities at every clock, including multiplier startup. -/
theorem treeInput_from_bus (c : Config) (input : Nat → Input c) (t : Nat) :
    List.ofFn (fun i =>
      let words := unpack c.productWidth ((c.taps - 1) + 1) (treeBus c input t) i
      tapPair c words.1 words.2) = treeInput c input t := by
  rw [treeBus_roundtrip]
  simp only [List.ofFn_succ, prepend, Fin.cases_zero, Fin.cases_succ,
    multiplierWords_decode, treeInput, tailPairs]

end Casper.Blocks.LastTapAsync.Packing
