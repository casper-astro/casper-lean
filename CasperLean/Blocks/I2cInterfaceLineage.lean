import CasperLean.Blocks.I2cInterfaceByte

namespace Casper.Blocks.I2cInterface

/-- Identities distinguish events even when all their Boolean payloads agree. -/
inductive BitOrigin where
  | initialSample
  | initialWord (bit : Nat)
  | resetWord (clock bit : Nat)
  | loadWord (clock bit : Nat)
  | capture (clock : Nat)
  deriving DecidableEq

structure TaggedBit where
  origin : BitOrigin
  value : Bool

/-- Explicit MSB-to-LSB order; no list-length or partial-index convention. -/
structure TaggedOctet where
  b7 : TaggedBit
  b6 : TaggedBit
  b5 : TaggedBit
  b4 : TaggedBit
  b3 : TaggedBit
  b2 : TaggedBit
  b1 : TaggedBit
  b0 : TaggedBit

structure ByteLineage where
  sample : TaggedBit
  word : TaggedOctet

def packTags (w : TaggedOctet) : BitVec 8 :=
  (if w.b7.value then 128 else 0) |||
  (if w.b6.value then 64 else 0) |||
  (if w.b5.value then 32 else 0) |||
  (if w.b4.value then 16 else 0) |||
  (if w.b3.value then 8 else 0) |||
  (if w.b2.value then 4 else 0) |||
  (if w.b1.value then 2 else 0) |||
  (if w.b0.value then 1 else 0)

def wordTags (origin : Nat → BitOrigin) (w : BitVec 8) : TaggedOctet :=
  ⟨⟨origin 7, w.getLsbD 7⟩, ⟨origin 6, w.getLsbD 6⟩,
   ⟨origin 5, w.getLsbD 5⟩, ⟨origin 4, w.getLsbD 4⟩,
   ⟨origin 3, w.getLsbD 3⟩, ⟨origin 2, w.getLsbD 2⟩,
   ⟨origin 1, w.getLsbD 1⟩, ⟨origin 0, w.getLsbD 0⟩⟩

def tagShift (w : TaggedOctet) (b : TaggedBit) : TaggedOctet :=
  ⟨w.b6, w.b5, w.b4, w.b3, w.b2, w.b1, w.b0, b⟩

theorem pack_wordTags (origin : Nat → BitOrigin) (w : BitVec 8) :
    packTags (wordTags origin w) = w := by
  have shiftPos (x : BitVec 8) (b : Bool) (j : Nat)
      (hj : 0 < j) (h8 : j < 8) :
      (byteShiftWord x b).getLsbD j = x.getLsbD (j - 1) := by
    have hprev : j - 1 < 8 := by omega
    have h0 : j ≠ 0 := by omega
    have h1 : ¬ j < 1 := by omega
    cases b <;> simp [byteShiftWord, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, h8, h0, h1, BitVec.getLsbD_eq_getElem hprev]
  refine (byteShiftWord_eight (0 : BitVec 8) (w.getLsbD 7) (w.getLsbD 6)
    (w.getLsbD 5) (w.getLsbD 4) (w.getLsbD 3) (w.getLsbD 2)
    (w.getLsbD 1) (w.getLsbD 0)).symm.trans ?_
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have index : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by
    omega
  rcases index with h | h | h | h | h | h | h | h <;> subst k <;>
    simp only [byteShiftWord_lsb, shiftPos, Nat.reduceLT, Nat.reduceSub]

theorem pack_tagShift (w : TaggedOctet) (b : TaggedBit) :
    packTags (tagShift w b) = byteShiftWord (packTags w) b.value := by
  have packed := byteShiftWord_eight (0 : BitVec 8) w.b7.value w.b6.value
    w.b5.value w.b4.value w.b3.value w.b2.value w.b1.value w.b0.value
  have shifted := byteShiftWord_eight (byteShiftWord (0 : BitVec 8) w.b7.value)
    w.b6.value w.b5.value w.b4.value w.b3.value w.b2.value w.b1.value w.b0.value b.value
  exact shifted.symm.trans (congrArg (fun x => byteShiftWord x b.value) packed)

/-- Eight shifts retain the exact eight event identities in chronological order. -/
theorem tagShift_eight (w : TaggedOctet)
    (b0 b1 b2 b3 b4 b5 b6 b7 : TaggedBit) :
    tagShift (tagShift (tagShift (tagShift (tagShift (tagShift (tagShift
      (tagShift w b0) b1) b2) b3) b4) b5) b6) b7 =
      ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := by
  rfl

/-- A stale sample is duplicated if the source shifts twice without recapturing. -/
theorem tagShift_preserves_duplicate_identity (w : TaggedOctet) (b : TaggedBit) :
    (tagShift (tagShift w b) b).b1 = b ∧
    (tagShift (tagShift w b) b).b0 = b := by
  exact ⟨rfl, rfl⟩

def lineageInitial (s : ByteState) : ByteLineage :=
  ⟨⟨.initialSample, s.bit.dout⟩, wordTags .initialWord s.sr⟩

/-- Ghost updates use the same old-state timing as the digital circuit.  A
capture and shift on the same edge insert the OLD sample into the byte. -/
def lineageStep (clock : Nat) (s : ByteState) (i : ByteInput)
    (g : ByteLineage) : ByteLineage :=
  { sample := if s.bit.sampledScl && !s.bit.delayedScl then
      ⟨.capture clock, s.bit.sampledSda⟩ else g.sample
    word := if !i.nReset || i.rst then wordTags (.resetWord clock) 0
      else if s.ld then wordTags (.loadWord clock) i.din
      else if s.shift then tagShift g.word g.sample else g.word }

def LineageConsistent (s : ByteState) (g : ByteLineage) : Prop :=
  g.sample.value = s.bit.dout ∧ packTags g.word = s.sr

theorem lineageInitial_consistent (s : ByteState) :
    LineageConsistent s (lineageInitial s) := by
  exact ⟨rfl, pack_wordTags .initialWord s.sr⟩

/-- All reset/load/shift/hold histories preserve the physical data projection. -/
theorem lineageStep_consistent (clock : Nat) (s : ByteState) (i : ByteInput)
    (g : ByteLineage) (consistent : LineageConsistent s g) :
    LineageConsistent (byteStep s i) (lineageStep clock s i g) := by
  rcases consistent with ⟨sample, word⟩
  constructor
  · by_cases rise : (s.bit.sampledScl && !s.bit.delayedScl) = true <;>
      simp [lineageStep, byteStep, byteBitInput, bitStep, rise, sample]
  · by_cases reset : (!i.nReset || i.rst) = true
    · simp [lineageStep, byteStep, byteDataStep, reset, pack_wordTags]
    by_cases load : s.ld = true
    · simp [lineageStep, byteStep, byteDataStep, reset, load, pack_wordTags]
    by_cases shift : s.shift = true
    · simp [lineageStep, byteStep, byteDataStep, reset, load, shift,
        pack_tagShift, sample, word]
    · simp [lineageStep, byteStep, byteDataStep, reset, load, shift, word]

def lineageStateAt (initial : ByteState) (inputs : Nat → ByteInput) : Nat → ByteState
  | 0 => initial
  | n + 1 => byteStep (lineageStateAt initial inputs n) (inputs n)

def lineageAt (initial : ByteState) (inputs : Nat → ByteInput) : Nat → ByteLineage
  | 0 => lineageInitial initial
  | n + 1 => lineageStep n (lineageStateAt initial inputs n) (inputs n)
      (lineageAt initial inputs n)

/-- Every arbitrary finite prefix reconstructs both the sample and byte data. -/
theorem lineage_consistent (initial : ByteState) (inputs : Nat → ByteInput) (n : Nat) :
    LineageConsistent (lineageStateAt initial inputs n) (lineageAt initial inputs n) := by
  induction n with
  | zero => exact lineageInitial_consistent initial
  | succ n ih =>
      exact lineageStep_consistent n (lineageStateAt initial inputs n)
        (inputs n) (lineageAt initial inputs n) ih

/-- A capture identity is a source clock index, not a payload-based match. -/
def CaptureSound (initial : ByteState) (inputs : Nat → ByteInput)
    (bound : Nat) (token : TaggedBit) : Prop :=
  ∀ clock, token.origin = .capture clock →
    clock < bound ∧
    ((lineageStateAt initial inputs clock).bit.sampledScl &&
      !(lineageStateAt initial inputs clock).bit.delayedScl) = true ∧
    token.value = (lineageStateAt initial inputs clock).bit.sampledSda

def WordCaptureSound (initial : ByteState) (inputs : Nat → ByteInput)
    (bound : Nat) (w : TaggedOctet) : Prop :=
  CaptureSound initial inputs bound w.b7 ∧ CaptureSound initial inputs bound w.b6 ∧
  CaptureSound initial inputs bound w.b5 ∧ CaptureSound initial inputs bound w.b4 ∧
  CaptureSound initial inputs bound w.b3 ∧ CaptureSound initial inputs bound w.b2 ∧
  CaptureSound initial inputs bound w.b1 ∧ CaptureSound initial inputs bound w.b0

def LineageSound (initial : ByteState) (inputs : Nat → ByteInput)
    (bound : Nat) (g : ByteLineage) : Prop :=
  CaptureSound initial inputs bound g.sample ∧ WordCaptureSound initial inputs bound g.word

theorem captureSound_succ (initial : ByteState) (inputs : Nat → ByteInput)
    (bound : Nat) (token : TaggedBit) (sound : CaptureSound initial inputs bound token) :
    CaptureSound initial inputs (bound + 1) token := by
  intro clock same
  rcases sound clock same with ⟨earlier, rise, value⟩
  exact ⟨Nat.lt_succ_of_lt earlier, rise, value⟩

theorem wordCaptureSound_succ (initial : ByteState) (inputs : Nat → ByteInput)
    (bound : Nat) (w : TaggedOctet) (sound : WordCaptureSound initial inputs bound w) :
    WordCaptureSound initial inputs (bound + 1) w := by
  rcases sound with ⟨h7, h6, h5, h4, h3, h2, h1, h0⟩
  exact ⟨captureSound_succ initial inputs bound w.b7 h7,
    captureSound_succ initial inputs bound w.b6 h6,
    captureSound_succ initial inputs bound w.b5 h5,
    captureSound_succ initial inputs bound w.b4 h4,
    captureSound_succ initial inputs bound w.b3 h3,
    captureSound_succ initial inputs bound w.b2 h2,
    captureSound_succ initial inputs bound w.b1 h1,
    captureSound_succ initial inputs bound w.b0 h0⟩

theorem wordTags_captureSound (initial : ByteState) (inputs : Nat → ByteInput)
    (bound : Nat) (origin : Nat → BitOrigin) (w : BitVec 8)
    (noncapture : ∀ bit clock, origin bit ≠ .capture clock) :
    WordCaptureSound initial inputs bound (wordTags origin w) := by
  unfold WordCaptureSound CaptureSound wordTags
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro clock same <;> exact False.elim (noncapture _ clock same)

theorem tagShift_captureSound (initial : ByteState) (inputs : Nat → ByteInput)
    (bound : Nat) (w : TaggedOctet) (b : TaggedBit)
    (word : WordCaptureSound initial inputs bound w)
    (sample : CaptureSound initial inputs bound b) :
    WordCaptureSound initial inputs bound (tagShift w b) := by
  rcases word with ⟨_h7, h6, h5, h4, h3, h2, h1, h0⟩
  exact ⟨h6, h5, h4, h3, h2, h1, h0, sample⟩

theorem lineageInitial_sound (initial : ByteState) (inputs : Nat → ByteInput) :
    LineageSound initial inputs 0 (lineageInitial initial) := by
  constructor
  · intro clock same
    cases same
  · exact wordTags_captureSound initial inputs 0 .initialWord initial.sr
      (by intro bit clock same; cases same)

theorem freshCapture_sound (initial : ByteState) (inputs : Nat → ByteInput) (clock : Nat)
    (rise : ((lineageStateAt initial inputs clock).bit.sampledScl &&
      !(lineageStateAt initial inputs clock).bit.delayedScl) = true) :
    CaptureSound initial inputs (clock + 1)
      ⟨.capture clock, (lineageStateAt initial inputs clock).bit.sampledSda⟩ := by
  intro other same
  have equal : clock = other := by injection same
  subst other
  exact ⟨Nat.lt_succ_self clock, rise, rfl⟩

/-- No ghost capture can be manufactured by a reset, load, hold, or byte shift. -/
theorem lineageStep_sound (initial : ByteState) (inputs : Nat → ByteInput) (clock : Nat)
    (g : ByteLineage) (sound : LineageSound initial inputs clock g) :
    LineageSound initial inputs (clock + 1)
      (lineageStep clock (lineageStateAt initial inputs clock) (inputs clock) g) := by
  constructor
  · by_cases rise : ((lineageStateAt initial inputs clock).bit.sampledScl &&
        !(lineageStateAt initial inputs clock).bit.delayedScl) = true
    · simpa [lineageStep, rise] using freshCapture_sound initial inputs clock rise
    · simpa [lineageStep, rise] using captureSound_succ initial inputs clock g.sample sound.1
  · by_cases reset : (!(inputs clock).nReset || (inputs clock).rst) = true
    · simpa [lineageStep, reset] using
        wordTags_captureSound initial inputs (clock + 1) (.resetWord clock) 0
          (by intro bit other same; cases same)
    by_cases load : (lineageStateAt initial inputs clock).ld = true
    · simpa [lineageStep, reset, load] using
        wordTags_captureSound initial inputs (clock + 1) (.loadWord clock) (inputs clock).din
          (by intro bit other same; cases same)
    by_cases shift : (lineageStateAt initial inputs clock).shift = true
    · simpa [lineageStep, reset, load, shift] using
        wordCaptureSound_succ initial inputs clock (tagShift g.word g.sample)
          (tagShift_captureSound initial inputs clock g.word g.sample sound.2 sound.1)
    · simpa [lineageStep, reset, load, shift] using
        wordCaptureSound_succ initial inputs clock g.word sound.2

theorem lineage_sound (initial : ByteState) (inputs : Nat → ByteInput) (n : Nat) :
    LineageSound initial inputs n (lineageAt initial inputs n) := by
  induction n with
  | zero => exact lineageInitial_sound initial inputs
  | succ n ih => exact lineageStep_sound initial inputs n (lineageAt initial inputs n) ih

def taggedOctetTokens (w : TaggedOctet) : List TaggedBit :=
  [w.b7, w.b6, w.b5, w.b4, w.b3, w.b2, w.b1, w.b0]

theorem wordCaptureSound_member (initial : ByteState) (inputs : Nat → ByteInput)
    (bound : Nat) (w : TaggedOctet) (token : TaggedBit)
    (sound : WordCaptureSound initial inputs bound w)
    (member : token ∈ taggedOctetTokens w) : CaptureSound initial inputs bound token := by
  rcases sound with ⟨h7, h6, h5, h4, h3, h2, h1, h0⟩
  simp only [taggedOctetTokens, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with same | same | same | same | same | same | same | same
  · simpa [same] using h7
  · simpa [same] using h6
  · simpa [same] using h5
  · simpa [same] using h4
  · simpa [same] using h3
  · simpa [same] using h2
  · simpa [same] using h1
  · simpa [same] using h0

/-- Every captured token still present in the received byte names its actual
filtered SCL capture clock and corresponding sampled SDA, even after stalls,
resets, repeated samples, simultaneous load/shift, or arbitrary control changes. -/
theorem lineage_word_capture_source (initial : ByteState) (inputs : Nat → ByteInput)
    (n clock : Nat) (token : TaggedBit)
    (member : token ∈ taggedOctetTokens (lineageAt initial inputs n).word)
    (origin : token.origin = .capture clock) :
    clock < n ∧
    ((lineageStateAt initial inputs clock).bit.sampledScl &&
      !(lineageStateAt initial inputs clock).bit.delayedScl) = true ∧
    token.value = (lineageStateAt initial inputs clock).bit.sampledSda := by
  exact wordCaptureSound_member initial inputs n (lineageAt initial inputs n).word token
    (lineage_sound initial inputs n).2 member clock origin

/-- The same origin guarantee for the current bit-engine sample register. -/
theorem lineage_sample_capture_source (initial : ByteState) (inputs : Nat → ByteInput)
    (n clock : Nat) (origin : (lineageAt initial inputs n).sample.origin = .capture clock) :
    clock < n ∧
    ((lineageStateAt initial inputs clock).bit.sampledScl &&
      !(lineageStateAt initial inputs clock).bit.delayedScl) = true ∧
    (lineageAt initial inputs n).sample.value =
      (lineageStateAt initial inputs clock).bit.sampledSda := by
  exact (lineage_sound initial inputs n).1 clock origin

end Casper.Blocks.I2cInterface
