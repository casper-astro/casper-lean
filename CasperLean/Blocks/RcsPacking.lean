import CasperLean.Blocks.RcsTypes
import Std

/-!
Integer Constant domains and executable Concat/Mux arithmetic for the pinned
rcs subsystem. The domain check describes this resolved Lean model. The MATLAB
initializer does not perform it; vendor conversion/rejection outside these
domains remains an explicit correspondence boundary.
-/

namespace Casper.Rcs

def SectionLegal (s : SectionValues) : Prop :=
  0 ≤ s.revision ∧ s.revision < 268435456 ∧ 0 ≤ s.dirty ∧ s.dirty < 2

def RegisterLegal (c : RegisterValues) : Prop :=
  SectionLegal c.app ∧ SectionLegal c.lib ∧ 0 ≤ c.user ∧ c.user < 4294967296

instance sectionLegalDecidable (s : SectionValues) : Decidable (SectionLegal s) :=
  inferInstanceAs (Decidable (0 ≤ s.revision ∧ s.revision < 268435456 ∧
    0 ≤ s.dirty ∧ s.dirty < 2))

instance registerLegalDecidable (c : RegisterValues) : Decidable (RegisterLegal c) :=
  inferInstanceAs (Decidable (SectionLegal c.app ∧ SectionLegal c.lib ∧
    0 ≤ c.user ∧ c.user < 4294967296))

def validateConstants (c : RegisterValues) : Bool := decide (RegisterLegal c)

theorem constants_validation_complete (c : RegisterValues) :
    validateConstants c = true ↔ RegisterLegal c := by
  simp [validateConstants]

theorem constants_rejection_complete (c : RegisterValues) :
    validateConstants c = false ↔
      c.app.revision < 0 ∨ 268435456 ≤ c.app.revision ∨
      c.app.dirty < 0 ∨ 2 ≤ c.app.dirty ∨
      c.lib.revision < 0 ∨ 268435456 ≤ c.lib.revision ∨
      c.lib.dirty < 0 ∨ 2 ≤ c.lib.dirty ∨
      c.user < 0 ∨ 4294967296 ≤ c.user := by
  have hb : validateConstants c = false ↔ ¬(validateConstants c = true) := by
    cases validateConstants c <;> decide
  rw [hb, constants_validation_complete]
  simp only [RegisterLegal, SectionLegal]
  omega

/-- The resolved integer semantics of MATLAB uint32 before bit31 is cleared. -/
def saturateUint32 (t : Int) : Nat := min t.toNat 4294967295

def prepareTimestamp (t : Int) : Nat := saturateUint32 t % 2147483648

/-- Independent piecewise public description of timestamp preparation. -/
def timestampSpec (t : Int) : Nat :=
  if t < 0 then 0 else
  if 4294967295 < t then 2147483647 else t.toNat % 2147483648

theorem timestamp_prepare_complete (t : Int) :
    prepareTimestamp t = timestampSpec t := by
  unfold prepareTimestamp saturateUint32 timestampSpec
  split
  · rename_i ht
    have hz : t.toNat = 0 := by omega
    simp [hz]
  · rename_i ht
    split
    · rename_i hmax
      have hbound : 4294967295 ≤ t.toNat := by omega
      rw [Nat.min_eq_right hbound]
    · rename_i hmax
      have hbound : t.toNat ≤ 4294967295 := by omega
      rw [Nat.min_eq_left hbound]

theorem prepareTimestamp_lt (t : Int) : prepareTimestamp t < 2147483648 := by
  exact Nat.mod_lt _ (by decide)

theorem timestampSpec_lt (t : Int) : timestampSpec t < 2147483648 := by
  rw [← timestamp_prepare_complete]
  exact prepareTimestamp_lt t

theorem timestamp_negative (t : Int) (h : t < 0) : prepareTimestamp t = 0 := by
  rw [timestamp_prepare_complete]
  simp [timestampSpec, h]

theorem timestamp_saturates (t : Int) (h : 4294967295 < t) :
    prepareTimestamp t = 2147483647 := by
  rw [timestamp_prepare_complete]
  have hnonneg : ¬t < 0 := by omega
  simp [timestampSpec, hnonneg, h]

theorem timestamp_in_range (t : Int) (h0 : 0 ≤ t) (h1 : t ≤ 4294967295) :
    prepareTimestamp t = t.toNat % 2147483648 := by
  rw [timestamp_prepare_complete]
  have hn0 : ¬t < 0 := by omega
  have hn1 : ¬4294967295 < t := by omega
  simp [timestampSpec, hn0, hn1]

theorem timestamp_boundary_witnesses :
    prepareTimestamp (-1) = 0 ∧ prepareTimestamp 2147483648 = 0 ∧
    prepareTimestamp 4294967296 = 2147483647 := by decide

theorem timestamp_high_bit_collision :
    (0 : Int) ≠ 2147483648 ∧ prepareTimestamp 0 = prepareTimestamp 2147483648 := by
  decide

def timestampTag : Mode → Nat
  | .timestamp => 1
  | .git => 0
  | .svn => 0

def revisionType : Mode → Nat
  | .timestamp => 0
  | .git => 0
  | .svn => 1

theorem tag_widths (m : Mode) : timestampTag m < 2 ∧ revisionType m < 2 := by
  cases m <;> decide

/-- Concatenation treats the first input as the high bits. -/
def concatBits (lowWidth high low : Nat) : Nat := high * 2 ^ lowWidth + low

/-- The source Mux has two inputs, no enable, Full precision and zero latency. -/
def mux2 (selector input0 input1 : Nat) : Nat :=
  if selector = 0 then input0 else input1

def evalRevisionPayload (s : SectionValues) : Nat :=
  concatBits 28 (concatBits 1 (concatBits 1 (revisionType s.mode) 0) s.dirty.toNat)
    s.revision.toNat

def evalSection (s : SectionValues) : Nat :=
  concatBits 31 (timestampTag s.mode)
    (mux2 (timestampTag s.mode) (evalRevisionPayload s) (prepareTimestamp s.timestamp))

/-- Public arithmetic specification; it does not call the Concat/Mux evaluator. -/
def sectionSpec (s : SectionValues) : Nat :=
  match s.mode with
  | .timestamp => 2147483648 + timestampSpec s.timestamp
  | .git => s.dirty.toNat * 268435456 + s.revision.toNat
  | .svn => 1073741824 + s.dirty.toNat * 268435456 + s.revision.toNat

theorem revision_payload_arithmetic (s : SectionValues) :
    evalRevisionPayload s = revisionType s.mode * 1073741824 +
      s.dirty.toNat * 268435456 + s.revision.toNat := by
  simp only [evalRevisionPayload, concatBits]
  change ((revisionType s.mode * 2 + 0) * 2 + s.dirty.toNat) * 268435456 +
    s.revision.toNat = revisionType s.mode * 1073741824 +
      s.dirty.toNat * 268435456 + s.revision.toNat
  omega

theorem evalSection_eq_spec (s : SectionValues) : evalSection s = sectionSpec s := by
  rw [evalSection, revision_payload_arithmetic, timestamp_prepare_complete]
  cases hm : s.mode <;>
    simp [timestampTag, revisionType, mux2, concatBits, sectionSpec, hm] <;> omega

theorem section_legal_nat_bounds (s : SectionValues) (h : SectionLegal s) :
    s.revision.toNat < 268435456 ∧ s.dirty.toNat < 2 := by
  simp only [SectionLegal] at h
  omega

theorem revision_payload_lt (s : SectionValues) (h : SectionLegal s) :
    evalRevisionPayload s < 2147483648 := by
  have hr := (section_legal_nat_bounds s h).1
  have hd := (section_legal_nat_bounds s h).2
  have hm := (tag_widths s.mode).2
  rw [revision_payload_arithmetic]
  omega

theorem sectionSpec_lt (s : SectionValues) (h : SectionLegal s) :
    sectionSpec s < 4294967296 := by
  have hr := (section_legal_nat_bounds s h).1
  have hd := (section_legal_nat_bounds s h).2
  have ht := timestampSpec_lt s.timestamp
  cases hm : s.mode <;> simp only [sectionSpec, hm] <;> omega

theorem evalSection_lt (s : SectionValues) (h : SectionLegal s) :
    evalSection s < 4294967296 := by
  rw [evalSection_eq_spec]
  exact sectionSpec_lt s h

def decodeMode (word : Nat) : Mode :=
  if 2147483648 ≤ word then .timestamp else
  if 1073741824 ≤ word then .svn else .git

def decodeTimestamp (word : Nat) : Nat := word % 2147483648
def decodeRevision (word : Nat) : Nat := word % 268435456
def decodeDirty (word : Nat) : Nat := word / 268435456 % 2
def decodeReserved (word : Nat) : Nat := word / 536870912 % 2

theorem section_mode_decode (s : SectionValues) (h : SectionLegal s) :
    decodeMode (sectionSpec s) = s.mode := by
  have hr := (section_legal_nat_bounds s h).1
  have hd := (section_legal_nat_bounds s h).2
  have ht := timestampSpec_lt s.timestamp
  cases hm : s.mode
  · simp [sectionSpec, hm, decodeMode]
  · have h1 : ¬2147483648 ≤ s.dirty.toNat * 268435456 + s.revision.toNat := by omega
    have h2 : ¬1073741824 ≤ s.dirty.toNat * 268435456 + s.revision.toNat := by omega
    simp [sectionSpec, hm, decodeMode, h1, h2]
  · have h1 : ¬2147483648 ≤ 1073741824 + s.dirty.toNat * 268435456 +
        s.revision.toNat := by omega
    have h2 : 1073741824 ≤ 1073741824 + s.dirty.toNat * 268435456 +
        s.revision.toNat := by omega
    simp [sectionSpec, hm, decodeMode, h1, h2]

theorem timestamp_decode_complete (s : SectionValues) (hm : s.mode = .timestamp) :
    decodeTimestamp (sectionSpec s) = timestampSpec s.timestamp := by
  have ht := timestampSpec_lt s.timestamp
  simp only [sectionSpec, hm, decodeTimestamp]
  omega

theorem revision_decode_complete (s : SectionValues) (h : SectionLegal s)
    (hm : s.mode ≠ .timestamp) :
    decodeRevision (sectionSpec s) = s.revision.toNat ∧
    decodeDirty (sectionSpec s) = s.dirty.toNat ∧
    decodeReserved (sectionSpec s) = 0 ∧ sectionSpec s / 2147483648 = 0 := by
  have hr := (section_legal_nat_bounds s h).1
  have hd := (section_legal_nat_bounds s h).2
  cases he : s.mode
  · exact False.elim (hm he)
  · simp only [sectionSpec, he, decodeRevision, decodeDirty, decodeReserved]
    omega
  · simp only [sectionSpec, he, decodeRevision, decodeDirty, decodeReserved]
    omega

/-- Every public clause is stated without the executable evaluator. -/
def SectionContract (s : SectionValues) (word : Nat) : Prop :=
  word = sectionSpec s ∧ word < 4294967296 ∧ decodeMode word = s.mode ∧
  (s.mode = .timestamp → decodeTimestamp word = timestampSpec s.timestamp) ∧
  (s.mode ≠ .timestamp → decodeRevision word = s.revision.toNat ∧
    decodeDirty word = s.dirty.toNat ∧ decodeReserved word = 0 ∧ word / 2147483648 = 0)

theorem section_word_complete (s : SectionValues) (h : SectionLegal s) :
    SectionContract s (evalSection s) := by
  rw [evalSection_eq_spec]
  exact ⟨rfl, sectionSpec_lt s h, section_mode_decode s h,
    timestamp_decode_complete s, revision_decode_complete s h⟩

theorem mode_separation (a b : SectionValues) (ha : SectionLegal a)
    (hb : SectionLegal b) (hm : a.mode ≠ b.mode) : evalSection a ≠ evalSection b := by
  intro he
  have hd := congrArg decodeMode he
  rw [evalSection_eq_spec, evalSection_eq_spec,
    section_mode_decode a ha, section_mode_decode b hb] at hd
  exact hm hd

theorem revision_fields_injective (a b : SectionValues) (ha : SectionLegal a)
    (hb : SectionLegal b) (hma : a.mode ≠ .timestamp) (hmb : b.mode ≠ .timestamp)
    (he : evalSection a = evalSection b) :
    a.mode = b.mode ∧ a.revision = b.revision ∧ a.dirty = b.dirty := by
  have hw : sectionSpec a = sectionSpec b := by simpa only [evalSection_eq_spec] using he
  have hm := congrArg decodeMode hw
  rw [section_mode_decode a ha, section_mode_decode b hb] at hm
  have har := revision_decode_complete a ha hma
  have hbr := revision_decode_complete b hb hmb
  have hr := congrArg decodeRevision hw
  have hd := congrArg decodeDirty hw
  rw [har.1, hbr.1] at hr
  rw [har.2.1, hbr.2.1] at hd
  simp only [SectionLegal] at ha hb
  exact ⟨hm, by omega, by omega⟩

def witnessSection (m : Mode) (timestamp : Int := 0) : SectionValues :=
  { mode := m, timestamp := timestamp, revision := 0, dirty := 1 }

theorem witnessSection_legal (m : Mode) (timestamp : Int) :
    SectionLegal (witnessSection m timestamp) := by
  simp [SectionLegal, witnessSection]

def witnessRegisters (appMode libMode : Mode) (user : Int) : RegisterValues :=
  { app := witnessSection appMode, lib := witnessSection libMode, user := user }

theorem all_mode_pairs_productive (appMode libMode : Mode) (user : Int)
    (h0 : 0 ≤ user) (h1 : user < 4294967296) :
    RegisterLegal (witnessRegisters appMode libMode user) ∧
    SectionContract (witnessSection appMode) (evalSection (witnessSection appMode)) ∧
    SectionContract (witnessSection libMode) (evalSection (witnessSection libMode)) := by
  exact ⟨⟨witnessSection_legal _ _, witnessSection_legal _ _, h0, h1⟩,
    section_word_complete _ (witnessSection_legal _ _),
    section_word_complete _ (witnessSection_legal _ _)⟩

theorem invalid_dirty_is_not_boolean (m : Mode) :
    ¬SectionLegal { mode := m, timestamp := 0, revision := 0, dirty := 2 } := by
  simp [SectionLegal]

theorem negative_revision_is_not_unsigned (m : Mode) :
    ¬SectionLegal { mode := m, timestamp := 0, revision := -1, dirty := 0 } := by
  simp [SectionLegal]

theorem oversized_revision_is_not_wrapped (m : Mode) :
    ¬SectionLegal { mode := m, timestamp := 0, revision := 268435456, dirty := 0 } := by
  simp [SectionLegal]

theorem user_bounds_exact (c : RegisterValues) (h : RegisterLegal c) :
    (c.user.toNat : Int) = c.user ∧ c.user.toNat < 4294967296 := by
  simp only [RegisterLegal] at h
  omega

theorem user_boundary_witnesses :
    validateConstants (witnessRegisters .git .svn (-1)) = false ∧
    validateConstants (witnessRegisters .git .svn 4294967295) = true ∧
    validateConstants (witnessRegisters .git .svn 4294967296) = false := by
  decide

end Casper.Rcs
