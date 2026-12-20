import CasperLean.Blocks.ReorderFamilyDoubleService

/-!
Word interpretation, useful operation, and positive source witnesses at 6989d899e.
Physical typing is explicit: the total symbolic interpreter also accepts words
outside this domain, but those extensions are not physical interface claims.
-/

namespace Casper.ReorderFamily

def CanonicalWord (word : Word) : Prop := word.bits < 2 ^ word.width

def SameWordType (left right : Word) : Prop :=
  left.width = right.width ∧ left.signed = right.signed ∧
    left.binaryPoint = right.binaryPoint

def LegalInputWords (c : Resolved) (trace : Nat → Input) : Prop :=
  ∀ time lane, lane < c.lanes →
    0 < ((trace time).data lane).width ∧
    CanonicalWord ((trace time).data lane) ∧
    SameWordType ((trace time).data lane) ((trace 0).data lane) ∧
    (isWide c = true → c.raw.nBits.toNat ≤ ((trace time).data lane).width)

def LegalInitialWords (c : Resolved) (trace : Nat → Input)
    (vendorInitial : Nat → LaneData) : Prop :=
  ∀ address lane, lane < c.lanes →
    CanonicalWord (vendorInitial address lane) ∧
    SameWordType (vendorInitial address lane) ((trace 0).data lane)

def decodeInteger (word : Word) : Int :=
  if word.signed && decide (2 ^ (word.width - 1) ≤ word.bits) then
    Int.ofNat word.bits - Int.ofNat (2 ^ word.width)
  else Int.ofNat word.bits

theorem zero_word_canonical (word : Word) : CanonicalWord (zeroWord word) := by
  exact Nat.two_pow_pos word.width

theorem unpacked_preserves_word (c : Resolved) (word : Word)
    (h : isWide c = false) : encodeData c word = word := by
  simp [encodeData, h]

theorem unpacked_preserves_integer (c : Resolved) (word : Word)
    (h : isWide c = false) : decodeInteger (encodeData c word) = decodeInteger word := by
  rw [unpacked_preserves_word c word h]

theorem packed_word_exact (c : Resolved) (word : Word) (h : isWide c = true) :
    (encodeData c word).bits =
      (word.bits / 2 ^ (word.width - c.raw.nBits.toNat)) % 2 ^ c.raw.nBits.toNat ∧
    (encodeData c word).width = c.raw.nBits.toNat ∧
    (encodeData c word).signed = false ∧
    (encodeData c word).binaryPoint = 0 := by
  simp [encodeData, h]

theorem encoded_word_canonical (c : Resolved) (word : Word)
    (hword : CanonicalWord word) : CanonicalWord (encodeData c word) := by
  cases wide : isWide c with
  | false => simpa [encodeData, wide] using hword
  | true =>
    simp only [encodeData, wide, ite_true, CanonicalWord]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem signed_negative_word_is_preserved :
    decodeInteger (encodeData (resolveEmission (makeRawPlan doubleWitness 2))
      ⟨255, 8, true, -3⟩) = -1 := by decide

def taggedWord (time lane : Nat) : Word :=
  ⟨(time + 1024 * lane) % 65536, 16, false, 0⟩

def taggedTrace (time : Nat) : Input :=
  ⟨false, true, taggedWord time⟩

def zeroVendor : Nat → LaneData := fun _ _ => ⟨0, 16, false, 0⟩

def identityConfig : Resolved := resolveEmission (makeRawPlan identityWitness 1)
def involutionConfig : Resolved := resolveEmission (makeRawPlan involutionWitness 2)
def generalConfig : Resolved := resolveEmission (makeRawPlan generalWitness 3)
def doubleConfig : Resolved := resolveEmission (makeRawPlan doubleWitness 2)
def duplicateConfig : Resolved :=
  resolveEmission (makeRawPlan { map := [0, 0], doubleBuffer := 1 } 2)
def softwareWitness : RawConfig :=
  { map := [1, 0], mapLatency := 2, softwareControlled := true }
def softwareConfig : Resolved := resolveEmission (makeRawPlan softwareWitness 2)
def threeLaneWitness : RawConfig := { map := [1, 0], nInputs := 3 }
def threeLaneConfig : Resolved := resolveEmission (makeRawPlan threeLaneWitness 2)

theorem singleton_identity_produces :
    (circuitAt identityConfig taggedTrace zeroVendor 3).origin = some 0 ∧
    (circuitAt identityConfig taggedTrace zeroVendor 4).origin = some 1 := by decide

theorem valid_is_not_a_fill_detector :
    (circuitAt identityConfig taggedTrace zeroVendor 2).valid = true ∧
    (circuitAt identityConfig taggedTrace zeroVendor 2).origin = none := by decide

theorem involution_two_lanes_produce :
    (circuitAt involutionConfig taggedTrace zeroVendor 6).origin = some 1 ∧
    (circuitAt involutionConfig taggedTrace zeroVendor 6).data.map Word.bits = [1, 1025] := by
  decide

theorem double_buffer_is_gather :
    (circuitAt doubleConfig taggedTrace zeroVendor 8).origin = some 1 ∧
    (circuitAt doubleConfig taggedTrace zeroVendor 9).origin = some 2 ∧
    (circuitAt doubleConfig taggedTrace zeroVendor 10).origin = some 0 ∧
    (circuitAt doubleConfig taggedTrace zeroVendor 11).origin = some 3 := by decide

theorem duplicate_map_duplicates_event :
    (circuitAt duplicateConfig taggedTrace zeroVendor 6).origin = some 0 ∧
    (circuitAt duplicateConfig taggedTrace zeroVendor 7).origin = some 0 := by decide

/-- With CASPER-062 fixed, the signed two's-complement initializer produces the
exact unsigned identity map `[0, 1, 2, 3]` with zero saturation. -/
theorem initial_map_is_identity :
    (List.range 4).map (fun address => (initialMapMemory generalConfig address).value) =
      [0, 1, 2, 3] := by decide

/-- With CASPER-061 and CASPER-062 fixed, the 4-slot order-3 higher-order
drawing forwards in-flight map writes and delivers the exact permuted frames. -/
theorem higher_order_forwarded_frame_produces :
    (List.range 4).map (fun slot =>
      (circuitAt generalConfig taggedTrace zeroVendor (8 + slot)).origin) =
        [some 1, some 2, some 0, some 3] ∧
    (List.range 4).map (fun slot =>
      (circuitAt generalConfig taggedTrace zeroVendor (12 + slot)).origin) =
        [some 5, some 6, some 4, some 7] := by decide

/-- End-to-end reads across phase changes, including a full three-frame map
orbit. Origins distinguish samples even if the stored payloads are equal. -/
def repeatedOrigins (c : Resolved) (count : Nat) : List (Option Nat) :=
  (List.range count).map fun i =>
    (circuitAt c (perFrameTrace c taggedWord) zeroVendor
      (1 + frameLength c + outputDelay c + i)).origin

set_option maxHeartbeats 1000000 in
theorem per_frame_permutations :
    repeatedOrigins involutionConfig 6 = [some 2, some 1, some 4, some 3, some 6, some 5] ∧
    repeatedOrigins generalConfig 12 =
      [some 2, some 3, some 1, some 4, some 6, some 7, some 5, some 8,
       some 10, some 11, some 9, some 12] ∧
    repeatedOrigins doubleConfig 8 =
      [some 2, some 3, some 1, some 4, some 6, some 7, some 5, some 8] := by
  decide

def fallbackConfig : Resolved := resolveEmission (makeRawPlan initializerDefaults 4)

theorem higher_order_fallback_frame_produces :
    (List.range 8).map (fun slot =>
      (circuitAt fallbackConfig taggedTrace zeroVendor (13 + slot)).origin) =
        [some 0, some 7, some 1, some 3, some 2, some 5, some 6, some 4] := by decide

/-- Software-controlled mode resolves cleanly and delivers the permuted frame (CASPER-170). -/
theorem software_mode_resolves_and_produces :
    resolve softwareWitness = .ready softwareConfig ∧
    sharedBramRegPrim softwareConfig.mapLatency = true ∧
    sharedBramRegCore softwareConfig.mapLatency = false ∧
    (circuitAt softwareConfig taggedTrace zeroVendor 7).origin = some 1 ∧
    (circuitAt softwareConfig taggedTrace zeroVendor 8).origin = some 0 := by decide

/-- Non-power-of-two 3-lane input count resolves with `repLatency = ceil(log2(3)) = 2`
and delivers all three parallel lanes (CASPER-263). -/
theorem three_lane_resolves_and_produces :
    resolve threeLaneWitness = .ready threeLaneConfig ∧
    threeLaneConfig.repLatency = 2 ∧
    (circuitAt threeLaneConfig taggedTrace zeroVendor 7).origin = some 1 ∧
    (circuitAt threeLaneConfig taggedTrace zeroVendor 7).data.map Word.bits =
      [1, 1025, 2049] := by decide

def stoppedSyncTrace (time : Nat) : Input :=
  ⟨time == 0, false, taggedWord time⟩

theorem sync_stretches_during_stall :
    (circuitAt identityConfig stoppedSyncTrace zeroVendor 3).syncOut = true ∧
    (circuitAt identityConfig stoppedSyncTrace zeroVendor 4).syncOut = true ∧
    (circuitAt identityConfig stoppedSyncTrace zeroVendor 4).valid = false := by decide

theorem reset_beats_simultaneous_enable (c : Resolved) (s : State)
    (hmode : c.mode ≠ .identity) (first : s.seenSync = false) (data : LaneData) :
    nextCounter c ⟨true, true, data⟩ s = 0 := by
  cases mode : c.mode with
  | identity => exact False.elim (hmode mode)
  | inplaceTwo => simp [nextCounter, mode, addressSync, first, mode_beq_eq_decide]
  | inplaceGeneral => simp [nextCounter, mode, addressSync, first, mode_beq_eq_decide]
  | doubleBuffer => simp [nextCounter, mode, addressSync, first, mode_beq_eq_decide]

theorem tagged_input_words_legal (c : Resolved) (hwide : isWide c = false) :
    LegalInputWords c taggedTrace := by
  intro time lane _
  refine ⟨(show 0 < 16 from by decide), Nat.mod_lt _ (by decide), ?_, ?_⟩
  · exact ⟨rfl, rfl, rfl⟩
  · intro impossible
    rw [hwide] at impossible
    contradiction

theorem tagged_vendor_words_legal (c : Resolved) :
    LegalInitialWords c taggedTrace zeroVendor := by
  intro address lane _
  exact ⟨(show 0 < 2 ^ 16 from by decide), rfl, rfl, rfl⟩

def constantTrace (_time : Nat) : Input :=
  ⟨false, true, fun _ => ⟨42, 16, false, 0⟩⟩

theorem equal_payloads_keep_distinct_input_events :
    (circuitAt identityConfig constantTrace zeroVendor 3).data =
      (circuitAt identityConfig constantTrace zeroVendor 4).data ∧
    (circuitAt identityConfig constantTrace zeroVendor 3).origin = some 0 ∧
    (circuitAt identityConfig constantTrace zeroVendor 4).origin = some 1 := by decide

def wideConfig : Resolved := resolveEmission (makeRawPlan wideWitness 2)

def wideTrace (time : Nat) : Input :=
  ⟨false, true, fun lane =>
    ⟨(2 ^ 79 + 32768 * (time + 1024 * lane)) % 2 ^ 80, 80, true, -7⟩⟩

def wideVendor : Nat → LaneData := fun _ _ => ⟨0, 80, true, -7⟩

theorem wide_input_words_legal : LegalInputWords wideConfig wideTrace := by
  intro time lane _
  refine ⟨(show 0 < 80 from by decide), Nat.mod_lt _ (by decide), ?_, ?_⟩
  · exact ⟨rfl, rfl, rfl⟩
  · intro _
    change 65 ≤ 80
    decide

theorem wide_two_chunks_produce_unsigned_high_bits :
    (circuitAt wideConfig wideTrace wideVendor 7).origin = some 1 ∧
    (circuitAt wideConfig wideTrace wideVendor 7).data =
      [⟨18446744073709551617, 65, false, 0⟩] := by decide

/-- An enabled input clock produces exactly one delayed valid clock in every
represented mode. This sideband service fact is separate from memory fill. -/
theorem valid_event_delivery (c : Resolved) (trace : Nat → Input)
    (vendorInitial : Nat → LaneData) (event : Nat) (enabled : (trace event).en = true) :
    (circuitAt c trace vendorInitial (event + outputDelay c)).valid = true := by
  rw [public_valid_exact]
  have ready : ¬event + outputDelay c < outputDelay c := by omega
  simp [clockDelay, ready, enabled]

theorem valid_continuous_progress (c : Resolved) (trace : Nat → Input)
    (vendorInitial : Nat → LaneData) (enabled : ∀ event, (trace event).en = true) :
    ∀ event, (circuitAt c trace vendorInitial (event + outputDelay c)).valid = true := by
  intro event
  exact valid_event_delivery c trace vendorInitial event (enabled event)

theorem valid_delivery_clocks_injective (c : Resolved) (first second : Nat)
    (same : first + outputDelay c = second + outputDelay c) : first = second := by
  omega

end Casper.ReorderFamily
