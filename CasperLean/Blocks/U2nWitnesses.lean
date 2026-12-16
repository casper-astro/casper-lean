import CasperLean.Blocks.U2nContract

/-!
Productive, absent-input and source-defect witnesses for the resolved u2n model.
The images here are explicit resolved word images. They do not assert equality
with MATLAB's transcendental initialization expressions or vendor conversion.
-/
namespace Casper.U2n

def constantImages (radial phase : Nat) : Images :=
  ⟨fun _ => radial, fun _ => phase⟩

def constantInput (word : Nat) : Signal := fun _ => some word

/-- All configurations admit a total history. The two outputs deliver the exact
resolved product at every filled clock, independent of inherited input format. -/
theorem constant_image_delivery (c : Config) (radial phase word t : Nat) :
    output c (constantImages radial phase) (constantInput word) (t + 10) =
      (some (pack c (fullProduct c.logWidth radial phase)),
       some (pack c (fullProduct c.logWidth radial phase))) := by
  rw [complete_contract]
  simp only [specification, filled_contract]
  simp [constantImages, constantInput, radialRaw, sineRaw, combine,
    productWordSpec, fullProduct, signed8, pack]

/-- Every positive radial width has an unbounded productive negative history.
No restriction on binary points, signed input metadata, or input width is used. -/
theorem negative_productive_history (c : Config) (hc : 0 < c.logWidth) (t : Nat) :
    output c (constantImages 1 255) (constantInput 0) (t + 10) =
      (some (pack c (fullProduct c.logWidth 1 255)),
       some (pack c (fullProduct c.logWidth 1 255))) ∧
    signedDecode (c.logWidth + 8) (fullProduct c.logWidth 1 255) = -1 ∧
    fullProduct c.logWidth 1 255 ≠ 0 := by
  exact ⟨constant_image_delivery c 1 255 0 t, negative_witness c.logWidth hc⟩

/-- Positive output, with the largest positive signed eight-bit phase word. -/
theorem positive_productive_history (c : Config) (hc : 0 < c.logWidth) (t : Nat) :
    output c (constantImages 1 127) (constantInput 0) (t + 10) =
      (some (pack c (fullProduct c.logWidth 1 127)),
       some (pack c (fullProduct c.logWidth 1 127))) ∧
    signedDecode (c.logWidth + 8) (fullProduct c.logWidth 1 127) = 127 ∧
    fullProduct c.logWidth 1 127 ≠ 0 := by
  exact ⟨constant_image_delivery c 1 127 0 t, positive_witness c.logWidth hc⟩

/-- The zero-image class is productive too; zero payload is not absence. -/
theorem zero_image_delivery (c : Config) (phase word t : Nat) :
    output c (constantImages 0 phase) (constantInput word) (t + 10) =
      (some (pack c 0), some (pack c 0)) := by
  simpa only [fullProduct_zero_left] using constant_image_delivery c 0 phase word t

/-- Every total service history has present zero output throughout the ten-cycle
startup. The image and all later words are arbitrary, and no output is assumed. -/
theorem total_startup_zero (c : Config) (images : Images) (input : Signal)
    (h : ∀ k, ∃ w, input k = some w) (t : Nat) (ht : t < 10) :
    output c images input t = (some (pack c 0), some (pack c 0)) := by
  rw [complete_contract]
  by_cases h3 : t < 3
  · simp [specification, rawSpec, h3, pack]
  · obtain ⟨s, hs⟩ := eval_present c images input h sineDelay (t - 3)
    obtain ⟨q, hq⟩ := eval_present c images input h cosineDelay (t - 3)
    rw [sine_contract] at hs
    rw [cosine_contract] at hq
    have hr : radialSpec c images input (t - 3) = some 0 := by
      simp [radialSpec, show t - 3 < 7 by omega]
    simp only [specification, rawSpec, if_neg h3, hr, hs, hq]
    simp [combine, productWordSpec, pack]

/-- A single absent input clock amid present zeros. Absence is not a stall. -/
def gapInput (missing : Nat) : Signal := fun t => if t = missing then none else some 0

theorem missing_radial_event (c : Config) (images : Images) (t : Nat) :
    output c images (gapInput t) (t + 10) = (none, none) := by
  rw [complete_contract]
  simp only [specification, filled_contract]
  simp [gapInput, combine]

theorem missing_older_angular_event (c : Config) (images : Images) (t : Nat) :
    output c images (gapInput (t + 4)) (t + 10) = (none, none) := by
  rw [complete_contract]
  simp only [specification, filled_contract]
  simp [gapInput, combine, show t ≠ t + 4 by omega,
    show t + 5 ≠ t + 4 by omega]

/-- Only the cosine output consumes the later low-nine-bit event. -/
theorem missing_later_angular_event (c : Config) (radial phase t : Nat) :
    output c (constantImages radial phase) (gapInput (t + 5)) (t + 10) =
      (some (pack c (fullProduct c.logWidth radial phase)), none) := by
  rw [complete_contract]
  simp only [specification, filled_contract]
  simp [gapInput, constantImages, radialRaw, sineRaw, combine, productWordSpec,
    fullProduct, signed8, pack, show t ≠ t + 5 by omega,
    show t + 4 ≠ t + 5 by omega]

/-- An absent current input does not suppress already-filled outputs whose
recorded source events are older. This distinguishes missing data from enable. -/
theorem unrelated_gap_does_not_stall (c : Config) (radial phase t : Nat) :
    output c (constantImages radial phase) (gapInput (t + 10)) (t + 10) =
      (some (pack c (fullProduct c.logWidth radial phase)),
       some (pack c (fullProduct c.logWidth radial phase))) := by
  rw [complete_contract]
  simp only [specification, filled_contract]
  simp [gapInput, constantImages, radialRaw, sineRaw, combine, productWordSpec,
    fullProduct, signed8, pack, show t ≠ t + 10 by omega,
    show t + 4 ≠ t + 10 by omega, show t + 5 ≠ t + 10 by omega]

/-- Equal payloads cannot conceal the circuit's distinct contributing clocks. -/
theorem equal_payload_distinct_events (c : Config) (t : Nat) :
    output c (constantImages 1 255) (constantInput 0) (t + 10) =
      (some (pack c (fullProduct c.logWidth 1 255)),
       some (pack c (fullProduct c.logWidth 1 255))) ∧
    origins n1 (t + 10) = [t, t + 4] ∧
    origins n2 (t + 10) = [t, t + 4, t + 4, t + 4, t + 5] ∧
    constantInput 0 t = constantInput 0 (t + 4) ∧ t ≠ t + 4 := by
  exact ⟨constant_image_delivery c 1 255 0 t,
    (event_identity t).1, (event_identity t).2, rfl, by omega⟩

theorem unit_radial_decode (width phase : Nat) (hw : 0 < width) :
    signedDecode (width + 8) (fullProduct width 1 phase) = signed8 phase := by
  have hr : 1 % 2 ^ width = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (Nat.ne_of_gt hw))
  rw [fullProduct_decode, hr]
  simp

/-- Explicit finite resolved words, with ordinary representable positive values
at the three addresses used to distinguish the two source timing defects. -/
def counterexampleImages : Images :=
  ⟨fun _ => 1, fun a => if a = 256 then 91 else if a = 768 then 91
    else if a = 896 then 49 else 0⟩

def counterexampleHistory : Signal :=
  fun t => some (if t = 4 then 256 else if t = 5 then 384 else 0)

theorem counterexample_images_representable (a : Nat) :
    counterexampleImages.radial a = 1 ∧ counterexampleImages.sine a < 128 := by
  constructor
  · rfl
  · simp only [counterexampleImages]
    split_ifs <;> omega

theorem counterexample_raw_output (c : Config) (hc : 0 < c.logWidth) :
    rawSpec c counterexampleImages counterexampleHistory 10 =
      (some (fullProduct c.logWidth 1 91), some (fullProduct c.logWidth 1 49)) := by
  have hr : 1 % 2 ^ c.logWidth = 1 :=
    Nat.mod_eq_of_lt (Nat.one_lt_two_pow (Nat.ne_of_gt hc))
  simpa [counterexampleImages, counterexampleHistory, cosineAddress, radialRaw,
    sineRaw, combine, productWordSpec, fullProduct, signed8, hr]
    using filled_contract c counterexampleImages counterexampleHistory 0

/-- The executable outputs, not merely address calculations, expose both event
mixing defects for every positive radial width and arbitrary metadata. -/
theorem counterexample_output (c : Config) (hc : 0 < c.logWidth) :
    output c counterexampleImages counterexampleHistory 10 =
      (some (pack c (fullProduct c.logWidth 1 91)),
       some (pack c (fullProduct c.logWidth 1 49))) := by
  rw [complete_contract]
  simp only [specification, counterexample_raw_output c hc]
  rfl

/-- The undelayed cosine low bits change a decoded payload from 91 to 49. -/
theorem cosine_payload_counterexample (width : Nat) (hw : 0 < width) :
    signedDecode (width + 8) (fullProduct width 1 49) = 49 ∧
    signedDecode (width + 8) (fullProduct width 1 91) = 91 ∧
    fullProduct width 1 49 ≠ fullProduct width 1 91 := by
  have h49 : signedDecode (width + 8) (fullProduct width 1 49) = 49 := by
    rw [unit_radial_decode width 49 hw]
    norm_num [signed8]
  have h91 : signedDecode (width + 8) (fullProduct width 1 91) = 91 := by
    rw [unit_radial_decode width 91 hw]
    norm_num [signed8]
  refine ⟨h49, h91, ?_⟩
  intro he
  have h := congrArg (signedDecode (width + 8)) he
  rw [h49, h91] at h
  norm_num at h

/-- The first output uses the later angular event, producing 91 instead of the
zero from the radial event's own phase. The resolved witness avoids +1 overflow. -/
theorem radial_phase_payload_counterexample (width : Nat) (hw : 0 < width) :
    counterexampleImages.sine 0 = 0 ∧ counterexampleImages.sine 256 = 91 ∧
    fullProduct width 1 91 ≠ 0 := by
  refine ⟨rfl, rfl, ?_⟩
  have hd : signedDecode (width + 8) (fullProduct width 1 91) = 91 :=
    (cosine_payload_counterexample width hw).2.1
  intro hz
  rw [hz, signedDecode_zero] at hd
  norm_num at hd

/-! ### Source-derived catalog values

`counterexampleImages` uses a constant unit radial image, so its raw products are
91 and 49. The catalog radial expression at address 0 is
`round(128*sqrt(-2*log(1/2048))) = 500` (computed outside Lean from the pinned
initVector; exact in the default unsigned `(9,7)` format), and the catalog phase
expression `round(128*sin(2*pi*a/2048))` gives 91 at addresses 256 and 768 and 49
at address 896. The images below carry exactly those in-range catalog words at
the addresses the witness history reads; MATLAB evaluation itself is not claimed. -/

/-- Resolved images holding the catalog radial word 500 at address 0 and the
catalog phase words 91, 91, 49 at addresses 256, 768, 896. -/
def sourceCounterexampleImages : Images :=
  ⟨fun a => if a = 0 then 500 else 0, counterexampleImages.sine⟩

theorem source_counterexample_images_values :
    sourceCounterexampleImages.radial 0 = 500 ∧
    sourceCounterexampleImages.sine 256 = 91 ∧
    sourceCounterexampleImages.sine 768 = 91 ∧
    sourceCounterexampleImages.sine 896 = 49 ∧
    500 < 2 ^ 9 ∧ 91 < 128 ∧ 49 < 128 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩ <;> norm_num

/-- With the catalog radial word 500, the same history yields source-derived raw
products 500*91 and 500*49 for every radial width admitting 500 (including default 9). -/
theorem source_counterexample_raw_output (c : Config) (hc : 9 ≤ c.logWidth) :
    rawSpec c sourceCounterexampleImages counterexampleHistory 10 =
      (some (fullProduct c.logWidth 500 91), some (fullProduct c.logWidth 500 49)) := by
  have hr : 500 % 2 ^ c.logWidth = 500 :=
    Nat.mod_eq_of_lt (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hc))
  simpa [sourceCounterexampleImages, counterexampleImages, counterexampleHistory,
    cosineAddress, radialRaw, radialIndex, sineRaw, combine, productWordSpec, fullProduct,
    signed8, hr]
    using filled_contract c sourceCounterexampleImages counterexampleHistory 0

/-- Executable outputs on the source-derived images decode to 45500 (later
angular event, address 256) and 24500 (cosine low-bit bypass, address 896 instead
of the coherent address 768 whose word would give 45500). -/
theorem source_counterexample_output (c : Config) (hc : 9 ≤ c.logWidth) :
    output c sourceCounterexampleImages counterexampleHistory 10 =
      (some (pack c (fullProduct c.logWidth 500 91)),
       some (pack c (fullProduct c.logWidth 500 49))) ∧
    signedDecode (c.logWidth + 8) (fullProduct c.logWidth 500 91) = 45500 ∧
    signedDecode (c.logWidth + 8) (fullProduct c.logWidth 500 49) = 24500 ∧
    cosineAddress 256 384 = 896 ∧ cosineAddress 256 256 = 768 := by
  have hr : 500 % 2 ^ c.logWidth = 500 :=
    Nat.mod_eq_of_lt (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hc))
  refine ⟨?_, ?_, ?_, cosine_bypass_counterexample.1, cosine_bypass_counterexample.2.1⟩
  · rw [complete_contract]
    simp only [specification, source_counterexample_raw_output c hc]
    rfl
  · rw [fullProduct_decode, hr]; norm_num [signed8]
  · rw [fullProduct_decode, hr]; norm_num [signed8]

end Casper.U2n
