import Std

/-!
Resolved configuration of xps_library/ADCs/rfdc at
399af2dbf3766648359443b6389f79f72bb1368b. This module represents the
mask's architectural selection and requests, not Xilinx converter physics.
String parsing and GUI execution are boundaries. The exact drawing-state comparison
is represented after its frontend inputs have been resolved.
-/
namespace Casper.Blocks.Rfdc

inductive Architecture where
  | dual | quad
  deriving DecidableEq

def Architecture.slices : Architecture → Nat
  | .dual => 2
  | .quad => 4

inductive Part where
  | p28 | p29 | p39 | p48 | p49 | invalid
  deriving DecidableEq

structure Platform where
  generation : Nat
  adcArchitecture : Architecture
  dacArchitecture : Architecture
  dacTiles : Nat
  minimumRate : Nat
  maximumRate : Nat
  deriving DecidableEq

def platform28 : Platform := ⟨1, .dual, .quad, 2, 1000, 4096⟩
def platform29 : Platform := ⟨1, .quad, .quad, 4, 500, 2058⟩
def platform48 : Platform := ⟨3, .dual, .dual, 4, 500, 5000⟩
def platform49 : Platform := ⟨3, .quad, .quad, 4, 500, 2500⟩

inductive Fault where
  | sysgenCount | invalidPart | generation2Unassigned
  | noTile | noSlice (tile : Nat) | adcMtsBase | dacMtsBase
  | evenMixer (tile slice : Nat) | oddMixer (tile slice : Nat)
  deriving DecidableEq

def resolveArchitecture (count : Nat) (part : Part) : Except Fault Platform :=
  if count ≠ 1 then .error .sysgenCount else
  match part with
  | .p28 => .ok platform28
  | .p29 => .ok platform29
  | .p39 => .error .generation2Unassigned
  | .p48 => .ok platform48
  | .p49 => .ok platform49
  | .invalid => .error .invalidPart

/-- Independent table, including the missing generation-2 architecture case. -/
def ArchitectureContract (count : Nat) (part : Part)
    (result : Except Fault Platform) : Prop :=
  (count ≠ 1 ∧ result = .error .sysgenCount) ∨
  (count = 1 ∧
    ((part = .p28 ∧ result = .ok ⟨1, .dual, .quad, 2, 1000, 4096⟩) ∨
     (part = .p29 ∧ result = .ok ⟨1, .quad, .quad, 4, 500, 2058⟩) ∨
     (part = .p39 ∧ result = .error .generation2Unassigned) ∨
     (part = .p48 ∧ result = .ok ⟨3, .dual, .dual, 4, 500, 5000⟩) ∨
     (part = .p49 ∧ result = .ok ⟨3, .quad, .quad, 4, 500, 2500⟩) ∨
     (part = .invalid ∧ result = .error .invalidPart)))

theorem architecture_resolution (count : Nat) (part : Part)
    (result : Except Fault Platform) :
    resolveArchitecture count part = result ↔ ArchitectureContract count part result := by
  by_cases h : count = 1 <;> cases part <;>
    simp [resolveArchitecture, ArchitectureContract, h,
      platform28, platform29, platform48, platform49, eq_comm]

inductive DataMode where
  | real | iq | other
  deriving DecidableEq

inductive MixerMode where
  | realReal | realIq | iqIq | iqReal | off | other
  deriving DecidableEq

structure SliceConfig where
  enabled : Bool
  dataMode : DataMode
  mixerOff : Bool
  mixerMode : MixerMode
  samplesPerCycle : Int
  deriving DecidableEq

def disabledSlice : SliceConfig := ⟨false, .real, false, .realReal, 8⟩

structure Config where
  tileEnabled : Nat → Bool
  adcSlice : Nat → Nat → SliceConfig
  dacSlice : Nat → Nat → SliceConfig
  adcMts : Nat → Bool
  dacMts : Nat → Bool
  realtime : Bool
  /-- Resolved observation returned by same_state_exact for the complete drawing state. -/
  sameState : Bool
  force : Bool

/-- No positivity check is inserted: rfdc_mask requests 16*SPC verbatim. -/
def requestedWidth (c : SliceConfig) : Int := 16 * c.samplesPerCycle

theorem requested_width_positive (c : SliceConfig) :
    0 < requestedWidth c ↔ 0 < c.samplesPerCycle := by
  simp only [requestedWidth]
  omega

theorem requested_width_zero (c : SliceConfig) :
    requestedWidth c = 0 ↔ c.samplesPerCycle = 0 := by
  simp only [requestedWidth]
  omega

theorem requested_width_negative (c : SliceConfig) :
    requestedWidth c < 0 ↔ c.samplesPerCycle < 0 := by
  simp only [requestedWidth]
  omega

def sliceEnabled (p : Platform) (c : Config) (t a : Nat) : Bool :=
  if t < 4 then (c.adcSlice t a).enabled else (c.dacSlice (t - 4) a).enabled

def sliceCount (p : Platform) (t : Nat) : Nat :=
  if t < 4 then p.adcArchitecture.slices else p.dacArchitecture.slices

def tileHasSlice (p : Platform) (c : Config) (t : Nat) : Bool :=
  (List.range (sliceCount p t)).any (sliceEnabled p c t)

def checkedTiles (p : Platform) : List Nat := List.range (4 + p.dacTiles)

def missingSliceTiles (p : Platform) (c : Config) : List Nat :=
  (checkedTiles p).filter fun t => c.tileEnabled t && !(tileHasSlice p c t)

/-- Validation order before the state comparison, matching rfdc_mask. -/
def validateTiles (p : Platform) (c : Config) : Option Fault :=
  if (checkedTiles p).any c.tileEnabled then
    match missingSliceTiles p c with
    | [] => none
    | t :: _ => some (.noSlice t)
  else some .noTile

/-- A tile is legal exactly when it is disabled or has a selected source slice. -/
def ValidTile (p : Platform) (c : Config) (t : Nat) : Prop :=
  c.tileEnabled t = false ∨
    ∃ a, a < sliceCount p t ∧ sliceEnabled p c t a = true

/-- Ordered independent validation relation: no filtering implementation is used. -/
inductive FirstInvalidTile (p : Platform) (c : Config) : List Nat → Option Fault → Prop where
  | empty : FirstInvalidTile p c [] none
  | valid {t ts out} : ValidTile p c t → FirstInvalidTile p c ts out →
      FirstInvalidTile p c (t :: ts) out
  | invalid {t ts} : ¬ ValidTile p c t →
      FirstInvalidTile p c (t :: ts) (some (.noSlice t))

def TileValidationContract (p : Platform) (c : Config) (out : Option Fault) : Prop :=
  ((∀ t ∈ checkedTiles p, c.tileEnabled t = false) ∧ out = some .noTile) ∨
  ((∃ t ∈ checkedTiles p, c.tileEnabled t = true) ∧
    FirstInvalidTile p c (checkedTiles p) out)

theorem tile_has_slice_iff (p : Platform) (c : Config) (t : Nat) :
    tileHasSlice p c t = true ↔
      ∃ a, a < sliceCount p t ∧ sliceEnabled p c t a = true := by
  simp [tileHasSlice, List.any_eq_true]

theorem valid_tile_iff (p : Platform) (c : Config) (t : Nat) :
    ValidTile p c t ↔ (c.tileEnabled t && !(tileHasSlice p c t)) = false := by
  rw [ValidTile, ← tile_has_slice_iff]
  cases c.tileEnabled t <;> cases tileHasSlice p c t <;> decide

theorem first_invalid_tile_contract (p : Platform) (c : Config) (ts : List Nat) :
    FirstInvalidTile p c ts
      (match ts.filter (fun t => c.tileEnabled t && !(tileHasSlice p c t)) with
       | [] => none
       | t :: _ => some (.noSlice t)) := by
  induction ts with
  | nil => exact .empty
  | cons t ts ih =>
    by_cases h : ValidTile p c t
    · have hb := (valid_tile_iff p c t).mp h
      simpa [List.filter, hb] using (FirstInvalidTile.valid h ih)
    · have hb : (c.tileEnabled t && !(tileHasSlice p c t)) = true := by
        have hn := mt (valid_tile_iff p c t).mpr h
        cases hh : (c.tileEnabled t && !(tileHasSlice p c t)) <;> simp_all
      simpa [List.filter, hb] using (FirstInvalidTile.invalid (ts := ts) h)

theorem tile_validation_contract (p : Platform) (c : Config) :
    TileValidationContract p c (validateTiles p c) := by
  cases h : (checkedTiles p).any c.tileEnabled with
  | false =>
    left
    refine ⟨?_, by simp [validateTiles, h]⟩
    intro t ht
    have hn : ¬ c.tileEnabled t = true := (List.any_eq_false.mp h) t ht
    cases hs : c.tileEnabled t <;> simp_all
  | true =>
    right
    refine ⟨?_, ?_⟩
    · simpa only [List.any_eq_true] using h
    · simpa [validateTiles, h, missingSliceTiles] using
        first_invalid_tile_contract p c (checkedTiles p)

def nonMasterAdcMts (c : Config) : Bool :=
  ([1, 2, 3] : List Nat).any fun t => c.tileEnabled t && c.adcMts t

def nonMasterDacMts (p : Platform) (c : Config) : Bool :=
  ((List.range p.dacTiles).drop 1).any fun d => c.tileEnabled (4 + d) && c.dacMts d

def invalidAdcMts (c : Config) : Bool :=
  (c.adcMts 0 && !(c.tileEnabled 0)) ||
  (nonMasterAdcMts c && !(c.tileEnabled 0 && c.adcMts 0))

def invalidDacMts (p : Platform) (c : Config) : Bool :=
  (c.dacMts 0 && !(c.tileEnabled 4)) ||
  (nonMasterDacMts p c && !(c.tileEnabled 4 && c.dacMts 0))

def validateMts (p : Platform) (c : Config) : Option Fault :=
  if invalidAdcMts c then some .adcMtsBase
  else if invalidDacMts p c then some .dacMtsBase
  else none

def AdcMtsInvalidSpec (c : Config) : Prop :=
  (c.adcMts 0 = true ∧ c.tileEnabled 0 = false) ∨
  ((∃ t, 1 ≤ t ∧ t < 4 ∧ c.tileEnabled t = true ∧ c.adcMts t = true) ∧
    (c.tileEnabled 0 = false ∨ c.adcMts 0 = false))

def DacMtsInvalidSpec (p : Platform) (c : Config) : Prop :=
  (c.dacMts 0 = true ∧ c.tileEnabled 4 = false) ∨
  ((∃ d, 1 ≤ d ∧ d < p.dacTiles ∧ c.tileEnabled (4 + d) = true ∧ c.dacMts d = true) ∧
    (c.tileEnabled 4 = false ∨ c.dacMts 0 = false))

theorem nonMasterAdcMts_iff (c : Config) :
    nonMasterAdcMts c = true ↔
      ∃ t, 1 ≤ t ∧ t < 4 ∧ c.tileEnabled t = true ∧ c.adcMts t = true := by
  simp only [nonMasterAdcMts, List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨t, ht, he, hm⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨1, by omega, by omega, he, hm⟩
    · exact ⟨2, by omega, by omega, he, hm⟩
    · exact ⟨3, by omega, by omega, he, hm⟩
  · rintro ⟨t, h1, h4, he, hm⟩
    have ht : t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases ht with rfl | rfl | rfl
    · exact ⟨1, by simp, he, hm⟩
    · exact ⟨2, by simp, he, hm⟩
    · exact ⟨3, by simp, he, hm⟩

theorem nonMasterDacMts_iff (p : Platform) (c : Config) :
    nonMasterDacMts p c = true ↔
      ∃ d, 1 ≤ d ∧ d < p.dacTiles ∧ c.tileEnabled (4 + d) = true ∧ c.dacMts d = true := by
  simp only [nonMasterDacMts, List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨d, hd, he, hm⟩
    have hmem : d ∈ List.range p.dacTiles ∧ 1 ≤ d := by
      cases hp : p.dacTiles with
      | zero => simp [hp] at hd
      | succ k =>
          rw [hp, List.range_succ_eq_map, List.drop_succ_cons, List.drop_zero, List.mem_map] at hd
          rcases hd with ⟨j, hj, rfl⟩
          rw [List.mem_range] at hj ⊢
          omega
    rw [List.mem_range] at hmem
    exact ⟨d, hmem.2, hmem.1, he, hm⟩
  · rintro ⟨d, h1, hd, he, hm⟩
    refine ⟨d, ?_, he, hm⟩
    cases hp : p.dacTiles with
    | zero => omega
    | succ k =>
        rw [List.range_succ_eq_map, List.drop_succ_cons, List.drop_zero, List.mem_map]
        refine ⟨d - 1, ?_, by omega⟩
        rw [List.mem_range]
        omega

theorem invalidAdcMts_iff (c : Config) :
    invalidAdcMts c = true ↔ AdcMtsInvalidSpec c := by
  unfold invalidAdcMts AdcMtsInvalidSpec
  rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, nonMasterAdcMts_iff]
  cases c.adcMts 0 <;> cases c.tileEnabled 0 <;> simp

theorem invalidDacMts_iff (p : Platform) (c : Config) :
    invalidDacMts p c = true ↔ DacMtsInvalidSpec p c := by
  unfold invalidDacMts DacMtsInvalidSpec
  rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, nonMasterDacMts_iff]
  cases c.dacMts 0 <;> cases c.tileEnabled 4 <;> simp

def MtsContract (p : Platform) (c : Config) (out : Option Fault) : Prop :=
  (AdcMtsInvalidSpec c ∧ out = some .adcMtsBase) ∨
  (¬ AdcMtsInvalidSpec c ∧
    ((DacMtsInvalidSpec p c ∧ out = some .dacMtsBase) ∨
     (¬ DacMtsInvalidSpec p c ∧ out = none)))

theorem mts_validation_contract (p : Platform) (c : Config) (out : Option Fault) :
    validateMts p c = out ↔ MtsContract p c out := by
  unfold validateMts MtsContract
  by_cases ha : invalidAdcMts c = true
  · have ha' := (invalidAdcMts_iff c).mp ha
    simp [ha, ha', eq_comm]
  · have ha0 : invalidAdcMts c = false := by cases h : invalidAdcMts c <;> simp_all
    have hna : ¬ AdcMtsInvalidSpec c := fun h => ha ((invalidAdcMts_iff c).mpr h)
    by_cases hd : invalidDacMts p c = true
    · have hd' := (invalidDacMts_iff p c).mp hd
      simp [ha0, hna, hd, hd', eq_comm]
    · have hd0 : invalidDacMts p c = false := by cases h : invalidDacMts p c <;> simp_all
      have hnd : ¬ DacMtsInvalidSpec p c := fun h => hd ((invalidDacMts_iff p c).mpr h)
      simp [ha0, hna, hd0, hnd, eq_comm]

/-- PG269 Master-Tile ADC MTS Invariant: whenever MTS validation succeeds, if ANY enabled
ADC tile `t < 4` (Tiles 224..227) has MTS enabled, master Tile 224 (`0`) is enabled with MTS on. -/
theorem adc_mts_master_invariant (p : Platform) (c : Config) (h : validateMts p c = none)
    (t : Nat) (ht : t < 4) (hen : c.tileEnabled t = true) (hmts : c.adcMts t = true) :
    c.tileEnabled 0 = true ∧ c.adcMts 0 = true := by
  have hm := (mts_validation_contract p c none).mp h
  have hna : ¬ AdcMtsInvalidSpec c := by
    rcases hm with ⟨_, hbad⟩ | ⟨hna, _⟩
    · cases hbad
    · exact hna
  by_cases ht0 : t = 0
  · subst t
    exact ⟨hen, hmts⟩
  · have h1 : 1 ≤ t := by omega
    cases he0 : c.tileEnabled 0 with
    | false => exact False.elim (hna (Or.inr ⟨⟨t, h1, ht, hen, hmts⟩, Or.inl he0⟩))
    | true =>
      cases hm0 : c.adcMts 0 with
      | false => exact False.elim (hna (Or.inr ⟨⟨t, h1, ht, hen, hmts⟩, Or.inr hm0⟩))
      | true => exact ⟨rfl, rfl⟩

/-- PG269 Master-Tile DAC MTS Invariant: whenever MTS validation succeeds, if ANY enabled
DAC tile `d < p.dacTiles` (Tiles 228..lastTile, `tile = 4 + d`) has MTS enabled, master
Tile 228 (`tile = 4, d = 0`) is enabled with MTS on. -/
theorem dac_mts_master_invariant (p : Platform) (c : Config) (h : validateMts p c = none)
    (d : Nat) (hd : d < p.dacTiles) (hen : c.tileEnabled (4 + d) = true) (hmts : c.dacMts d = true) :
    c.tileEnabled 4 = true ∧ c.dacMts 0 = true := by
  have hm := (mts_validation_contract p c none).mp h
  have hnd : ¬ DacMtsInvalidSpec p c := by
    rcases hm with ⟨_, hbad⟩ | ⟨_, ⟨_, hbad⟩ | ⟨hnd, _⟩⟩
    · cases hbad
    · cases hbad
    · exact hnd
  by_cases hd0 : d = 0
  · subst d
    exact ⟨hen, hmts⟩
  · have h1 : 1 ≤ d := by omega
    cases he4 : c.tileEnabled 4 with
    | false => exact False.elim (hnd (Or.inr ⟨⟨d, h1, hd, hen, hmts⟩, Or.inl he4⟩))
    | true =>
      cases hm0 : c.dacMts 0 with
      | false => exact False.elim (hnd (Or.inr ⟨⟨d, h1, hd, hen, hmts⟩, Or.inr hm0⟩))
      | true => exact ⟨rfl, rfl⟩

def shouldRebuild (c : Config) : Bool := !c.sameState || c.force

theorem rebuild_contract (c : Config) :
    shouldRebuild c = true ↔ c.sameState = false ∨ c.force = true := by
  cases hs : c.sameState <;> cases hf : c.force <;> simp [shouldRebuild, hs, hf]

/-- Both calls receive the same state_args cell array at the repaired pin. -/
def comparedStateKeys : List String :=
  ["DrawingVersion", "Platform", "Generation", "Tiles", "ADCSlices", "DACSlices",
   "ADCTileArch", "DACTileArch", "ADCDigitalData", "DACAnalogData",
   "ADCMixerType", "DACMixerType", "ADCMixerMode", "DACMixerMode",
   "ADCWidths", "DACWidths", "ADCEnableMTS", "DACEnableMTS", "RTSPorts", "ModelName"]

def savedStateKeys : List String :=
  ["DrawingVersion", "Platform", "Generation", "Tiles", "ADCSlices", "DACSlices",
   "ADCTileArch", "DACTileArch", "ADCDigitalData", "DACAnalogData",
   "ADCMixerType", "DACMixerType", "ADCMixerMode", "DACMixerMode",
   "ADCWidths", "DACWidths", "ADCEnableMTS", "DACEnableMTS", "RTSPorts", "ModelName"]

theorem compared_and_saved_keys_equal : comparedStateKeys = savedStateKeys := by rfl

theorem drawing_state_keys_complete : comparedStateKeys.length = 20 ∧
    "ADCMixerType" ∈ comparedStateKeys ∧ "DACMixerType" ∈ comparedStateKeys ∧
    "ADCMixerMode" ∈ comparedStateKeys ∧ "DACMixerMode" ∈ comparedStateKeys ∧
    "ADCWidths" ∈ comparedStateKeys ∧ "DACWidths" ∈ comparedStateKeys := by decide

/-- The DAC loop now constructs its own slice prefix from d, for both architectures. -/
def cachedDacSliceIndex (_arch : Architecture) (d : Nat) : Nat := d

theorem cached_dac_index_matches_slice (arch : Architecture) (d : Nat) :
    cachedDacSliceIndex arch d = d := by rfl

theorem cached_dac_indices_distinct (arch : Architecture) (d e : Nat) (h : d ≠ e) :
    cachedDacSliceIndex arch d ≠ cachedDacSliceIndex arch e := h

theorem dual_dac_cache_correct_index : cachedDacSliceIndex .dual 0 = 0 := by rfl

def decimationChoices (generation : Nat) : List Nat :=
  if generation = 1 then [1, 2, 4, 8]
  else if generation = 3 then [1, 2, 3, 4, 5, 6, 8, 10, 12, 16, 20, 24, 40]
  else []

def interpolationChoices (generation : Nat) (mode : MixerMode) : List Nat :=
  if mode = .realReal then decimationChoices generation
  else (decimationChoices generation).drop 1

theorem gen1_decimation_choices : decimationChoices 1 = [1, 2, 4, 8] := by decide
theorem gen3_decimation_choices :
    decimationChoices 3 = [1, 2, 3, 4, 5, 6, 8, 10, 12, 16, 20, 24, 40] := by decide
theorem iq_interpolation_has_no_one (g : Nat) (m : MixerMode) (h : m ≠ .realReal) :
    1 ∉ interpolationChoices g m := by
  unfold interpolationChoices decimationChoices
  simp only [h, ↓reduceIte]
  by_cases h1 : g = 1 <;> by_cases h3 : g = 3 <;> simp [h1, h3]

end Casper.Blocks.Rfdc
