import CasperLean.Blocks.RfdcSemantics

/-!
Repaired RFDC requests at xzackli/mlib_devel@399af2dbf3766648359443b6389f79f72bb1368b.
The arithmetic/parser boundary is explicit: phases are classified after evaluation,
and clock labels/frequencies are the source's resolved rounded values. The contracts
below prove routing, validation, preservation and selection for every such input;
they do not claim a proof of MATLAB, Python Decimal, IEEE rounding or vendor IP.
-/
namespace Casper.Blocks.Rfdc

/-- Resolved integer-Hz observations of the two round(...*1e6) source expressions. -/
structure TileClockMetadata where
  referenceHz : Int
  axisHz : Int
  clockSource : Nat
  deriving DecidableEq

def dacTileMetadata (adcs dacs : List TileClockMetadata) (tile : Nat) :
    Option TileClockMetadata := (adcs ++ dacs)[adcs.length + tile]?

theorem dac_tile_metadata_uses_dac (adcs dacs : List TileClockMetadata) (tile : Nat) :
    dacTileMetadata adcs dacs tile = dacs[tile]? := by
  induction adcs with
  | nil => simp [dacTileMetadata]
  | cons a adcs ih =>
    unfold dacTileMetadata at *
    simp only [List.length_cons, List.cons_append]
    rw [show adcs.length + 1 + tile = (adcs.length + tile) + 1 by omega]
    simpa using ih

structure ClockPort where
  name : String
  input : Bool
  frequencyHz : Option Int
  deriving DecidableEq

def dacClockPorts (tile : Nat) (metadata : TileClockMetadata) : List ClockPort :=
  (if metadata.clockSource = tile + 4 then
    [⟨"dac" ++ toString tile ++ "_clk_n", true, some metadata.referenceHz⟩,
     ⟨"dac" ++ toString tile ++ "_clk_p", true, some metadata.referenceHz⟩] else []) ++
  [⟨"clk_dac" ++ toString tile, false, none⟩,
   ⟨"s" ++ toString tile ++ "_axis_aclk", true, some metadata.axisHz⟩]

def DacClockContract (tile : Nat) (metadata : TileClockMetadata) (ports : List ClockPort) : Prop :=
  (metadata.clockSource = tile + 4 ∧ ports =
    [⟨"dac" ++ toString tile ++ "_clk_n", true, some metadata.referenceHz⟩,
     ⟨"dac" ++ toString tile ++ "_clk_p", true, some metadata.referenceHz⟩,
     ⟨"clk_dac" ++ toString tile, false, none⟩,
     ⟨"s" ++ toString tile ++ "_axis_aclk", true, some metadata.axisHz⟩]) ∨
  (metadata.clockSource ≠ tile + 4 ∧ ports =
    [⟨"clk_dac" ++ toString tile, false, none⟩,
     ⟨"s" ++ toString tile ++ "_axis_aclk", true, some metadata.axisHz⟩])

theorem dac_clock_ports_contract (tile : Nat) (metadata : TileClockMetadata) :
    DacClockContract tile metadata (dacClockPorts tile metadata) := by
  by_cases h : metadata.clockSource = tile + 4 <;> simp [dacClockPorts, DacClockContract, h]

theorem dac_clock_metadata_independent_of_adcs (adcs otherAdcs dacs : List TileClockMetadata)
    (tile : Nat) :
    (dacTileMetadata adcs dacs tile).map (dacClockPorts tile) =
      (dacTileMetadata otherAdcs dacs tile).map (dacClockPorts tile) := by
  rw [dac_tile_metadata_uses_dac, dac_tile_metadata_uses_dac]

/-- The ASCII ranges used by clear_name.m and YellowBlock.gateway_name. -/
def asciiNameChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z')

/-- A pending separator is emitted only when another alphanumeric character follows. -/
def cleanNameTail (gap : Bool) : List Char → List Char
  | [] => []
  | c :: cs =>
    if asciiNameChar c then
      (if gap then ['_', c] else [c]) ++ cleanNameTail false cs
    else cleanNameTail true cs

def cleanNameChars : List Char → List Char
  | [] => []
  | c :: cs => if asciiNameChar c then c :: cleanNameTail false cs else cleanNameChars cs

/-- An independent relation collapses interior separators and removes exterior separators. -/
inductive CleanTail : Bool → List Char → List Char → Prop where
  | empty (gap) : CleanTail gap [] []
  | separator {gap c cs out} : asciiNameChar c = false → CleanTail true cs out →
      CleanTail gap (c :: cs) out
  | character {gap c cs out} : asciiNameChar c = true → CleanTail false cs out →
      CleanTail gap (c :: cs) ((if gap then ['_', c] else [c]) ++ out)

inductive CleanStem : List Char → List Char → Prop where
  | empty : CleanStem [] []
  | separator {c cs out} : asciiNameChar c = false → CleanStem cs out → CleanStem (c :: cs) out
  | first {c cs out} : asciiNameChar c = true → CleanTail false cs out →
      CleanStem (c :: cs) (c :: out)

theorem clean_name_tail_contract (gap : Bool) (chars : List Char) :
    CleanTail gap chars (cleanNameTail gap chars) := by
  induction chars generalizing gap with
  | nil => exact .empty gap
  | cons c cs ih =>
    cases h : asciiNameChar c with
    | false => simpa [cleanNameTail, h] using (CleanTail.separator (gap := gap) h (ih true))
    | true => simpa [cleanNameTail, h] using (CleanTail.character (gap := gap) h (ih false))

theorem clean_name_contract (chars : List Char) : CleanStem chars (cleanNameChars chars) := by
  induction chars with
  | nil => exact .empty
  | cons c cs ih =>
    cases h : asciiNameChar c with
    | false => simpa [cleanNameChars, h] using (CleanStem.separator h ih)
    | true => simpa [cleanNameChars, h] using (CleanStem.first h (clean_name_tail_contract false cs))

def cleanGatewayStem (path : String) : String := String.ofList (cleanNameChars path.toList)

def jasperGatewayName (path suffix : String) : String := cleanGatewayStem path ++ "_" ++ suffix

def matlabGatewayName (path suffix : String) : String :=
  String.ofList (cleanNameChars path.toList) ++ "_" ++ suffix

/-- RFDC requests clean_stem=True: its suffix is appended after cleaning the path. -/
theorem gateway_name_agreement (path suffix : String) :
    jasperGatewayName path suffix = matlabGatewayName path suffix ∧
    CleanStem path.toList (cleanNameChars path.toList) := by
  exact ⟨rfl, clean_name_contract path.toList⟩

theorem repeated_underscores_gateway_witness :
    jasperGatewayName "top__level/rf___dc" "m00_axis_tdata" =
      "top_level_rf_dc_m00_axis_tdata" := by decide

theorem data_gateway_name_agreement (path : String) (stream : Stream) :
    (dataNames (cleanGatewayStem path) stream).gateway =
      jasperGatewayName path (streamName stream) := by
  cases h : stream.direction <;> simp [dataNames, h, jasperGatewayName]

/-- The field may be absent in old masks. Invalid covers non-scalar/non-real,
non-finite, non-integral and nonnumeric evaluated input. -/
inductive PhaseInput where
  | missing | whole (degrees : Int) | invalid
  deriving DecidableEq

inductive PhaseError where
  | invalid
  deriving DecidableEq

def configurePhase (enabled fine : Bool) (phase : PhaseInput) : Except PhaseError (Option Int) :=
  if !enabled || !fine then .ok none else
  match phase with
  | .missing => .ok none
  | .invalid => .error .invalid
  | .whole degrees => if -180 ≤ degrees ∧ degrees ≤ 180 then .ok (some degrees) else .error .invalid

def PhaseContract (enabled fine : Bool) (phase : PhaseInput)
    (out : Except PhaseError (Option Int)) : Prop :=
  ((enabled = false ∨ fine = false) ∧ out = .ok none) ∨
  (enabled = true ∧ fine = true ∧
    ((phase = .missing ∧ out = .ok none) ∨
     (phase = .invalid ∧ out = .error .invalid) ∨
     (∃ degrees, phase = .whole degrees ∧
       ((-180 ≤ degrees ∧ degrees ≤ 180 ∧ out = .ok (some degrees)) ∨
        ((degrees < -180 ∨ 180 < degrees) ∧ out = .error .invalid)))))

theorem nco_phase_validation_contract (enabled fine : Bool) (phase : PhaseInput) :
    PhaseContract enabled fine phase (configurePhase enabled fine phase) := by
  cases enabled <;> cases fine <;> cases phase <;> simp [PhaseContract, configurePhase]
  omega

structure PhaseParameter where
  name : String
  degrees : Int
  deriving DecidableEq

def phaseParameter (direction : Direction) (tile slice : Nat) (degrees : Int) : PhaseParameter :=
  ⟨(match direction with | .adc => "ADC_NCO_Phase" | .dac => "DAC_NCO_Phase") ++
      toString tile ++ toString slice, degrees⟩

def phaseTargets (arch : Architecture) (slice : Nat) : List Nat :=
  match arch with | .quad => [slice] | .dual => [2 * slice, 2 * slice + 1]

def ncoPhaseParameters (direction : Direction) (arch : Architecture) (tile slice : Nat)
    (enabled fine : Bool) (phase : PhaseInput) : Except PhaseError (List PhaseParameter) :=
  match configurePhase enabled fine phase with
  | .error e => .error e
  | .ok none => .ok []
  | .ok (some z) => .ok ((phaseTargets arch slice).map (fun s => phaseParameter direction tile s z))

/-- An enabled Fine mixer emits every physical slice property with the unchanged phase. -/
theorem nco_phase_ip_contract (direction : Direction) (arch : Architecture)
    (tile slice : Nat) (degrees : Int) (lo : -180 ≤ degrees) (hi : degrees ≤ 180) :
    ncoPhaseParameters direction arch tile slice true true (.whole degrees) =
      .ok (match arch with
        | .quad => [phaseParameter direction tile slice degrees]
        | .dual => [phaseParameter direction tile (2 * slice) degrees,
                    phaseParameter direction tile (2 * slice + 1) degrees]) := by
  cases arch <;> simp [ncoPhaseParameters, configurePhase, phaseTargets, lo, hi]

theorem nco_phase_disabled_or_not_fine (direction : Direction) (arch : Architecture)
    (tile slice : Nat) (enabled fine : Bool) (phase : PhaseInput)
    (h : enabled = false ∨ fine = false) :
    ncoPhaseParameters direction arch tile slice enabled fine phase = .ok [] := by
  rcases h with h | h <;> simp [ncoPhaseParameters, configurePhase, h]

theorem nco_phase_invalid_rejected (direction : Direction) (arch : Architecture) (tile slice : Nat) :
    ncoPhaseParameters direction arch tile slice true true .invalid = .error .invalid := by rfl

/-- DAC IQ->Real, IQ->IQ, and analog-IQ all pack two components, on both architectures. -/
def dacComponents (mode : MixerMode) (analog : DataMode) : Nat :=
  if mode = .iqReal ∨ mode = .iqIq ∨ analog = .iq then 2 else 1

def dacCandidateWidths (mode : MixerMode) (analog : DataMode) : List Nat :=
  (List.range 17).filter fun width => decide (0 < width ∧ width % dacComponents mode analog = 0)

theorem dac_width_options_contract (mode : MixerMode) (analog : DataMode) (width : Nat) :
    width ∈ dacCandidateWidths mode analog ↔
      0 < width ∧ width ≤ 16 ∧ width % dacComponents mode analog = 0 := by
  simp only [dacCandidateWidths, List.mem_filter, List.mem_range, decide_eq_true_eq]
  omega

theorem iq_to_real_uses_two_components (analog : DataMode) :
    dacComponents .iqReal analog = 2 := by simp [dacComponents]

/-- Values are round((sample_rate_mhz/factor)/width*components,3), expressed in kHz.
none represents a non-finite result; this parameter is an explicit arithmetic boundary. -/
abbrev RoundedDacRates := Nat → Option Nat

def rateIsLegal (rates : RoundedDacRates) (width : Nat) : Bool :=
  match rates width with
  | none => false
  | some rate => decide (0 < rate ∧ rate ≤ 512000)

def legalDacWidths (mode : MixerMode) (analog : DataMode) (rates : RoundedDacRates) : List Nat :=
  (dacCandidateWidths mode analog).filter (rateIsLegal rates)

def chooseDacWidth (options : List Nat) (requested : Option Nat) : Option Nat :=
  match requested with
  | none => options.head?
  | some width => if width ∈ options then some width else options.head?

structure DacMenu where
  options : List Nat
  selected : Option Nat
  labelKHz : Option Nat
  enabled : Bool
  deriving DecidableEq

def dacMenu (mode : MixerMode) (analog : DataMode) (rates : RoundedDacRates)
    (requested : Option Nat) : DacMenu :=
  let options := legalDacWidths mode analog rates
  let selected := chooseDacWidth options requested
  ⟨options, selected, selected.bind rates, selected.isSome⟩

theorem legal_dac_widths_iff (mode : MixerMode) (analog : DataMode)
    (rates : RoundedDacRates) (width : Nat) :
    width ∈ legalDacWidths mode analog rates ↔
      0 < width ∧ width ≤ 16 ∧ width % dacComponents mode analog = 0 ∧
      ∃ rate, rates width = some rate ∧ 0 < rate ∧ rate ≤ 512000 := by
  simp only [legalDacWidths, List.mem_filter, dac_width_options_contract]
  cases hr : rates width with
  | none => simp [rateIsLegal, hr]
  | some rate => simp [rateIsLegal, hr, and_assoc]

theorem chosen_width_is_member (options : List Nat) (requested : Option Nat) (width : Nat)
    (h : chooseDacWidth options requested = some width) : width ∈ options := by
  cases requested with
  | none =>
    cases options with
    | nil => simp [chooseDacWidth] at h
    | cons x xs => simp [chooseDacWidth] at h; simp [← h]
  | some r =>
    by_cases hm : r ∈ options
    · simp [chooseDacWidth, hm] at h
      simpa [← h] using hm
    · cases options with
      | nil => simp [chooseDacWidth] at h
      | cons x xs => simp [chooseDacWidth, hm] at h; simp [← h]

/-- Every displayed requirement comes from the same legal option entry used by the menu. -/
theorem dac_menu_label_contract (mode : MixerMode) (analog : DataMode)
    (rates : RoundedDacRates) (requested : Option Nat) (width : Nat)
    (h : (dacMenu mode analog rates requested).selected = some width) :
    0 < width ∧ width ≤ 16 ∧ width % dacComponents mode analog = 0 ∧
    ∃ rate, rates width = some rate ∧ 0 < rate ∧ rate ≤ 512000 ∧
      (dacMenu mode analog rates requested).labelKHz = some rate ∧
      (dacMenu mode analog rates requested).enabled = true := by
  change chooseDacWidth (legalDacWidths mode analog rates) requested = some width at h
  have hm := chosen_width_is_member (legalDacWidths mode analog rates) requested width h
  rcases (legal_dac_widths_iff mode analog rates width).mp hm with ⟨hp, hw, hd, rate, hr, hpos, hmax⟩
  refine ⟨hp, hw, hd, rate, hr, hpos, hmax, ?_, ?_⟩
  · change (chooseDacWidth (legalDacWidths mode analog rates) requested).bind rates = some rate
    rw [h]
    exact hr
  · change (chooseDacWidth (legalDacWidths mode analog rates) requested).isSome = true
    rw [h]
    rfl

theorem dac_menu_preserves_legal_selection (mode : MixerMode) (analog : DataMode)
    (rates : RoundedDacRates) (width : Nat) (h : width ∈ legalDacWidths mode analog rates) :
    (dacMenu mode analog rates (some width)).selected = some width := by
  simp [dacMenu, chooseDacWidth, h]

theorem dac_menu_empty_disables (mode : MixerMode) (analog : DataMode)
    (rates : RoundedDacRates) (requested : Option Nat) (h : legalDacWidths mode analog rates = []) :
    (dacMenu mode analog rates requested).selected = none ∧
    (dacMenu mode analog rates requested).labelKHz = none ∧
    (dacMenu mode analog rates requested).enabled = false := by
  cases requested <;> simp [dacMenu, chooseDacWidth, h]

/-- The DT callback is not repaired at this pin (CASPER-319). -/
def dacAnalogCallbackClockTile (arch : Architecture) (tile slice : Nat) : Nat :=
  if arch = .dual ∧ tile = 230 ∧ slice = 1 then 229 else tile

theorem deferred_tile230_dac1_callback : dacAnalogCallbackClockTile .dual 230 1 = 229 := by rfl

/-- Argument equality includes MATLAB class and resolved value (including shape).
Canonicalizing NaNs for isequaln belongs to the evaluated-value boundary. -/
structure StateValue where
  className : String
  shape : List Nat
  entries : List String
  deriving DecidableEq

def sameDrawingState (hashHit : Bool) (savedCount : Nat) (saved : String → Option StateValue)
    (arguments : List (String × StateValue)) : Bool :=
  hashHit && decide (savedCount = arguments.length) &&
    arguments.all (fun argument => decide (saved argument.1 = some argument.2))

theorem exact_cache_contract (hashHit : Bool) (savedCount : Nat)
    (saved : String → Option StateValue) (arguments : List (String × StateValue)) :
    sameDrawingState hashHit savedCount saved arguments = true ↔
      hashHit = true ∧ savedCount = arguments.length ∧
        ∀ argument ∈ arguments, saved argument.1 = some argument.2 := by
  simp [sameDrawingState, List.all_eq_true, and_assoc]

theorem cache_value_change_forces_rebuild (savedCount : Nat) (saved : String → Option StateValue)
    (arguments : List (String × StateValue)) (argument : String × StateValue)
    (member : argument ∈ arguments) (different : saved argument.1 ≠ some argument.2)
    (hashHit : Bool) : sameDrawingState hashHit savedCount saved arguments = false := by
  cases h : sameDrawingState hashHit savedCount saved arguments with
  | false => rfl
  | true => exact False.elim (different (((exact_cache_contract _ _ _ _).mp h).2.2 argument member))

inductive SavedPortKind where
  | rts | dac | other
  deriving DecidableEq

structure SavedPort where
  kind : SavedPortKind
  connected : Bool
  deriving DecidableEq

/-- The list order is the source's sorted Port order, independently for inputs/outputs. -/
def legacyWiringUnsafe (ports : List SavedPort) : Bool :=
  ports.zipIdx.any fun r => ports.zipIdx.any fun d => ports.zipIdx.any fun wire =>
    decide (r.1.kind = .rts ∧ d.1.kind = .dac ∧ r.2 < d.2 ∧
      r.2 ≤ wire.2 ∧ wire.2 ≤ d.2) && wire.1.connected

/-- A connected line in any RTS-before-DAC interval is exactly a line in the
union interval from the first RTS to the last DAC. Source sorting remains external. -/
def LegacyUnsafe (ports : List SavedPort) : Prop :=
  ∃ r ∈ ports.zipIdx, ∃ d ∈ ports.zipIdx, ∃ wire ∈ ports.zipIdx,
    r.1.kind = .rts ∧ d.1.kind = .dac ∧ r.2 < d.2 ∧
      r.2 ≤ wire.2 ∧ wire.2 ≤ d.2 ∧ wire.1.connected = true

theorem legacy_wiring_contract (ports : List SavedPort) :
    legacyWiringUnsafe ports = true ↔ LegacyUnsafe ports := by
  simp [legacyWiringUnsafe, LegacyUnsafe, List.any_eq_true, and_assoc]

structure FrontendFacts where
  adcFine : Nat → Nat → Bool
  dacFine : Nat → Nat → Bool
  adcPhase : Nat → Nat → PhaseInput
  dacPhase : Nat → Nat → PhaseInput
  /-- False is the no-legal-width / nonfinite result after the DAC menu refresh. -/
  dacWidthFinite : Nat → Nat → Bool

inductive SourceFailure where
  | core (fault : Fault)
  | phase (tile slice : Nat)
  | dacWidth (tile slice : Nat)
  | legacyWiring
  deriving DecidableEq

inductive SourceCheck where
  | anyTile
  | slice (tile index : Nat)
  | tile (index : Nat)
  | mts
  deriving DecidableEq

def phaseFailure (tile slice : Nat) : Except PhaseError (Option Int) → Option SourceFailure
  | .error _ => some (.phase tile slice)
  | .ok _ => none

def sourceCheck (p : Platform) (c : Config) (facts : FrontendFacts) : SourceCheck → Option SourceFailure
  | .anyTile => if (checkedTiles p).any c.tileEnabled then none else some (.core .noTile)
  | .slice tile index =>
    if c.tileEnabled tile && sliceEnabled p c tile index then
      if tile < 4 then phaseFailure tile index (configurePhase true (facts.adcFine tile index) (facts.adcPhase tile index))
      else if facts.dacWidthFinite (tile - 4) index then
        phaseFailure tile index (configurePhase true (facts.dacFine (tile - 4) index) (facts.dacPhase (tile - 4) index))
      else some (.dacWidth tile index)
    else none
  | .tile index =>
    if c.tileEnabled index && !(tileHasSlice p c index) then some (.core (.noSlice index)) else none
  | .mts => (validateMts p c).map SourceFailure.core

def SourceCheckContract (p : Platform) (c : Config) (facts : FrontendFacts)
    (check : SourceCheck) (out : Option SourceFailure) : Prop :=
  match check with
  | .anyTile =>
    ((∃ t ∈ checkedTiles p, c.tileEnabled t = true) ∧ out = none) ∨
    ((∀ t ∈ checkedTiles p, c.tileEnabled t = false) ∧ out = some (.core .noTile))
  | .slice tile index =>
    ((c.tileEnabled tile && sliceEnabled p c tile index) = false ∧ out = none) ∨
    ((c.tileEnabled tile && sliceEnabled p c tile index) = true ∧
      ((tile < 4 ∧ ∃ phase,
          PhaseContract true (facts.adcFine tile index) (facts.adcPhase tile index) phase ∧
          out = phaseFailure tile index phase) ∨
       (4 ≤ tile ∧
        ((facts.dacWidthFinite (tile - 4) index = false ∧ out = some (.dacWidth tile index)) ∨
         (facts.dacWidthFinite (tile - 4) index = true ∧ ∃ phase,
           PhaseContract true (facts.dacFine (tile - 4) index) (facts.dacPhase (tile - 4) index) phase ∧
           out = phaseFailure tile index phase)))))
  | .tile index =>
    (ValidTile p c index ∧ out = none) ∨
    (¬ ValidTile p c index ∧ out = some (.core (.noSlice index)))
  | .mts => ∃ result, MtsContract p c result ∧ out = result.map SourceFailure.core

theorem source_check_contract (p : Platform) (c : Config) (facts : FrontendFacts) (check : SourceCheck) :
    SourceCheckContract p c facts check (sourceCheck p c facts check) := by
  cases check with
  | anyTile =>
    cases h : (checkedTiles p).any c.tileEnabled with
    | true => exact Or.inl ⟨(List.any_eq_true).mp h, by simp [sourceCheck, h]⟩
    | false =>
      apply Or.inr
      refine ⟨?_, by simp [sourceCheck, h]⟩
      intro t ht
      have hn := (List.any_eq_false.mp h) t ht
      cases hs : c.tileEnabled t <;> simp_all
  | slice tile index =>
    cases h : c.tileEnabled tile && sliceEnabled p c tile index with
    | false => exact Or.inl ⟨h, by simp [sourceCheck, h]⟩
    | true =>
      apply Or.inr
      refine ⟨h, ?_⟩
      by_cases ht : tile < 4
      · exact Or.inl ⟨ht, _, nco_phase_validation_contract _ _ _, by simp [sourceCheck, h, ht]⟩
      · apply Or.inr
        refine ⟨by omega, ?_⟩
        cases hw : facts.dacWidthFinite (tile - 4) index with
        | false => exact Or.inl ⟨rfl, by simp [sourceCheck, h, ht, hw]⟩
        | true => exact Or.inr ⟨rfl, _, nco_phase_validation_contract _ _ _, by simp [sourceCheck, h, ht, hw]⟩
  | tile index =>
    by_cases hv : ValidTile p c index
    · exact Or.inl ⟨hv, by simp [sourceCheck, (valid_tile_iff p c index).mp hv]⟩
    · have hb : (c.tileEnabled index && !(tileHasSlice p c index)) = true := by
        have hn := mt (valid_tile_iff p c index).mpr hv
        cases h : (c.tileEnabled index && !(tileHasSlice p c index)) <;> simp_all
      exact Or.inr ⟨hv, by simp [sourceCheck, hb]⟩
  | mts => exact ⟨_, (mts_validation_contract p c _).mp rfl, rfl⟩

/-- Slice validation precedes each tile's nonempty test, and all precede MTS/cache. -/
def sourceChecks (p : Platform) : List SourceCheck :=
  [.anyTile] ++ (checkedTiles p).flatMap (fun tile =>
    ((List.range (sliceCount p tile)).map (SourceCheck.slice tile)) ++ [.tile tile]) ++ [.mts]

def evaluateChecks (p : Platform) (c : Config) (facts : FrontendFacts) :
    List SourceCheck → Option SourceFailure
  | [] => none
  | check :: rest => match sourceCheck p c facts check with
    | some fault => some fault
    | none => evaluateChecks p c facts rest

inductive SourceChecksContract (p : Platform) (c : Config) (facts : FrontendFacts) :
    List SourceCheck → Option SourceFailure → Prop where
  | empty : SourceChecksContract p c facts [] none
  | firstError {check checks fault} : SourceCheckContract p c facts check (some fault) →
      SourceChecksContract p c facts (check :: checks) (some fault)
  | next {check checks result} : SourceCheckContract p c facts check none →
      SourceChecksContract p c facts checks result → SourceChecksContract p c facts (check :: checks) result

theorem source_checks_contract (p : Platform) (c : Config) (facts : FrontendFacts)
    (checks : List SourceCheck) :
    SourceChecksContract p c facts checks (evaluateChecks p c facts checks) := by
  induction checks with
  | nil => exact .empty
  | cons check checks ih =>
    cases hc : sourceCheck p c facts check with
    | none => simpa [evaluateChecks, hc] using
        (SourceChecksContract.next (hc ▸ source_check_contract p c facts check) ih)
    | some fault => simpa [evaluateChecks, hc] using
        (SourceChecksContract.firstError (checks := checks) (hc ▸ source_check_contract p c facts check))

structure FixedRequest where
  core : Request
  frontend : FrontendFacts
  savedInputs : List SavedPort
  savedOutputs : List SavedPort

inductive FixedOutcome where
  | skippedLibrary | skippedUnchanged
  | failed (fault : SourceFailure)
  | generated (plan : Plan)
  deriving DecidableEq

def fixedFresh (p : Platform) (request : FixedRequest) : FixedOutcome :=
  if legacyWiringUnsafe request.savedInputs || legacyWiringUnsafe request.savedOutputs then
    .failed .legacyWiring
  else match adcStreams p request.core.config with
    | .error fault => .failed (.core fault)
    | .ok streams => .generated (connectPlan p request.core.config streams)

def fixedResolved (p : Platform) (request : FixedRequest) : FixedOutcome :=
  match evaluateChecks p request.core.config request.frontend (sourceChecks p) with
  | some fault => .failed fault
  | none => if shouldRebuild request.core.config then fixedFresh p request else .skippedUnchanged

def runFixedMask (request : FixedRequest) : FixedOutcome :=
  if request.core.isLibrary then .skippedLibrary else
  match resolveArchitecture request.core.sysgenCount request.core.part with
  | .error fault => .failed (.core fault)
  | .ok p => fixedResolved p request

def FixedFreshContract (p : Platform) (request : FixedRequest) (out : FixedOutcome) : Prop :=
  ((LegacyUnsafe request.savedInputs ∨ LegacyUnsafe request.savedOutputs) ∧ out = .failed .legacyWiring) ∨
  (¬ LegacyUnsafe request.savedInputs ∧ ¬ LegacyUnsafe request.savedOutputs ∧
    ((∃ fault, Assembly (AdcJobContract p request.core.config) (adcJobs p) (.error fault) ∧ out = .failed (.core fault)) ∨
     (∃ plan, PlanContract p request.core.config plan ∧ out = .generated plan)))

def FixedResolvedContract (p : Platform) (request : FixedRequest) (out : FixedOutcome) : Prop :=
  (∃ fault, SourceChecksContract p request.core.config request.frontend (sourceChecks p) (some fault) ∧
    out = .failed fault) ∨
  (SourceChecksContract p request.core.config request.frontend (sourceChecks p) none ∧
    ((request.core.config.sameState = true ∧ request.core.config.force = false ∧ out = .skippedUnchanged) ∨
     ((request.core.config.sameState = false ∨ request.core.config.force = true) ∧ FixedFreshContract p request out)))

def FixedMaskContract (request : FixedRequest) (out : FixedOutcome) : Prop :=
  (request.core.isLibrary = true ∧ out = .skippedLibrary) ∨
  (request.core.isLibrary = false ∧
    ((∃ fault, ArchitectureContract request.core.sysgenCount request.core.part (.error fault) ∧ out = .failed (.core fault)) ∨
     (∃ p, ArchitectureContract request.core.sysgenCount request.core.part (.ok p) ∧ FixedResolvedContract p request out)))

theorem fixed_fresh_contract (p : Platform) (request : FixedRequest) :
    FixedFreshContract p request (fixedFresh p request) := by
  cases h : legacyWiringUnsafe request.savedInputs || legacyWiringUnsafe request.savedOutputs with
  | true =>
    apply Or.inl
    refine ⟨?_, by simp [fixedFresh, h]⟩
    simpa only [Bool.or_eq_true, legacy_wiring_contract] using h
  | false =>
    apply Or.inr
    have hs : ¬ LegacyUnsafe request.savedInputs ∧ ¬ LegacyUnsafe request.savedOutputs := by
      have hf := Bool.or_eq_false_iff.mp h
      constructor
      · intro bad
        have hit := (legacy_wiring_contract request.savedInputs).mpr bad
        simp [hf.1] at hit
      · intro bad
        have hit := (legacy_wiring_contract request.savedOutputs).mpr bad
        simp [hf.2] at hit
    refine ⟨hs.1, hs.2, ?_⟩
    cases ha : adcStreams p request.core.config with
    | error fault => exact Or.inl ⟨fault, ha ▸ adc_planner_contract p request.core.config,
        by simp [fixedFresh, h, ha]⟩
    | ok streams => exact Or.inr ⟨connectPlan p request.core.config streams,
        plan_contract p request.core.config streams (ha ▸ adc_planner_contract p request.core.config),
        by simp [fixedFresh, h, ha]⟩

theorem fixed_resolved_contract (p : Platform) (request : FixedRequest) :
    FixedResolvedContract p request (fixedResolved p request) := by
  cases hv : evaluateChecks p request.core.config request.frontend (sourceChecks p) with
  | some fault => exact Or.inl ⟨fault, hv ▸ source_checks_contract p request.core.config request.frontend (sourceChecks p),
      by simp [fixedResolved, hv]⟩
  | none =>
    apply Or.inr
    refine ⟨hv ▸ source_checks_contract p request.core.config request.frontend (sourceChecks p), ?_⟩
    cases hr : shouldRebuild request.core.config with
    | true => exact Or.inr ⟨(rebuild_contract _).mp hr,
        by simpa [fixedResolved, hv, hr] using fixed_fresh_contract p request⟩
    | false =>
      have hs : request.core.config.sameState = true ∧ request.core.config.force = false := by
        cases hh : request.core.config.sameState <;> cases hf : request.core.config.force <;> simp_all [shouldRebuild]
      exact Or.inl ⟨hs.1, hs.2, by simp [fixedResolved, hv, hr]⟩

theorem fixed_mask_contract (request : FixedRequest) : FixedMaskContract request (runFixedMask request) := by
  cases hl : request.core.isLibrary with
  | true => exact Or.inl ⟨hl, by simp [runFixedMask, hl]⟩
  | false =>
    apply Or.inr
    refine ⟨hl, ?_⟩
    cases ha : resolveArchitecture request.core.sysgenCount request.core.part with
    | error fault => exact Or.inl ⟨fault, (architecture_resolution _ _ _).mp ha, by simp [runFixedMask, hl, ha]⟩
    | ok p => exact Or.inr ⟨p, (architecture_resolution _ _ _).mp ha,
        by simpa [runFixedMask, hl, ha] using fixed_resolved_contract p request⟩

theorem frontend_errors_precede_cache (p : Platform) (request : FixedRequest) (fault : SourceFailure)
    (h : evaluateChecks p request.core.config request.frontend (sourceChecks p) = some fault) :
    fixedResolved p request = .failed fault := by simp [fixedResolved, h]

theorem legacy_wiring_rejected_before_drawing (p : Platform) (request : FixedRequest)
    (h : LegacyUnsafe request.savedInputs ∨ LegacyUnsafe request.savedOutputs) :
    fixedFresh p request = .failed .legacyWiring := by
  have hh : (legacyWiringUnsafe request.savedInputs || legacyWiringUnsafe request.savedOutputs) = true := by
    simpa only [Bool.or_eq_true, legacy_wiring_contract] using h
  simp [fixedFresh, hh]

inductive DrawingEvent where
  | checkLegacy | invalidate | deleteLines | drawAdc | drawDac | drawRts | clean | save
  deriving DecidableEq

structure CacheTransaction (α : Type) where
  saved : Option α
  events : List DrawingEvent
  outcome : FixedOutcome

def drawingTransaction {α : Type} (previous current : α) (migrationSafe : Bool)
    (drawing : Except Fault Plan) : CacheTransaction α :=
  if !migrationSafe then ⟨some previous, [.checkLegacy], .failed .legacyWiring⟩ else
  match drawing with
  | .error fault => ⟨none, [.checkLegacy, .invalidate, .deleteLines, .drawAdc], .failed (.core fault)⟩
  | .ok plan => ⟨some current,
      [.checkLegacy, .invalidate, .deleteLines, .drawAdc, .drawDac, .drawRts, .clean, .save], .generated plan⟩

/-- Cache invalidation occurs before drawing; only a fully cleaned successful request is saved.
This models the represented planner fault point, not rollback of external MATLAB failures. -/
def CacheLifecycleContract {α : Type} (previous current : α) (safe : Bool)
    (drawing : Except Fault Plan) (out : CacheTransaction α) : Prop :=
  (safe = false ∧ out.saved = some previous ∧ out.events = [.checkLegacy] ∧ out.outcome = .failed .legacyWiring) ∨
  (safe = true ∧
    ((∃ fault, drawing = .error fault ∧ out.saved = none ∧
       out.events = [.checkLegacy, .invalidate, .deleteLines, .drawAdc] ∧ out.outcome = .failed (.core fault)) ∨
     (∃ plan, drawing = .ok plan ∧ out.saved = some current ∧
       out.events = [.checkLegacy, .invalidate, .deleteLines, .drawAdc, .drawDac, .drawRts, .clean, .save] ∧
       out.outcome = .generated plan)))

theorem cache_lifecycle_contract {α : Type} (previous current : α) (safe : Bool)
    (drawing : Except Fault Plan) :
    CacheLifecycleContract previous current safe drawing (drawingTransaction previous current safe drawing) := by
  cases safe <;> cases drawing <;> simp [CacheLifecycleContract, drawingTransaction]

/-- Exact symbolic pre-rounding rate in MHz; the rounding projection supplies kHz.
The multiplication by 1000 converts MHz into kHz before integral label rounding. -/
structure DacRateExpression where
  numerator : Nat
  denominator : Nat
  deriving DecidableEq

def dacRateExpression (sampleNumerator sampleDenominator interpolation : Nat)
    (mode : MixerMode) (analog : DataMode) (width : Nat) : DacRateExpression :=
  ⟨sampleNumerator * 1000 * dacComponents mode analog,
   sampleDenominator * interpolation * width⟩

def resolvedDacRates (roundRate : DacRateExpression → Option Nat)
    (sampleNumerator sampleDenominator interpolation : Nat)
    (mode : MixerMode) (analog : DataMode) : RoundedDacRates :=
  fun width => roundRate (dacRateExpression sampleNumerator sampleDenominator interpolation mode analog width)

theorem iq_to_real_rate_expression (sampleNumerator sampleDenominator interpolation width : Nat)
    (analog : DataMode) :
    dacRateExpression sampleNumerator sampleDenominator interpolation .iqReal analog width =
      ⟨sampleNumerator * 1000 * 2, sampleDenominator * interpolation * width⟩ := by
  simp [dacRateExpression, iq_to_real_uses_two_components]

theorem dac_menu_formula_contract (roundRate : DacRateExpression → Option Nat)
    (sampleNumerator sampleDenominator interpolation : Nat) (mode : MixerMode) (analog : DataMode)
    (requested : Option Nat) (width : Nat)
    (h : (dacMenu mode analog
      (resolvedDacRates roundRate sampleNumerator sampleDenominator interpolation mode analog) requested).selected = some width) :
    ∃ rate, roundRate ⟨sampleNumerator * 1000 * dacComponents mode analog,
        sampleDenominator * interpolation * width⟩ = some rate ∧
      0 < rate ∧ rate ≤ 512000 ∧
      (dacMenu mode analog
        (resolvedDacRates roundRate sampleNumerator sampleDenominator interpolation mode analog) requested).labelKHz = some rate := by
  obtain ⟨_, _, _, rate, hr, hp, hm, hl, _⟩ := dac_menu_label_contract mode analog
    (resolvedDacRates roundRate sampleNumerator sampleDenominator interpolation mode analog) requested width h
  exact ⟨rate, hr, hp, hm, hl⟩

/-- Occurrence identities preserve the documented possibility of repeated block names. -/
inductive GraphNodeId where
  | dataInput (port : Nat) | dataGateway (port : Nat) | dataOutput (port : Nat)
  | rtsInput (port : Nat) | rtsOutput (port : Nat) | ground (port : Nat)
  | statusGateway (port bit : Nat) | createInput (port bit : Nat)
  | reinterpret (port bit : Nat) | concatenate (port : Nat) | createOutput (port : Nat)
  | expandInput (port : Nat) | controlSlice (port bit : Nat) | expandOutput (port bit : Nat)
  | controlGateway (port bit : Nat) | terminator (port bit : Nat)
  deriving DecidableEq

inductive GraphNodeKind where
  | input (ordinal : Nat) | output (ordinal : Nat)
  | gatewayInUnsigned (width : Int) | gatewayInBool | gatewayOut
  | ground | reinterpretUnsigned | concatenate (inputs : Nat)
  | booleanSlice (offset : Int) | terminator
  deriving DecidableEq

structure GraphNode where
  id : GraphNodeId
  name : String
  kind : GraphNodeKind
  deriving DecidableEq

structure GraphWire where
  source : GraphNodeId
  sourcePort : Nat
  destination : GraphNodeId
  destinationPort : Nat
  deriving DecidableEq

structure GeneratedGraph where
  nodes : List GraphNode
  wires : List GraphWire
  deriving DecidableEq

def appendGraph (first second : GeneratedGraph) : GeneratedGraph :=
  ⟨first.nodes ++ second.nodes, first.wires ++ second.wires⟩

def assembleGraphs {α : Type} (build : α → GeneratedGraph) : List α → GeneratedGraph
  | [] => ⟨[], []⟩
  | first :: rest => appendGraph (build first) (assembleGraphs build rest)

inductive GraphAssembly {α : Type} (relation : α → GeneratedGraph → Prop) :
    List α → GeneratedGraph → Prop where
  | empty : GraphAssembly relation [] ⟨[], []⟩
  | next {item items first rest} : relation item first → GraphAssembly relation items rest →
      GraphAssembly relation (item :: items) (appendGraph first rest)

theorem graph_assembly_contract {α : Type} (build : α → GeneratedGraph)
    (relation : α → GeneratedGraph → Prop) (leaf : ∀ item, relation item (build item))
    (items : List α) : GraphAssembly relation items (assembleGraphs build items) := by
  induction items with
  | nil => exact .empty
  | cons item items ih => exact .next (leaf item) ih

def dataGraph (base : String) (port : NumberedPort) : GeneratedGraph :=
  let names := dataNames base port.stream
  let gateway := match port.stream.direction with
    | .adc => GraphNodeKind.gatewayInUnsigned port.stream.width
    | .dac => GraphNodeKind.gatewayOut
  ⟨[⟨.dataInput port.number, names.input, .input port.number⟩,
    ⟨.dataGateway port.number, names.gateway, gateway⟩,
    ⟨.dataOutput port.number, names.output, .output port.number⟩],
   [⟨.dataInput port.number, 1, .dataGateway port.number, 1⟩,
    ⟨.dataGateway port.number, 1, .dataOutput port.number, 1⟩]⟩

/-- The specification lists every public endpoint, gateway and edge independently. -/
def DataGraphContract (base : String) (port : NumberedPort) (graph : GeneratedGraph) : Prop :=
  graph.nodes =
    [⟨.dataInput port.number, (dataNames base port.stream).input, .input port.number⟩,
     ⟨.dataGateway port.number, base ++ "_" ++ streamName port.stream,
       match port.stream.direction with | .adc => .gatewayInUnsigned port.stream.width | .dac => .gatewayOut⟩,
     ⟨.dataOutput port.number, (dataNames base port.stream).output, .output port.number⟩] ∧
  graph.wires =
    [⟨.dataInput port.number, 1, .dataGateway port.number, 1⟩,
     ⟨.dataGateway port.number, 1, .dataOutput port.number, 1⟩]

theorem data_graph_contract (base : String) (port : NumberedPort) :
    DataGraphContract base port (dataGraph base port) := by
  cases h : port.stream.direction <;> simp [DataGraphContract, dataGraph, dataNames, h]

def rtsStem (tile : Nat) : String := "adc" ++ toString tile

def createStem (tile : Nat) : String := rtsStem tile ++ "_rts_signals"

def expandStem (tile : Nat) : String := rtsStem tile ++ "_rts_signal_expander"

def rtsHeaderGraph (r : RtsBundle) : GeneratedGraph :=
  ⟨[⟨.rtsInput r.port, (rtsPortNames r.tile).1, .input r.port⟩,
    ⟨.rtsOutput r.port, (rtsPortNames r.tile).2, .output r.port⟩,
    ⟨.ground r.port, "gnd_" ++ rtsStem r.tile ++ "_rts", .ground⟩,
    ⟨.createOutput r.port, createStem r.tile ++ "/bus_out", .output 1⟩,
    ⟨.expandInput r.port, expandStem r.tile ++ "/bus_in", .input 1⟩] ++
    (if 1 < r.statusWidth then
      [⟨.concatenate r.port, createStem r.tile ++ "/concatenate", .concatenate r.statusWidth⟩] else []),
   [⟨.createOutput r.port, 1, .rtsOutput r.port, 1⟩,
    ⟨.rtsInput r.port, 1, .expandInput r.port, 1⟩] ++
    (if 1 < r.statusWidth then [⟨.concatenate r.port, 1, .createOutput r.port, 1⟩] else [])⟩

def RtsHeaderContract (r : RtsBundle) (graph : GeneratedGraph) : Prop :=
  graph.nodes =
    [⟨.rtsInput r.port, "adc" ++ toString r.tile ++ "_rts_in", .input r.port⟩,
     ⟨.rtsOutput r.port, "adc" ++ toString r.tile ++ "_rts_out", .output r.port⟩,
     ⟨.ground r.port, "gnd_" ++ rtsStem r.tile ++ "_rts", .ground⟩,
     ⟨.createOutput r.port, createStem r.tile ++ "/bus_out", .output 1⟩,
     ⟨.expandInput r.port, expandStem r.tile ++ "/bus_in", .input 1⟩] ++
     (if 1 < r.statusWidth then
       [⟨.concatenate r.port, createStem r.tile ++ "/concatenate", .concatenate r.statusWidth⟩] else []) ∧
  graph.wires =
    [⟨.createOutput r.port, 1, .rtsOutput r.port, 1⟩,
     ⟨.rtsInput r.port, 1, .expandInput r.port, 1⟩] ++
     (if 1 < r.statusWidth then [⟨.concatenate r.port, 1, .createOutput r.port, 1⟩] else [])

theorem rts_header_contract (r : RtsBundle) : RtsHeaderContract r (rtsHeaderGraph r) := by
  exact ⟨rfl, rfl⟩

def statusBitGraph (r : RtsBundle) (bit : String × Nat) : GeneratedGraph :=
  ⟨[⟨.statusGateway r.port bit.2, bit.1, .gatewayInBool⟩,
    ⟨.createInput r.port bit.2, createStem r.tile ++ "/in" ++ toString (bit.2 + 1), .input (bit.2 + 1)⟩,
    ⟨.reinterpret r.port bit.2, createStem r.tile ++ "/reinterpret" ++ toString (bit.2 + 1), .reinterpretUnsigned⟩],
   [⟨.ground r.port, 1, .statusGateway r.port bit.2, 1⟩,
    ⟨.statusGateway r.port bit.2, 1, .createInput r.port bit.2, 1⟩,
    ⟨.createInput r.port bit.2, 1, .reinterpret r.port bit.2, 1⟩,
    if 1 < r.statusWidth then ⟨.reinterpret r.port bit.2, 1, .concatenate r.port, bit.2 + 1⟩
    else ⟨.reinterpret r.port bit.2, 1, .createOutput r.port, 1⟩]⟩

def StatusBitGraphContract (r : RtsBundle) (bit : String × Nat) (graph : GeneratedGraph) : Prop :=
  graph.nodes =
    [⟨.statusGateway r.port bit.2, bit.1, .gatewayInBool⟩,
     ⟨.createInput r.port bit.2, createStem r.tile ++ "/in" ++ toString (bit.2 + 1), .input (bit.2 + 1)⟩,
     ⟨.reinterpret r.port bit.2, createStem r.tile ++ "/reinterpret" ++ toString (bit.2 + 1), .reinterpretUnsigned⟩] ∧
  graph.wires =
    [⟨.ground r.port, 1, .statusGateway r.port bit.2, 1⟩,
     ⟨.statusGateway r.port bit.2, 1, .createInput r.port bit.2, 1⟩,
     ⟨.createInput r.port bit.2, 1, .reinterpret r.port bit.2, 1⟩,
     if 1 < r.statusWidth then ⟨.reinterpret r.port bit.2, 1, .concatenate r.port, bit.2 + 1⟩
     else ⟨.reinterpret r.port bit.2, 1, .createOutput r.port, 1⟩]

theorem status_bit_graph_contract (r : RtsBundle) (bit : String × Nat) :
    StatusBitGraphContract r bit (statusBitGraph r bit) := by exact ⟨rfl, rfl⟩

/-- bus_expand numbers its block names in reverse while Port increments forward. -/
def expandOutputName (width index : Nat) : String :=
  let block := width - index
  let initial := "out" ++ toString block
  let low := if block = 1 then "lsb_" ++ initial else initial
  if block = width then "msb_" ++ low else low

def controlBitGraph (r : RtsBundle) (bit : String × Nat) : GeneratedGraph :=
  ⟨[⟨.controlSlice r.port bit.2, expandStem r.tile ++ "/slice" ++ toString (r.controlWidth - bit.2),
       .booleanSlice (-(Int.ofNat bit.2))⟩,
    ⟨.expandOutput r.port bit.2, expandStem r.tile ++ "/" ++ expandOutputName r.controlWidth bit.2, .output (bit.2 + 1)⟩,
    ⟨.controlGateway r.port bit.2, bit.1, .gatewayOut⟩,
    ⟨.terminator r.port bit.2, "term_" ++ rtsStem r.tile ++ "_rts_" ++ toString (bit.2 + 1), .terminator⟩],
   [⟨.expandInput r.port, 1, .controlSlice r.port bit.2, 1⟩,
    ⟨.controlSlice r.port bit.2, 1, .expandOutput r.port bit.2, 1⟩,
    ⟨.expandOutput r.port bit.2, 1, .controlGateway r.port bit.2, 1⟩,
    ⟨.controlGateway r.port bit.2, 1, .terminator r.port bit.2, 1⟩]⟩

def ControlBitGraphContract (r : RtsBundle) (bit : String × Nat) (graph : GeneratedGraph) : Prop :=
  graph.nodes =
    [⟨.controlSlice r.port bit.2, expandStem r.tile ++ "/slice" ++ toString (r.controlWidth - bit.2),
        .booleanSlice (-(Int.ofNat bit.2))⟩,
     ⟨.expandOutput r.port bit.2, expandStem r.tile ++ "/" ++ expandOutputName r.controlWidth bit.2, .output (bit.2 + 1)⟩,
     ⟨.controlGateway r.port bit.2, bit.1, .gatewayOut⟩,
     ⟨.terminator r.port bit.2, "term_" ++ rtsStem r.tile ++ "_rts_" ++ toString (bit.2 + 1), .terminator⟩] ∧
  graph.wires =
    [⟨.expandInput r.port, 1, .controlSlice r.port bit.2, 1⟩,
     ⟨.controlSlice r.port bit.2, 1, .expandOutput r.port bit.2, 1⟩,
     ⟨.expandOutput r.port bit.2, 1, .controlGateway r.port bit.2, 1⟩,
     ⟨.controlGateway r.port bit.2, 1, .terminator r.port bit.2, 1⟩]

theorem control_bit_graph_contract (r : RtsBundle) (bit : String × Nat) :
    ControlBitGraphContract r bit (controlBitGraph r bit) := by exact ⟨rfl, rfl⟩

def rtsGraph (base : String) (p : Platform) (c : Config) (r : RtsBundle) : GeneratedGraph :=
  appendGraph (rtsHeaderGraph r)
    (appendGraph (assembleGraphs (statusBitGraph r) (statusNames base p c r.tile).zipIdx)
      (assembleGraphs (controlBitGraph r) (controlNames base p c r.tile).zipIdx))

def RtsGraphContract (base : String) (p : Platform) (c : Config) (r : RtsBundle)
    (graph : GeneratedGraph) : Prop :=
  ∃ header status control,
    RtsHeaderContract r header ∧
    GraphAssembly (StatusBitGraphContract r) (statusNames base p c r.tile).zipIdx status ∧
    GraphAssembly (ControlBitGraphContract r) (controlNames base p c r.tile).zipIdx control ∧
    graph.nodes = header.nodes ++ (status.nodes ++ control.nodes) ∧
    graph.wires = header.wires ++ (status.wires ++ control.wires)

theorem rts_graph_contract (base : String) (p : Platform) (c : Config) (r : RtsBundle) :
    RtsGraphContract base p c r (rtsGraph base p c r) := by
  exact ⟨_, _, _, rts_header_contract r,
    graph_assembly_contract _ _ (status_bit_graph_contract r) _,
    graph_assembly_contract _ _ (control_bit_graph_contract r) _, rfl, rfl⟩

/-- Fresh requested graph: all wrapper nodes and both helpers' internal nodes. -/
def generatedNodes (base : String) (p : Platform) (c : Config) (plan : Plan) : List GraphNode :=
  (assembleGraphs (dataGraph base) (plan.adc ++ plan.dac)).nodes ++
    (assembleGraphs (rtsGraph base p c) plan.rts).nodes

def generatedWires (base : String) (p : Platform) (c : Config) (plan : Plan) : List GraphWire :=
  (assembleGraphs (dataGraph base) (plan.adc ++ plan.dac)).wires ++
    (assembleGraphs (rtsGraph base p c) plan.rts).wires

def generatedGraph (base : String) (p : Platform) (c : Config) (plan : Plan) : GeneratedGraph :=
  ⟨generatedNodes base p c plan, generatedWires base p c plan⟩

def CompleteGraphContract (base : String) (p : Platform) (c : Config) (plan : Plan)
    (graph : GeneratedGraph) : Prop :=
  ∃ data realtime,
    GraphAssembly (DataGraphContract base) (plan.adc ++ plan.dac) data ∧
    GraphAssembly (RtsGraphContract base p c) plan.rts realtime ∧
    graph.nodes = data.nodes ++ realtime.nodes ∧ graph.wires = data.wires ++ realtime.wires

theorem complete_graph_contract (base : String) (p : Platform) (c : Config) (plan : Plan) :
    CompleteGraphContract base p c plan (generatedGraph base p c plan) := by
  exact ⟨_, _, graph_assembly_contract _ _ (data_graph_contract base) _,
    graph_assembly_contract _ _ (rts_graph_contract base p c) _, rfl, rfl⟩

theorem fixed_generated_plan_contract (request : FixedRequest) (plan : Plan)
    (h : runFixedMask request = .generated plan) :
    ∃ p, ArchitectureContract request.core.sysgenCount request.core.part (.ok p) ∧
      PlanContract p request.core.config plan := by
  cases hl : request.core.isLibrary with
  | true => simp [runFixedMask, hl] at h
  | false =>
    cases ha : resolveArchitecture request.core.sysgenCount request.core.part with
    | error fault => simp [runFixedMask, hl, ha] at h
    | ok p =>
      refine ⟨p, (architecture_resolution _ _ _).mp ha, ?_⟩
      cases hv : evaluateChecks p request.core.config request.frontend (sourceChecks p) with
      | some fault => simp [runFixedMask, hl, ha, fixedResolved, hv] at h
      | none =>
        cases hr : shouldRebuild request.core.config with
        | false => simp [runFixedMask, hl, ha, fixedResolved, hv, hr] at h
        | true =>
          cases hm : legacyWiringUnsafe request.savedInputs || legacyWiringUnsafe request.savedOutputs with
          | true => simp [runFixedMask, hl, ha, fixedResolved, hv, hr, fixedFresh, hm] at h
          | false =>
            cases hd : adcStreams p request.core.config with
            | error fault => simp [runFixedMask, hl, ha, fixedResolved, hv, hr, fixedFresh, hm, hd] at h
            | ok streams =>
              have hp : connectPlan p request.core.config streams = plan := by
                simpa [runFixedMask, hl, ha, fixedResolved, hv, hr, fixedFresh, hm, hd] using h
              rw [← hp]
              exact plan_contract p request.core.config streams (hd ▸ adc_planner_contract p request.core.config)

/-- The generated graph uses the architecture actually resolved by the successful mask. -/
theorem complete_mask_graph_contract (path : String) (request : FixedRequest) :
    FixedMaskContract request (runFixedMask request) ∧
    ∀ plan, runFixedMask request = .generated plan →
      ∃ p, ArchitectureContract request.core.sysgenCount request.core.part (.ok p) ∧
        PlanContract p request.core.config plan ∧
        CompleteGraphContract (cleanGatewayStem path) p request.core.config plan
          (generatedGraph (cleanGatewayStem path) p request.core.config plan) := by
  refine ⟨fixed_mask_contract request, ?_⟩
  intro plan hp
  obtain ⟨p, ha, hc⟩ := fixed_generated_plan_contract request plan hp
  exact ⟨p, ha, hc, complete_graph_contract (cleanGatewayStem path) p request.core.config plan⟩

theorem fixed_mask_simulation_contract {α : Type} (request : FixedRequest)
    (input : Nat → Nat → α) (controls : Nat → Nat → List Bool) :
    FixedMaskContract request (runFixedMask request) ∧
    ∀ plan, runFixedMask request = .generated plan → ∀ clock,
      PlanSimulationContract input clock plan (simulatePlan input controls clock plan) := by
  exact ⟨fixed_mask_contract request, fun plan _ clock => plan_simulation_contract input controls clock plan⟩

/-- Helper cache decisions are independent of the RFDC parent's force flag. -/
inductive HelperCache where
  | absent
  | existing (sameState : Bool) (stored : GeneratedGraph)
  deriving DecidableEq

inductive HelperAction where
  | created | regenerated | retained
  deriving DecidableEq

structure HelperResult where
  action : HelperAction
  graph : GeneratedGraph
  deriving DecidableEq

def realizeHelper (_parentForce : Bool) (cache : HelperCache) (fresh : GeneratedGraph) : HelperResult :=
  match cache with
  | .absent => ⟨.created, fresh⟩
  | .existing false _ => ⟨.regenerated, fresh⟩
  | .existing true stored => ⟨.retained, stored⟩

def HelperCacheContract (cache : HelperCache) (fresh : GeneratedGraph) (out : HelperResult) : Prop :=
  (cache = .absent ∧ out.action = .created ∧ out.graph = fresh) ∨
  (∃ stored, cache = .existing false stored ∧ out.action = .regenerated ∧ out.graph = fresh) ∨
  (∃ stored, cache = .existing true stored ∧ out.action = .retained ∧ out.graph = stored)

theorem helper_cache_contract (parentForce : Bool) (cache : HelperCache) (fresh : GeneratedGraph) :
    HelperCacheContract cache fresh (realizeHelper parentForce cache fresh) := by
  cases cache with
  | absent => exact Or.inl ⟨rfl, rfl, rfl⟩
  | existing sameState stored =>
    cases sameState
    · exact Or.inr (Or.inl ⟨stored, rfl, rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨stored, rfl, rfl, rfl⟩)

theorem parent_force_does_not_force_helpers (cache : HelperCache) (fresh : GeneratedGraph) :
    realizeHelper true cache fresh = realizeHelper false cache fresh := by rfl

theorem stale_helper_retained (parentForce : Bool) (stored fresh : GeneratedGraph)
    (stale : stored ≠ fresh) :
    (realizeHelper parentForce (.existing true stored) fresh).action = .retained ∧
    (realizeHelper parentForce (.existing true stored) fresh).graph ≠ fresh := by
  exact ⟨rfl, stale⟩

theorem matching_helper_preserves_requested_graph (parentForce : Bool) (fresh : GeneratedGraph) :
    (realizeHelper parentForce (.existing true fresh) fresh).graph = fresh := by rfl

inductive HelperComparison where
  | sameState | sameStateExact
  deriving DecidableEq

structure RtsHelperResults where
  createComparison : HelperComparison
  create : HelperResult
  expandComparison : HelperComparison
  expand : HelperResult
  deriving DecidableEq

/-- Each helper has its own resolved cache observation and retained topology. -/
def realizeRtsHelpers (parentForce : Bool) (createCache expandCache : HelperCache)
    (createFresh expandFresh : GeneratedGraph) : RtsHelperResults :=
  ⟨.sameState, realizeHelper parentForce createCache createFresh,
   .sameStateExact, realizeHelper parentForce expandCache expandFresh⟩

def RtsHelperCacheContract (createCache expandCache : HelperCache)
    (createFresh expandFresh : GeneratedGraph) (out : RtsHelperResults) : Prop :=
  out.createComparison = .sameState ∧ out.expandComparison = .sameStateExact ∧
  HelperCacheContract createCache createFresh out.create ∧
  HelperCacheContract expandCache expandFresh out.expand

theorem rts_helper_cache_contract (parentForce : Bool) (createCache expandCache : HelperCache)
    (createFresh expandFresh : GeneratedGraph) :
    RtsHelperCacheContract createCache expandCache createFresh expandFresh
      (realizeRtsHelpers parentForce createCache expandCache createFresh expandFresh) := by
  exact ⟨rfl, rfl, helper_cache_contract parentForce createCache createFresh,
    helper_cache_contract parentForce expandCache expandFresh⟩

theorem rts_helper_caches_independent (parentForce : Bool) (createCache expandCache otherCreate otherExpand : HelperCache)
    (createFresh expandFresh : GeneratedGraph) :
    (realizeRtsHelpers parentForce createCache expandCache createFresh expandFresh).create =
      (realizeRtsHelpers parentForce createCache otherExpand createFresh expandFresh).create ∧
    (realizeRtsHelpers parentForce createCache expandCache createFresh expandFresh).expand =
      (realizeRtsHelpers parentForce otherCreate expandCache createFresh expandFresh).expand := by
  exact ⟨rfl, rfl⟩

theorem rts_parent_force_does_not_force_helpers (createCache expandCache : HelperCache)
    (createFresh expandFresh : GeneratedGraph) :
    realizeRtsHelpers true createCache expandCache createFresh expandFresh =
      realizeRtsHelpers false createCache expandCache createFresh expandFresh := by rfl

end Casper.Blocks.Rfdc
