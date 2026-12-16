import CasperLean.Blocks.AdcSimSource
import CasperLean.Blocks.AdcSimNumeric

/-!
Two explicit resolved interpretations of the source's Force single rate
downsamplers.  Sample mode holds the most recent selected sample; frame mode
deletes unselected rows.  Input processing, vendor tasking and IC resolution
are not specified by the pinned mask and are not silently assigned defaults.
-/
namespace Casper.Blocks.AdcSim
namespace Trace

abbrev Number := CasperLean.XpsAdcOf1.Number
abbrev Payload := Nat → Number

structure Sample where
  origin : Option Nat
  value : Payload

structure State where
  clock : Nat
  lanes : Nat → Sample

def initialState (fill : Nat → Payload) : State :=
  ⟨0, fun lane => ⟨none, fill lane⟩⟩

def sampleStep (width : Int) (n : Nat) (input : Payload) (state : State) : State :=
  ⟨state.clock + 1, fun lane =>
    if state.clock % n = Source.lanePhase n lane then
      ⟨some state.clock, fun position => Numeric.affineExec width (input position)⟩
    else state.lanes lane⟩

def run (width : Int) (n : Nat) (input : Nat → Payload) (fill : Nat → Payload) : Nat → State
  | 0 => initialState fill
  | count + 1 => sampleStep width n (input count) (run width n input fill count)

/-- Independent event specification: the returned identity is the greatest
selected input index below count.  An initial value has no input identity.
No executable transition or child interpreter occurs in this definition. -/
def DataContract (width : Int) (n : Nat) (input : Nat → Payload)
    (fill : Nat → Payload) (count lane : Nat) (sample : Sample) : Prop :=
  match sample.origin with
  | none => sample.value = fill lane ∧
      ∀ event, event < count → event % n ≠ Source.lanePhase n lane
  | some event => event < count ∧ event % n = Source.lanePhase n lane ∧
      (∀ other, other < count → other % n = Source.lanePhase n lane → other ≤ event) ∧
      ∀ position, sample.value position = Numeric.affineSpec width (input event position)

theorem run_clock (width : Int) (n : Nat) (input : Nat → Payload)
    (fill : Nat → Payload) (count : Nat) : (run width n input fill count).clock = count := by
  induction count with
  | zero => rfl
  | succ count ih => simp [run, sampleStep, ih]

theorem initial_contract (width : Int) (n : Nat) (input : Nat → Payload)
    (fill : Nat → Payload) (lane : Nat) :
    DataContract width n input fill 0 lane ((initialState fill).lanes lane) := by
  simp [DataContract, initialState]

theorem sampleStep_contract (width : Int) (n : Nat) (input : Nat → Payload)
    (fill : Nat → Payload) (count lane : Nat) (state : State)
    (clock : state.clock = count)
    (previous : DataContract width n input fill count lane (state.lanes lane)) :
    DataContract width n input fill (count + 1) lane
      ((sampleStep width n (input count) state).lanes lane) := by
  by_cases selected : count % n = Source.lanePhase n lane
  · simp only [sampleStep, clock, selected, ↓reduceIte, DataContract]
    exact ⟨by omega, True.intro, fun other ho _ => by omega,
      fun position => Numeric.affine_contract width (input count position)⟩
  · simp only [sampleStep, clock, selected, ↓reduceIte]
    cases identity : (state.lanes lane).origin with
    | none =>
        simp only [DataContract, identity] at previous ⊢
        refine ⟨previous.1, ?_⟩
        intro event bound
        by_cases last : event = count
        · simpa [last] using selected
        · exact previous.2 event (by omega)
    | some event =>
        simp only [DataContract, identity] at previous ⊢
        refine ⟨by omega, previous.2.1, ?_, previous.2.2.2⟩
        intro other bound phaseMatch
        by_cases last : other = count
        · exact False.elim (selected (last ▸ phaseMatch))
        · exact previous.2.2.1 other (by omega) phaseMatch

/-- Arbitrary histories and arbitrarily long finite prefixes; no assumption
on desired outputs, payload uniqueness, reset, enable or stalls is required. -/
theorem run_contract (width : Int) (n : Nat) (input : Nat → Payload)
    (fill : Nat → Payload) (count lane : Nat) :
    DataContract width n input fill count lane ((run width n input fill count).lanes lane) := by
  induction count with
  | zero => exact initial_contract width n input fill lane
  | succ count ih =>
      exact sampleStep_contract width n input fill count lane _
        (run_clock width n input fill count) ih

/-- The relational specification uniquely fixes identity and every value. -/
theorem contract_unique (width : Int) (n : Nat) (input : Nat → Payload)
    (fill : Nat → Payload) (count lane : Nat) (left right : Sample)
    (hl : DataContract width n input fill count lane left)
    (hr : DataContract width n input fill count lane right) : left = right := by
  cases left with
  | mk li lv =>
    cases right with
    | mk ri rv =>
      cases li with
      | none =>
        cases ri with
        | none =>
          simp only [DataContract] at hl hr
          have values : lv = rv := hl.1.trans hr.1.symm
          cases values
          rfl
        | some re =>
          simp only [DataContract] at hl hr
          exact False.elim (hl.2 re hr.1 hr.2.1)
      | some le =>
        cases ri with
        | none =>
          simp only [DataContract] at hl hr
          exact False.elim (hr.2 le hl.1 hl.2.1)
        | some re =>
          simp only [DataContract] at hl hr
          have hle := hr.2.2.1 le hl.1 hl.2.1
          have hre := hl.2.2.1 re hr.1 hr.2.1
          have he : le = re := by omega
          subst re
          have values : lv = rv := funext fun p => (hl.2.2.2 p).trans (hr.2.2.2 p).symm
          cases values
          rfl

theorem captures_current (width : Int) (n : Nat) (input : Nat → Payload)
    (fill : Nat → Payload) (event lane : Nat)
    (selected : event % n = Source.lanePhase n lane) :
    ((run width n input fill (event + 1)).lanes lane).origin = some event ∧
    ∀ position, ((run width n input fill (event + 1)).lanes lane).value position =
      Numeric.affineSpec width (input event position) := by
  simp [run, sampleStep, run_clock, selected, Numeric.affine_contract]

theorem holds_when_unselected (width : Int) (n : Nat) (input : Nat → Payload)
    (fill : Nat → Payload) (event lane : Nat)
    (unselected : event % n ≠ Source.lanePhase n lane) :
    (run width n input fill (event + 1)).lanes lane = (run width n input fill event).lanes lane := by
  simp [run, sampleStep, run_clock, unselected]

/-- Every input sample is captured by one and only one public lane. Holding a
sample for several clock observations is intentional, not another capture. -/
theorem every_input_captured_once (width : Int) (n : Nat) (positive : 0 < n)
    (input : Nat → Payload) (fill : Nat → Payload) (event : Nat) :
    ∃ lane, lane < n ∧
      ((run width n input fill (event + 1)).lanes lane).origin = some event ∧
      (∀ position, ((run width n input fill (event + 1)).lanes lane).value position =
        Numeric.affineSpec width (input event position)) ∧
      ∀ other, other < n → event % n = Source.lanePhase n other → other = lane := by
  obtain ⟨lane, bound, phase, unique⟩ :=
    Source.phase_partition n (event % n) positive (Nat.mod_lt event positive)
  obtain ⟨identity, value⟩ := captures_current width n input fill event lane phase.symm
  exact ⟨lane, bound, identity, value, fun other ho hp => unique other ho hp.symm⟩

theorem captured_identity_is_past (width : Int) (n : Nat) (input : Nat → Payload)
    (fill : Nat → Payload) (count lane event : Nat)
    (identity : ((run width n input fill count).lanes lane).origin = some event) :
    event < count ∧ event % n = Source.lanePhase n lane ∧
      ∀ other, other < count → other % n = Source.lanePhase n lane → other ≤ event := by
  have h := run_contract width n input fill count lane
  simp only [DataContract, identity] at h
  exact ⟨h.1, h.2.1, h.2.2.1⟩

theorem startup_fill (width : Int) (n : Nat) (input : Nat → Payload)
    (fill : Nat → Payload) (lane : Nat) :
    ((run width n input fill 0).lanes lane).origin = none ∧
      ((run width n input fill 0).lanes lane).value = fill lane := ⟨rfl, rfl⟩

theorem eventual_capture (width : Int) (n : Nat) (positive : 0 < n)
    (input : Nat → Payload) (fill : Nat → Payload) (lane round : Nat) :
    ∃ event, round * n ≤ event ∧ event < (round + 1) * n ∧
      ((run width n input fill (event + 1)).lanes lane).origin = some event := by
  let event := round * n + Source.lanePhase n lane
  have phaseBound := Source.phase_bound n lane positive
  have selected : event % n = Source.lanePhase n lane := by
    simp [event, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt phaseBound]
  refine ⟨event, by omega, ?_, (captures_current width n input fill event lane selected).1⟩
  dsimp [event]
  rw [Nat.add_mul]
  omega

def samplePrefix (width : Int) (n : Nat) (input : Nat → Payload)
    (fill : Nat → Payload) (count lane : Nat) : List Sample :=
  (List.range count).map (fun event => (run width n input fill (event + 1)).lanes lane)

theorem prefix_length (width : Int) (n : Nat) (input : Nat → Payload)
    (fill : Nat → Payload) (count lane : Nat) :
    (samplePrefix width n input fill count lane).length = count := by simp [samplePrefix]

theorem prefix_consistency (width : Int) (n : Nat) (input : Nat → Payload)
    (fill : Nat → Payload) (small large lane : Nat) (bound : small ≤ large) :
    (samplePrefix width n input fill large lane).take small = samplePrefix width n input fill small lane := by
  simp only [samplePrefix, ← List.map_take, List.take_range, Nat.min_eq_left bound]

structure FrameSample where
  event : Nat
  value : Payload

/-- Source-shaped row deletion: traverse the input rows in order, retaining
exactly each downsampler's phase. Absolute indices retain phase across chunks. -/
def frameRows (width : Int) (n lane : Nat) (input : Nat → Payload) : List Nat → List FrameSample
  | [] => []
  | event :: rest =>
    if event % n = Source.lanePhase n lane then
      ⟨event, fun position => Numeric.affineExec width (input event position)⟩ ::
        frameRows width n lane input rest
    else frameRows width n lane input rest

def frameSpec (width : Int) (n lane : Nat) (input : Nat → Payload)
    (events : List Nat) : List FrameSample :=
  (events.filter (fun event => event % n == Source.lanePhase n lane)).map
    (fun event => ⟨event, fun position => Numeric.affineSpec width (input event position)⟩)

theorem frameRows_contract (width : Int) (n lane : Nat) (input : Nat → Payload)
    (events : List Nat) : frameRows width n lane input events = frameSpec width n lane input events := by
  induction events with
  | nil => rfl
  | cons event rest ih =>
    by_cases selected : event % n = Source.lanePhase n lane
    · simp [frameRows, frameSpec, selected, ih, Numeric.affine_contract]
    · simp [frameRows, frameSpec, selected, ih]

def frame (width : Int) (n lane : Nat) (input : Nat → Payload)
    (start count : Nat) : List FrameSample :=
  frameRows width n lane input ((List.range count).map (fun i => start + i))

theorem frame_identity (width : Int) (n lane : Nat) (input : Nat → Payload)
    (events : List Nat) :
    (frameRows width n lane input events).map FrameSample.event =
      events.filter (fun event => event % n == Source.lanePhase n lane) := by
  rw [frameRows_contract]
  simp [frameSpec, List.map_map, Function.comp_def]

theorem frame_composition (width : Int) (n lane : Nat) (input : Nat → Payload)
    (left right : List Nat) :
    frameRows width n lane input (left ++ right) =
      frameRows width n lane input left ++ frameRows width n lane input right := by
  simp [frameRows_contract, frameSpec, List.filter_append, List.map_append]

theorem frame_member_iff (width : Int) (n lane : Nat) (input : Nat → Payload)
    (events : List Nat) (event : Nat) :
    event ∈ (frameRows width n lane input events).map FrameSample.event ↔
      event ∈ events ∧ event % n = Source.lanePhase n lane := by
  rw [frame_identity]
  simp

theorem frame_no_duplicate_capture (width : Int) (n lane : Nat) (input : Nat → Payload)
    (events : List Nat) (unique : events.Nodup) :
    ((frameRows width n lane input events).map FrameSample.event).Nodup := by
  rw [frame_identity]
  exact unique.filter _

theorem empty_frame (width : Int) (n lane : Nat) (input : Nat → Payload) (start : Nat) :
    frame width n lane input start 0 = [] := by simp [frame, frameRows]

/-- Aligned frame row view. Each complete group of n input rows contributes
one output row per lane; frame task timing is not a scalar hardware clock. -/
def frameRow (width : Int) (n : Nat) (input : Nat → Payload)
    (row lane : Nat) : FrameSample :=
  ⟨row * n + Source.lanePhase n lane,
    fun position => Numeric.affineExec width
      (input (row * n + Source.lanePhase n lane) position)⟩

theorem frameRow_contract (width : Int) (n : Nat) (input : Nat → Payload)
    (row lane : Nat) :
    (frameRow width n input row lane).event = row * n + Source.lanePhase n lane ∧
    ∀ position, (frameRow width n input row lane).value position =
      Numeric.affineSpec width (input (row * n + Source.lanePhase n lane) position) := by
  simp [frameRow, Numeric.affine_contract]

theorem frameRow_unique (n : Nat) (positive : 0 < n) (rowA rowB laneA laneB : Nat)
    (ha : laneA < n) (hb : laneB < n)
    (same : rowA * n + Source.lanePhase n laneA = rowB * n + Source.lanePhase n laneB) :
    rowA = rowB ∧ laneA = laneB := by
  have pa := Source.phase_bound n laneA positive
  have pb := Source.phase_bound n laneB positive
  have quot := congrArg (fun t => t / n) same
  rw [CasperLean.OfDetectBus.radix_div _ _ _ positive pa,
    CasperLean.OfDetectBus.radix_div _ _ _ positive pb] at quot
  have rem := congrArg (fun t => t % n) same
  rw [CasperLean.OfDetectBus.radix_mod _ _ _ pa,
    CasperLean.OfDetectBus.radix_mod _ _ _ pb] at rem
  exact ⟨quot, Source.phase_injective n laneA laneB ha hb rem⟩

theorem frameRow_covers_input (n : Nat) (positive : 0 < n) (event : Nat) :
    ∃ row lane, lane < n ∧ row * n + Source.lanePhase n lane = event := by
  obtain ⟨lane, bound, phase, _⟩ :=
    Source.phase_partition n (event % n) positive (Nat.mod_lt event positive)
  refine ⟨event / n, lane, bound, ?_⟩
  rw [phase]
  simpa [Nat.mul_comm] using Nat.div_add_mod event n

/-- Different public lanes cannot expose the same captured input identity,
including during held observations. Payload equality is irrelevant. -/
theorem observed_origin_unique (width : Int) (n : Nat) (input : Nat → Payload)
    (fill : Nat → Payload) (count event left right : Nat)
    (hl : left < n) (hr : right < n)
    (leftOrigin : ((run width n input fill count).lanes left).origin = some event)
    (rightOrigin : ((run width n input fill count).lanes right).origin = some event) :
    left = right := by
  have leftPhase := (captured_identity_is_past width n input fill count left event leftOrigin).2.1
  have rightPhase := (captured_identity_is_past width n input fill count right event rightOrigin).2.1
  exact Source.phase_injective n left right hl hr (leftPhase.symm.trans rightPhase)

/-- The uniqueness claim is about actual executable output identities, rather
than only the phase predicate used to select a lane. -/
theorem every_input_observed_once (width : Int) (n : Nat) (positive : 0 < n)
    (input : Nat → Payload) (fill : Nat → Payload) (event : Nat) :
    ∃ lane, lane < n ∧
      ((run width n input fill (event + 1)).lanes lane).origin = some event ∧
      (∀ position, ((run width n input fill (event + 1)).lanes lane).value position =
        Numeric.affineSpec width (input event position)) ∧
      ∀ other, other < n →
        ((run width n input fill (event + 1)).lanes other).origin = some event → other = lane := by
  obtain ⟨lane, bound, identity, values, _⟩ :=
    every_input_captured_once width n positive input fill event
  exact ⟨lane, bound, identity, values, fun other ho same =>
    observed_origin_unique width n input fill (event + 1) event other lane ho bound same identity⟩

/-- Once captured, event identities can only stay fixed or increase at later
observations; held repetitions are allowed and time reversal is excluded. -/
theorem captured_identity_monotone (width : Int) (n : Nat) (input : Nat → Payload)
    (fill : Nat → Payload) (countA countB lane first second : Nat)
    (ordered : countA ≤ countB)
    (earlier : ((run width n input fill countA).lanes lane).origin = some first)
    (later : ((run width n input fill countB).lanes lane).origin = some second) :
    first ≤ second := by
  have before := captured_identity_is_past width n input fill countA lane first earlier
  have after := captured_identity_is_past width n input fill countB lane second later
  exact after.2.2 first (by omega) before.2.1

/-- A useful captured value never returns to an uninitialized observation.
This also establishes the existence premise needed by monotone ordering. -/
theorem captured_identity_persists (width : Int) (n : Nat) (input : Nat → Payload)
    (fill : Nat → Payload) (countA countB lane first : Nat)
    (ordered : countA ≤ countB)
    (earlier : ((run width n input fill countA).lanes lane).origin = some first) :
    ∃ second, ((run width n input fill countB).lanes lane).origin = some second ∧ first ≤ second := by
  have before := captured_identity_is_past width n input fill countA lane first earlier
  have laterContract := run_contract width n input fill countB lane
  cases identity : ((run width n input fill countB).lanes lane).origin with
  | none =>
      simp only [DataContract, identity] at laterContract
      exact False.elim (laterContract.2 first (by omega) before.2.1)
  | some second =>
      exact ⟨second, rfl,
        captured_identity_monotone width n input fill countA countB lane first second ordered earlier identity⟩

/-- Executable deletion on a prefix of one aligned group. This induction
connects the row iterator to its single selected row, without assuming a
filtering or primitive-correctness contract. -/
theorem frame_aligned_prefix (width : Int) (n : Nat) (input : Nat → Payload)
    (row lane count : Nat) : count ≤ n →
    frame width n lane input (row * n) count =
      if Source.lanePhase n lane < count then [frameRow width n input row lane] else [] := by
  induction count with
  | zero =>
      intro _
      simp [frame, frameRows]
  | succ count ih =>
      intro bound
      have countBound : count < n := by omega
      have previous := ih (by omega : count ≤ n)
      have residue : (row * n + count) % n = count :=
        CasperLean.OfDetectBus.radix_mod row n count countBound
      rw [frame, List.range_succ, List.map_append, frame_composition]
      simp only [List.map_cons, List.map_nil]
      change frame width n lane input (row * n) count ++
        frameRows width n lane input [row * n + count] = _
      rw [previous]
      by_cases before : Source.lanePhase n lane < count
      · have selected : count ≠ Source.lanePhase n lane := by omega
        have after : Source.lanePhase n lane < count + 1 := by omega
        simp [before, after, frameRows, residue, selected]
      · by_cases atCurrent : Source.lanePhase n lane = count
        · have after : Source.lanePhase n lane < count + 1 := by omega
          simp [frameRows, residue, atCurrent, frameRow]
        · have after : ¬Source.lanePhase n lane < count + 1 := by omega
          have selected : count ≠ Source.lanePhase n lane := Ne.symm atCurrent
          simp [before, after, frameRows, residue, selected]

/-- Each complete aligned group of n input rows executes to exactly the row
used by the public aligned-frame output API. -/
theorem aligned_frame_bridge (width : Int) (n : Nat) (positive : 0 < n)
    (input : Nat → Payload) (row lane : Nat) :
    frame width n lane input (row * n) n = [frameRow width n input row lane] := by
  have phaseBound := Source.phase_bound n lane positive
  simpa [phaseBound] using frame_aligned_prefix width n input row lane n (Nat.le_refl n)

end Trace
end Casper.Blocks.AdcSim
