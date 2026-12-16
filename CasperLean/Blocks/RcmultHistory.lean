/-
Arbitrary-history timing, provenance state, progress and distinguishing witnesses.
The state below stores tagged input events. Startup readout follows the existing
runner's current-type zero convention; it is not a vendor register-state claim.
-/
import CasperLean.Blocks.RcmultRun
import CasperLean.Blocks.RcmultStructure

namespace Casper.Rcmult
open Casper.HW Casper.Fixed

/-- Identity uses the input clock even when data and coefficient values repeat. -/
structure InputEvent where
  clock : ℕ
  data : TV
  coefficient : TV
  deriving DecidableEq, Repr

def eventAt (ins : Array (Array (Option TV))) (j n : ℕ) : Option InputEvent := do
  let d ← sample ins 0 n
  let coefficient ← sample ins j n
  pure ⟨n, d, coefficient⟩

/-- Cell k after t clock transitions. A missing input event occupies its clock
slot; there is no compression, stall, reset or enabled-event reindexing. -/
def stage (ins : Array (Array (Option TV))) (j t k : ℕ) : Option InputEvent :=
  if k < t then eventAt ins j (t - 1 - k) else none

/-- The represented L-cell history state has precisely the indices Fin L. -/
def historyState (L : ℕ) (ins : Array (Array (Option TV))) (j t : ℕ) :
    Fin L → Option InputEvent := fun k => stage ins j t k.val

/-- Executable simultaneous shift: cell zero admits the current event and
every other cell receives its predecessor's old value. Fin 0 has no cells. -/
def shiftState (L : ℕ) (admitted : Option InputEvent)
    (s : Fin L → Option InputEvent) : Fin L → Option InputEvent := fun k =>
  if hk : k.val = 0 then admitted
  else s ⟨k.val-1, by have := k.isLt; omega⟩

/-- Executable state evolution, independently recursive in clock time rather
than defined by the closed-form history above. -/
def operationalState (L : ℕ) (ins : Array (Array (Option TV))) (j : ℕ) :
    ℕ → Fin L → Option InputEvent
  | 0 => fun _ => none
  | t+1 => shiftState L (eventAt ins j t) (operationalState L ins j t)

theorem state_initial (L : ℕ) (ins : Array (Array (Option TV))) (j : ℕ) :
    historyState L ins j 0 = fun _ => none := by
  funext k
  simp [historyState, stage]

theorem stage_admit (ins : Array (Array (Option TV))) (j t : ℕ) :
    stage ins j (t+1) 0 = eventAt ins j t := by
  simp [stage]

theorem stage_shift (ins : Array (Array (Option TV))) (j t k : ℕ) :
    stage ins j (t+1) (k+1) = stage ins j t k := by
  have hs : t - (k+1) = t - 1 - k := by omega
  simp [stage, hs]

theorem state_transition (L : ℕ) (hL : 0 < L)
    (ins : Array (Array (Option TV))) (j t : ℕ) :
    historyState L ins j (t+1) ⟨0, hL⟩ = eventAt ins j t ∧
      ∀ k (hk : k+1 < L),
        historyState L ins j (t+1) ⟨k+1, hk⟩ =
          historyState L ins j t ⟨k, by omega⟩ := by
  constructor
  · exact stage_admit ins j t
  · intro k hk
    exact stage_shift ins j t k

/-- The executable shift-register recurrence is solved for every finite
prefix, every optional input history and every length, including zero. -/
theorem operationalState_eq_history (L : ℕ) (ins : Array (Array (Option TV)))
    (j t : ℕ) : operationalState L ins j t = historyState L ins j t := by
  induction t with
  | zero =>
    simpa only [operationalState] using (state_initial L ins j).symm
  | succ t ih =>
    funext k
    rw [operationalState, ih]
    by_cases hk : k.val = 0
    · simp [shiftState, hk, historyState, stage]
    · have hs : k.val = (k.val-1)+1 := by omega
      simp only [shiftState, dite_eq_right hk, historyState]
      simpa only [← hs] using (stage_shift ins j t (k.val-1)).symm

/-- Each cell's clock formula is obtained from actual input sampling, with no
assumption about a desired product or downstream output. -/
theorem eventAt_clock (ins : Array (Array (Option TV))) (j n : ℕ)
    (e : InputEvent) (h : eventAt ins j n = some e) : e.clock = n := by
  cases hd : sample ins 0 n with
  | none => simp [eventAt, hd] at h
  | some d =>
    cases hc : sample ins j n with
    | none => simp [eventAt, hd, hc] at h
    | some c =>
      have he : (⟨n, d, c⟩ : InputEvent) = e := by simpa [eventAt, hd, hc] using h
      rw [← he]

theorem stage_origin (ins : Array (Array (Option TV))) (j t k : ℕ)
    (e : InputEvent) (h : stage ins j t k = some e) :
    k < t ∧ e.clock + 1 + k = t := by
  by_cases hk : k < t
  · have he : eventAt ins j (t-1-k) = some e := by simpa [stage, hk] using h
    have hc := eventAt_clock ins j (t-1-k) e he
    exact ⟨hk, by omega⟩
  · simp [stage, hk] at h

/-- Mature output provenance. The current-presence guard is a model convention
and does not add an enable port to the source drawing. Startup has no input event. -/
def deliveredEvent (L : ℕ) (ins : Array (Array (Option TV))) (j t : ℕ) :
    Option InputEvent := do
  let _ ← sample ins 0 t
  let _ ← sample ins j t
  if L ≤ t then eventAt ins j (t-L) else none

/-- Output readout from the last history cell, including current-type startup
zero and optional-input suppression. L must be positive for this cell to exist. -/
def stateOutput (L : ℕ) (c : ChildConfig) (ins : Array (Array (Option TV)))
    (j t : ℕ) : Option TV := do
  let d ← sample ins 0 t
  let coefficient ← sample ins j t
  if L ≤ t then
    (stage ins j t (L-1)).map (fun e => product c e.data e.coefficient)
  else pure {product c d coefficient with bits := 0}

/-- Read the actual recursively evolved terminal cell. Current-input gating
and startup metadata are the runner convention, separate from event storage. -/
def operationalOutput (L : ℕ) (hL : 0 < L) (c : ChildConfig)
    (ins : Array (Array (Option TV))) (j t : ℕ) : Option TV := do
  let d ← sample ins 0 t
  let coefficient ← sample ins j t
  if L ≤ t then
    (operationalState L ins j t ⟨L-1, by omega⟩).map
      (fun e => product c e.data e.coefficient)
  else pure {product c d coefficient with bits := 0}

theorem last_stage (L : ℕ) (hL : 0 < L) (ins : Array (Array (Option TV)))
    (j t : ℕ) (ht : L ≤ t) :
    stage ins j t (L-1) = eventAt ins j (t-L) := by
  have hk : L-1 < t := by omega
  have hs : t-1-(L-1) = t-L := by omega
  simp [stage, hk, hs]

theorem operational_terminal (L : ℕ) (hL : 0 < L)
    (ins : Array (Array (Option TV))) (j t : ℕ) :
    operationalState L ins j t ⟨L-1, by omega⟩ = stage ins j t (L-1) := by
  rw [operationalState_eq_history]
  rfl

theorem operational_mature (L : ℕ) (hL : 0 < L)
    (ins : Array (Array (Option TV))) (j t : ℕ) (ht : L ≤ t) :
    operationalState L ins j t ⟨L-1, by omega⟩ = eventAt ins j (t-L) := by
  rw [operational_terminal L hL, last_stage L hL ins j t ht]

theorem operationalOutput_eq_stateOutput (L : ℕ) (hL : 0 < L) (c : ChildConfig)
    (ins : Array (Array (Option TV))) (j t : ℕ) :
    operationalOutput L hL c ins j t = stateOutput L c ins j t := by
  simp only [operationalOutput, stateOutput, operational_terminal L hL]

theorem state_output_bridge (L : ℕ) (hL : 0 < L) (c : ChildConfig)
    (ins : Array (Array (Option TV))) (j t : ℕ) :
    stateOutput L c ins j t = laneSpec L c ins j t := by
  by_cases ht : L ≤ t
  · simp [stateOutput, laneSpec, ht, last_stage L hL ins j t ht,
      eventAt]
  · simp [stateOutput, laneSpec, ht]

/-- Actual netlist execution is the readout of the explicit initialized,
clock-by-clock history recurrence for both lanes. -/
theorem machine_state (L : ℕ) (hL : 0 < L) (rc ic : ChildConfig)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t ≤ T) :
    sample ((machine L rc ic).run ins T) 0 t = stateOutput L rc ins 2 t ∧
      sample ((machine L rc ic).run ins T) 1 t = stateOutput L ic ins 1 t := by
  rw [state_output_bridge L hL, state_output_bridge L hL]
  exact machine_sample L (by omega) rc ic ins T t ht

/-- The independently executable initialized shift machine and Netlist.run
agree at every observed clock, including fill and arbitrary input holes. -/
theorem machine_operational_state (L : ℕ) (hL : 0 < L) (rc ic : ChildConfig)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t ≤ T) :
    sample ((machine L rc ic).run ins T) 0 t = operationalOutput L hL rc ins 2 t ∧
      sample ((machine L rc ic).run ins T) 1 t = operationalOutput L hL ic ins 1 t := by
  rw [operationalOutput_eq_stateOutput, operationalOutput_eq_stateOutput]
  exact machine_state L hL rc ic ins T t ht

theorem mature_value (L : ℕ) (c : ChildConfig) (ins : Array (Array (Option TV)))
    (j t : ℕ) (ht : L ≤ t) :
    laneSpec L c ins j t =
      (deliveredEvent L ins j t).map (fun e => product c e.data e.coefficient) := by
  simp [laneSpec, deliveredEvent, eventAt, ht]

theorem machine_provenance (L : ℕ) (hL : 0 < L) (rc ic : ChildConfig)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t ≤ T) (hm : L ≤ t) :
    sample ((machine L rc ic).run ins T) 0 t =
      (deliveredEvent L ins 2 t).map (fun e => product rc e.data e.coefficient) ∧
    sample ((machine L rc ic).run ins T) 1 t =
      (deliveredEvent L ins 1 t).map (fun e => product ic e.data e.coefficient) := by
  obtain ⟨hr, hi⟩ := machine_sample L (by omega) rc ic ins T t ht
  rw [hr, hi, mature_value L rc ins 2 t hm, mature_value L ic ins 1 t hm]
  exact ⟨rfl, rfl⟩

theorem delivered_clock (L : ℕ) (ins : Array (Array (Option TV))) (j t : ℕ)
    (e : InputEvent) (he : deliveredEvent L ins j t = some e) :
    L ≤ t ∧ e.clock + L = t := by
  cases hd : sample ins 0 t with
  | none => simp [deliveredEvent, hd] at he
  | some d =>
    cases hc : sample ins j t with
    | none => simp [deliveredEvent, hd, hc] at he
    | some c =>
      by_cases ht : L ≤ t
      · have hp : eventAt ins j (t-L) = some e := by
          simpa [deliveredEvent, hd, hc, ht] using he
        have hn := eventAt_clock ins j (t-L) e hp
        exact ⟨ht, by omega⟩
      · simp [deliveredEvent, hd, hc, ht] at he

/-- Equal payloads cannot conceal duplication: the same input-clock identity
has exactly one possible delivery clock in a lane. -/
theorem no_duplication (L : ℕ) (ins : Array (Array (Option TV))) (j t u : ℕ)
    (e f : InputEvent) (he : deliveredEvent L ins j t = some e)
    (hf : deliveredEvent L ins j u = some f) (hid : e.clock = f.clock) : t = u := by
  have ht := delivered_clock L ins j t e he
  have hu := delivered_clock L ins j u f hf
  omega

theorem order_preserved (L : ℕ) (ins : Array (Array (Option TV))) (j t u : ℕ)
    (e f : InputEvent) (he : deliveredEvent L ins j t = some e)
    (hf : deliveredEvent L ins j u = some f) (htu : t < u) : e.clock < f.clock := by
  have ht := delivered_clock L ins j t e he
  have hu := delivered_clock L ins j u f hf
  omega

theorem lane_alignment (L : ℕ) (ins : Array (Array (Option TV))) (t : ℕ)
    (e f : InputEvent) (he : deliveredEvent L ins 2 t = some e)
    (hf : deliveredEvent L ins 1 t = some f) : e.clock = f.clock := by
  have ht := delivered_clock L ins 2 t e he
  have hu := delivered_clock L ins 1 t f hf
  omega

/-- Explicit input-side service suffices: the old operands supply the event,
and current operands satisfy the repository runner's presence guard. -/
theorem event_delivery (L : ℕ) (ins : Array (Array (Option TV))) (j n : ℕ)
    (d coefficient nowD nowCoefficient : TV)
    (hd : sample ins 0 n = some d) (hc : sample ins j n = some coefficient)
    (hnd : sample ins 0 (n+L) = some nowD)
    (hnc : sample ins j (n+L) = some nowCoefficient) :
    deliveredEvent L ins j (n+L) = some ⟨n, d, coefficient⟩ := by
  simp [deliveredEvent, eventAt, hd, hc, hnd, hnc]

theorem lane_delivery (L : ℕ) (c : ChildConfig) (ins : Array (Array (Option TV)))
    (j n : ℕ) (d coefficient nowD nowCoefficient : TV)
    (hd : sample ins 0 n = some d) (hc : sample ins j n = some coefficient)
    (hnd : sample ins 0 (n+L) = some nowD)
    (hnc : sample ins j (n+L) = some nowCoefficient) :
    laneSpec L c ins j (n+L) = some (product c d coefficient) := by
  simp [laneSpec, hd, hc, hnd, hnc]

/-- Complete two-output delivery and progress for every event n, under explicit
past and current input service. No output-side condition appears as a premise. -/
theorem machine_delivery (L : ℕ) (hL : 0 < L) (rc ic : ChildConfig)
    (ins : Array (Array (Option TV))) (T n : ℕ) (hT : n+L ≤ T)
    (d sine cosine nowD nowSine nowCosine : TV)
    (hd : sample ins 0 n = some d)
    (hs : sample ins 1 n = some sine) (hc : sample ins 2 n = some cosine)
    (hnd : sample ins 0 (n+L) = some nowD)
    (hns : sample ins 1 (n+L) = some nowSine)
    (hnc : sample ins 2 (n+L) = some nowCosine) :
    sample ((machine L rc ic).run ins T) 0 (n+L) = some (product rc d cosine) ∧
      sample ((machine L rc ic).run ins T) 1 (n+L) = some (product ic d sine) := by
  obtain ⟨hr, hi⟩ := machine_sample L (by omega) rc ic ins T (n+L) hT
  rw [hr, hi]
  exact ⟨lane_delivery L rc ins 2 n d cosine nowD nowCosine hd hc hnd hnc,
    lane_delivery L ic ins 1 n d sine nowD nowSine hd hs hnd hns⟩

theorem lane_startup (L : ℕ) (c : ChildConfig) (ins : Array (Array (Option TV)))
    (j t : ℕ) (ht : t < L) (d coefficient : TV)
    (hd : sample ins 0 t = some d) (hc : sample ins j t = some coefficient) :
    laneSpec L c ins j t = some {product c d coefficient with bits := 0} := by
  simp [laneSpec, hd, hc, show ¬L ≤ t by omega]

theorem lane_missing_data (L : ℕ) (c : ChildConfig) (ins : Array (Array (Option TV)))
    (j t : ℕ) (hd : sample ins 0 t = none) : laneSpec L c ins j t = none := by
  simp [laneSpec, hd]

theorem lane_missing_coefficient (L : ℕ) (c : ChildConfig)
    (ins : Array (Array (Option TV))) (j t : ℕ) (hc : sample ins j t = none) :
    laneSpec L c ins j t = none := by
  cases hd : sample ins 0 t <;> simp [laneSpec, hd, hc]

theorem machine_missing_data (L : ℕ) (hL : 0 < L) (rc ic : ChildConfig)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t ≤ T)
    (hd : sample ins 0 t = none) :
    sample ((machine L rc ic).run ins T) 0 t = none ∧
      sample ((machine L rc ic).run ins T) 1 t = none := by
  obtain ⟨hr, hi⟩ := machine_sample L (by omega) rc ic ins T t ht
  rw [hr, hi]
  exact ⟨lane_missing_data L rc ins 2 t hd, lane_missing_data L ic ins 1 t hd⟩

/-- Finite observation of arbitrary infinite input histories. -/
def streamInputs (data sine cosine : ℕ → Option TV) (T : ℕ) :
    Array (Array (Option TV)) :=
  #[(List.range (T+1)).toArray.map data,
    (List.range (T+1)).toArray.map sine,
    (List.range (T+1)).toArray.map cosine]

theorem streamInputs_samples (data sine cosine : ℕ → Option TV) (T t : ℕ)
    (ht : t ≤ T) :
    sample (streamInputs data sine cosine T) 0 t = data t ∧
      sample (streamInputs data sine cosine T) 1 t = sine t ∧
      sample (streamInputs data sine cosine T) 2 t = cosine t := by
  simp [streamInputs, sample, show t < T+1 by omega]

/-- The horizon-free mathematical history of one lane. -/
def streamLane (L : ℕ) (c : ChildConfig) (data coefficient : ℕ → Option TV)
    (t : ℕ) : Option TV := do
  let d ← data t
  let b ← coefficient t
  if L ≤ t then do
    let oldD ← data (t-L)
    let oldB ← coefficient (t-L)
    pure (product c oldD oldB)
  else pure {product c d b with bits := 0}

/-- Every finite observation of arbitrary infinite histories has the same
horizon-free result. There is no finite upper bound on useful operation. -/
theorem stream_contract (L : ℕ) (hL : 0 < L) (rc ic : ChildConfig)
    (data sine cosine : ℕ → Option TV) (T t : ℕ) (ht : t ≤ T) :
    sample ((machine L rc ic).run (streamInputs data sine cosine T) T) 0 t =
      streamLane L rc data cosine t ∧
    sample ((machine L rc ic).run (streamInputs data sine cosine T) T) 1 t =
      streamLane L ic data sine t := by
  obtain ⟨hr, hi⟩ := machine_sample L (by omega) rc ic
    (streamInputs data sine cosine T) T t ht
  rw [hr, hi]
  simp [laneSpec, streamLane, streamInputs, sample,
    show t < T+1 by omega, show t-L < T+1 by omega]

theorem stream_prefix (L : ℕ) (hL : 0 < L) (rc ic : ChildConfig)
    (data sine cosine : ℕ → Option TV) (T U t : ℕ) (ht : t ≤ T) (hu : t ≤ U) :
    sample ((machine L rc ic).run (streamInputs data sine cosine T) T) 0 t =
      sample ((machine L rc ic).run (streamInputs data sine cosine U) U) 0 t ∧
    sample ((machine L rc ic).run (streamInputs data sine cosine T) T) 1 t =
      sample ((machine L rc ic).run (streamInputs data sine cosine U) U) 1 t := by
  have hT := stream_contract L hL rc ic data sine cosine T t ht
  have hU := stream_contract L hL rc ic data sine cosine U t hu
  exact ⟨hT.1.trans hU.1.symm, hT.2.trans hU.2.symm⟩

def constantInputs (d sine cosine : TV) (T : ℕ) : Array (Array (Option TV)) :=
  streamInputs (fun _ => some d) (fun _ => some sine) (fun _ => some cosine) T

theorem constantInputs_samples (d sine cosine : TV) (T t : ℕ) (ht : t ≤ T) :
    sample (constantInputs d sine cosine T) 0 t = some d ∧
      sample (constantInputs d sine cosine T) 1 t = some sine ∧
      sample (constantInputs d sine cosine T) 2 t = some cosine :=
  streamInputs_samples _ _ _ T t ht

/-- Parameterized productive witness for every positive latency, every pair
of inherited-child modes, every observation clock, and arbitrary payloads. -/
theorem productive_witness (L : ℕ) (hL : 0 < L) (rc ic : ChildConfig)
    (d sine cosine : TV) (n : ℕ) :
    sample ((machine L rc ic).run (constantInputs d sine cosine (n+L)) (n+L))
      0 (n+L) = some (product rc d cosine) ∧
    sample ((machine L rc ic).run (constantInputs d sine cosine (n+L)) (n+L))
      1 (n+L) = some (product ic d sine) := by
  have hp := constantInputs_samples d sine cosine (n+L) n (by omega)
  have hn := constantInputs_samples d sine cosine (n+L) (n+L) (by omega)
  exact machine_delivery L hL rc ic _ (n+L) n (by omega) d sine cosine d sine cosine
    hp.1 hp.2.1 hp.2.2 hn.1 hn.2.1 hn.2.2

/-- A legal nonzero unsigned word at every positive represented input width. -/
def unitWord (w : ℕ) : TV := ⟨{w := w, arith := .unsigned, bp := 0}, 1⟩

theorem unitWord_canonical (w : ℕ) (hw : 0 < w) : Canonical (unitWord w) := by
  exact ⟨hw, rfl, Nat.one_lt_two_pow (Nat.pos_iff_ne_zero.mp hw)⟩

theorem unitWord_val (w : ℕ) : (unitWord w).val = 1 := by
  simp [unitWord, TV.val, ofBits]

/-- Unit operands remain nonzero for every resolved precision, signedness,
quantizer and overflow policy. User precision rescales one to integer four at
bp=2; four is representable in both signed and unsigned eight-bit outputs. -/
theorem product_unit (w : ℕ) (hw : 0 < w) (c : ChildConfig) :
    (product c (unitWord w) (unitWord w)).val =
      if c.precision = .full then 1 else 4 := by
  cases hc : c.precision with
  | full =>
    rw [product_full_val c hc _ _ (unitWord_canonical w hw) (unitWord_canonical w hw)]
    simp [unitWord_val]
  | user a q o =>
    rw [product_user_val c a q o hc]
    simp only [unitWord_val]
    cases a <;> cases o <;>
      norm_num [unitWord, hc, requant, fit, Casper.Fixed.lo, Casper.Fixed.hi]

theorem product_unit_nonzero (w : ℕ) (hw : 0 < w) (c : ChildConfig) :
    (product c (unitWord w) (unitWord w)).val ≠ 0 := by
  rw [product_unit w hw c]
  split <;> norm_num

/-- A canonical positive-width, nonzero productive witness for every latency,
all inherited child configurations and every input-event time. -/
theorem canonical_productive_witness (w : ℕ) (hw : 0 < w) (L : ℕ) (hL : 0 < L)
    (rc ic : ChildConfig) (n : ℕ) :
    let u := unitWord w
    let ins := constantInputs u u u (n+L)
    Canonical u ∧
      (sample ((machine L rc ic).run ins (n+L)) 0 (n+L)).map TV.val =
        some (if rc.precision = .full then 1 else 4) ∧
      (sample ((machine L rc ic).run ins (n+L)) 1 (n+L)).map TV.val =
        some (if ic.precision = .full then 1 else 4) ∧
      (product rc u u).val ≠ 0 ∧ (product ic u u).val ≠ 0 := by
  dsimp only
  have hp := productive_witness L hL rc ic (unitWord w) (unitWord w) (unitWord w) n
  refine ⟨unitWord_canonical w hw, ?_, ?_, product_unit_nonzero w hw rc,
    product_unit_nonzero w hw ic⟩
  · rw [hp.1]
    simp only [Option.map_some, product_unit w hw rc]
  · rw [hp.2]
    simp only [Option.map_some, product_unit w hw ic]

/-- Repeated equal payloads still represent distinct ordered input events.
The actual output payloads agree, but the separately proved clock identities
are n and n+1 at the two different delivery clocks. -/
theorem repeated_payload_order_witness (L : ℕ) (hL : 0 < L) (c : ChildConfig)
    (w : ℕ) (hw : 0 < w) (n : ℕ) :
    let u := unitWord w
    let ins := constantInputs u u u (n+1+L)
    Canonical u ∧
      deliveredEvent L ins 2 (n+L) = some ⟨n, u, u⟩ ∧
      deliveredEvent L ins 2 (n+1+L) = some ⟨n+1, u, u⟩ ∧
      n+L < n+1+L ∧
      sample ((machine L c c).run ins (n+1+L)) 0 (n+L) =
        sample ((machine L c c).run ins (n+1+L)) 0 (n+1+L) := by
  dsimp only
  let u := unitWord w
  let ins := constantInputs u u u (n+1+L)
  have hp := constantInputs_samples u u u (n+1+L) n (by omega)
  have hq := constantInputs_samples u u u (n+1+L) (n+1) (by omega)
  have ht := constantInputs_samples u u u (n+1+L) (n+L) (by omega)
  have hu := constantInputs_samples u u u (n+1+L) (n+1+L) (by omega)
  have he := event_delivery L ins 2 n u u u u hp.1 hp.2.2 ht.1 ht.2.2
  have hf := event_delivery L ins 2 (n+1) u u u u hq.1 hq.2.2 hu.1 hu.2.2
  have hx := machine_delivery L hL c c ins (n+1+L) n (by omega)
    u u u u u u hp.1 hp.2.1 hp.2.2 ht.1 ht.2.1 ht.2.2
  have hy := machine_delivery L hL c c ins (n+1+L) (n+1) (by omega)
    u u u u u u hq.1 hq.2.1 hq.2.2 hu.1 hu.2.1 hu.2.2
  exact ⟨unitWord_canonical w hw, he, hf, by omega, hx.1.trans hy.1.symm⟩

theorem zero_bits_val (v : TV) : ({v with bits := 0} : TV).val = 0 := by
  have h : ¬ (2 : ℕ)^(v.ty.w-1) ≤ 0 := not_le.mpr (Nat.two_pow_pos _)
  simp [TV.val, ofBits, h]

/-- Every positive-latency mode distinguishes clock-zero fill from mature
nonzero delivery, including one-bit inputs and every user quantizer/overflow. -/
theorem startup_delivery_witness (w : ℕ) (hw : 0 < w) (L : ℕ) (hL : 0 < L)
    (rc ic : ChildConfig) :
    let u := unitWord w
    let ins := constantInputs u u u L
    (sample ((machine L rc ic).run ins L) 0 0).map TV.val = some 0 ∧
      (sample ((machine L rc ic).run ins L) 1 0).map TV.val = some 0 ∧
      (sample ((machine L rc ic).run ins L) 0 L).map TV.val =
        some (if rc.precision = .full then 1 else 4) ∧
      (sample ((machine L rc ic).run ins L) 1 L).map TV.val =
        some (if ic.precision = .full then 1 else 4) := by
  dsimp only
  let u := unitWord w
  let ins := constantInputs u u u L
  have hs := constantInputs_samples u u u L 0 (by omega)
  have hm := machine_sample L (by omega) rc ic ins L 0 (by omega)
  have hr := lane_startup L rc ins 2 0 hL u u hs.1 hs.2.2
  have hi := lane_startup L ic ins 1 0 hL u u hs.1 hs.2.1
  have hp := canonical_productive_witness w hw L hL rc ic 0
  simp only [Nat.zero_add] at hp
  refine ⟨?_, ?_, hp.2.1, hp.2.2.1⟩
  · rw [hm.1, hr]
    simp only [Option.map_some, zero_bits_val]
  · rw [hm.2, hi]
    simp only [Option.map_some, zero_bits_val]

/-- Nonzero signed inputs distinguish sign, real/cos versus imag/sin wiring,
and an exact one-clock delay. Full-precision outputs have eight signed bits. -/
theorem signed_port_witness :
    let d : TV := ⟨{w := 4, arith := .signed}, 14⟩
    let sine : TV := ⟨{w := 4, arith := .signed}, 5⟩
    let cosine : TV := ⟨{w := 4, arith := .signed}, 3⟩
    (sample ((machine 1 {} {}).run (constantInputs d sine cosine 1) 1) 0 1).map TV.val =
      some (-6) ∧
    (sample ((machine 1 {} {}).run (constantInputs d sine cosine 1) 1) 1 1).map TV.val =
      some (-10) := by
  dsimp only
  have h := productive_witness 1 (by decide) {} {}
    (⟨{w := 4, arith := .signed}, 14⟩ : TV)
    (⟨{w := 4, arith := .signed}, 5⟩ : TV)
    (⟨{w := 4, arith := .signed}, 3⟩ : TV) 0
  rcases h with ⟨hr, hi⟩
  rw [hr, hi]
  norm_num [product, fullProduct, TV.val, ofBits, toBits]

/-- The same raw product overflows user-defined signed eight-bit output after
scaling to bp=2: wrapping gives -60, saturation gives 127. Both lanes execute. -/
theorem user_overflow_witness :
    let x : TV := ⟨{w := 4, arith := .signed}, 7⟩
    let rc : ChildConfig := {precision := .user .signed .truncate .wrap}
    let ic : ChildConfig := {precision := .user .signed .truncate .saturate}
    (sample ((machine 2 rc ic).run (constantInputs x x x 2) 2) 0 2).map TV.val =
      some (-60) ∧
    (sample ((machine 2 rc ic).run (constantInputs x x x 2) 2) 1 2).map TV.val =
      some 127 := by
  dsimp only
  have h := productive_witness 2 (by decide)
    {precision := .user .signed .truncate .wrap}
    {precision := .user .signed .truncate .saturate}
    (⟨{w := 4, arith := .signed}, 7⟩ : TV)
    (⟨{w := 4, arith := .signed}, 7⟩ : TV)
    (⟨{w := 4, arith := .signed}, 7⟩ : TV) 0
  rcases h with ⟨hr, hi⟩
  rw [hr, hi]
  norm_num [product, userProduct, TV.val, ofBits, toBits, requant, fit,
    Casper.Fixed.lo, Casper.Fixed.hi]

theorem user_rounding_witness :
    let x : TV := ⟨{w := 4, arith := .signed, bp := 2}, 3⟩
    let y : TV := ⟨{w := 4, arith := .signed, bp := 2}, 2⟩
    (product {precision := .user .signed .truncate .wrap} x y).val = 1 ∧
      (product {precision := .user .signed .roundEven .wrap} x y).val = 2 := by
  norm_num [product, userProduct, TV.val, ofBits, toBits, requant, Casper.Fixed.round, fit]

/-- A present event at clock zero is suppressed at its delivery clock by the
current-data hole. This preserves the existing runner defect/boundary rather
than claiming an unconditional lossless physical pipeline. -/
theorem current_hole_counterexample :
    let x : TV := ⟨{w := 4, arith := .signed}, 2⟩
    let c : TV := ⟨{w := 4, arith := .signed}, 3⟩
    let ins : Array (Array (Option TV)) :=
      #[#[some x, none], #[some c, some c], #[some c, some c]]
    eventAt ins 2 0 = some ⟨0, x, c⟩ ∧
      (product {} x c).val = 6 ∧
      sample ((machine 1 {} {}).run ins 1) 0 1 = none ∧
      sample ((machine 1 {} {}).run ins 1) 1 1 = none := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp [eventAt, sample]
  · norm_num [product, fullProduct, TV.val, ofBits, toBits]
  · apply machine_missing_data 1 (by decide) {} {} _ 1 1 (by decide)
    simp [sample]

theorem boundary_witnesses (rc ic : ChildConfig)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    checked {multLatency := -1, realConfig := rc, imagConfig := ic} =
      .error "rcmult: negative resolved latency (Lean adapter)" ∧
    (machine 0 rc ic).run ins T = #[] ∧
    resolveLatency none = .error "rcmult: missing resolved mult_latency (Lean adapter)" := by
  simp [checked, machine, Netlist.run, resolveLatency]

end Casper.Rcmult
