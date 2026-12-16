import CasperLean.Blocks.PolynomialSemantics

/-!
# Polynomial state, causality, progress, and distinguishing witnesses

These results concern the recursively interpreted, source-wired circuit.
Register histories are exact finite banks with one ordinary-clock shift per
step. No enable, reset, validity or backpressure pin is added. Optional
absence is the formal missing-input/Error convention, not a vendor pin.
-/

namespace Casper.Polynomial

abbrev DelayState (α : Type) (latency : Nat) := Fin latency → Option α

/-- The finite bank immediately before consuming clock t. -/
def delayState (latency : Nat) (input : Trace α) (t : Int) : DelayState α latency :=
  fun slot => input (t - (latency : Int) + (slot.val : Int))

/-- A physical-order shift: oldest slot is read; current input enters last. -/
def shiftRegister (latency : Nat) (state : DelayState α latency) (input : Option α) :
    DelayState α latency :=
  fun slot => if h : slot.val + 1 < latency then state ⟨slot.val + 1, h⟩ else input

def registerOutput (latency : Nat) (state : DelayState α latency) (input : Option α) :
    Option α :=
  if h : 0 < latency then state ⟨0, h⟩ else input

/-- Exact register-state evolution for arbitrary, unbounded input histories. -/
theorem delay_state_transition (latency : Nat) (input : Trace α) (t : Int) :
    delayState latency input (t + 1) =
      shiftRegister latency (delayState latency input t) (input t) := by
  funext slot
  by_cases h : slot.val + 1 < latency
  · simp only [delayState, shiftRegister, h, ↓reduceDIte]
    congr 1
    omega
  · simp only [delayState, shiftRegister, h, ↓reduceDIte]
    congr 1
    have hs := slot.isLt
    omega

theorem register_output_delay (latency : Nat) (input : Trace α) (t : Int) :
    registerOutput latency (delayState latency input t) (input t) =
      input (t - (latency : Int)) := by
  cases latency with
  | zero => simp [registerOutput]
  | succ n => simp [registerOutput, delayState]

/-- Startup bank contents are inherited from the explicit pre-start history. -/
theorem register_initially_empty (latency : Nat) (input : Trace α)
    (h : ∀ t, t < 0 → input t = none) :
    ∀ slot, delayState latency input 0 slot = none := by
  intro slot
  apply h
  have hs := slot.isLt
  omega

def nodeLatency : Circuit → Nat
  | .x => 0
  | .coefficient _ _ => 0
  | .delay latency _ => latency
  | .multiply latency _ _ => latency
  | .accumulate latency _ _ _ _ => latency

/-- Combinational input of one represented output register bank. -/
def nodeSignal (c : ActiveConfig) (p : Profile) (i : Inputs α) : Circuit → Trace Dyadic
  | .x => xInput c i
  | .coefficient poly coefficient => coefficientInput i poly coefficient
  | .delay _ input => evaluate c p i input
  | .multiply _ left right =>
      fun t => map₂ Dyadic.mul (evaluate c p i left t) (evaluate c p i right t)
  | .accumulate _ poly stage left right =>
      fun t => stageOption p poly stage (evaluate c p i left t) (evaluate c p i right t)

/-- Each interpreted node is realized by the proved finite shift-register bank. -/
theorem node_register_semantics (c : ActiveConfig) (p : Profile) (i : Inputs α)
    (node : Circuit) (t : Int) :
    evaluate c p i node t =
      registerOutput (nodeLatency node)
        (delayState (nodeLatency node) (nodeSignal c p i node) t)
        (nodeSignal c p i node t) := by
  rw [register_output_delay]
  cases node <;> simp [nodeLatency, nodeSignal, evaluate]

/-- Prefix extension appends precisely the next clock; it never resets state. -/
theorem run_prefix_step (r : Resolved) (p : Profile) (i : Inputs α) (n : Nat) :
    run r p i (n + 1) = run r p i n ++ [execute r p i (n : Int)] := by
  simp [run, List.range_succ]

/-- Inputs are compared by event identity, not merely by observed output values. -/
def InputsAgreeThrough (i j : Inputs α) (t : Int) : Prop :=
  (∀ s, s ≤ t → i.misc s = j.misc s) ∧
  (∀ s, s ≤ t → i.x s = j.x s) ∧
  (∀ poly coefficient s, s ≤ t → i.coefficient poly coefficient s =
    j.coefficient poly coefficient s)

theorem inputs_agree_mono (i j : Inputs α) (s t : Int)
    (h : InputsAgreeThrough i j t) (hst : s ≤ t) : InputsAgreeThrough i j s := by
  exact ⟨fun u hu => h.1 u (by omega),
    fun u hu => h.2.1 u (by omega),
    fun poly coefficient u hu => h.2.2 poly coefficient u (by omega)⟩

theorem evaluate_causal (c : ActiveConfig) (p : Profile) (node : Circuit)
    (i j : Inputs α) (t : Int) (h : InputsAgreeThrough i j t) :
    evaluate c p i node t = evaluate c p j node t := by
  induction node generalizing t with
  | x => simp only [evaluate, xInput, xInputWord, h.2.1 t (by omega)]
  | coefficient poly coefficient =>
      simp only [evaluate, coefficientInput, h.2.2 poly coefficient t (by omega)]
  | delay latency input ih =>
      exact ih (t - (latency : Int)) (inputs_agree_mono i j _ t h (by omega))
  | multiply latency left right ihl ihr =>
      have ha := inputs_agree_mono i j (t - (latency : Int)) t h (by omega)
      simp only [evaluate, ihl _ ha, ihr _ ha]
  | accumulate latency poly stage left right ihl ihr =>
      have ha := inputs_agree_mono i j (t - (latency : Int)) t h (by omega)
      simp only [evaluate, ihl _ ha, ihr _ ha]

theorem outputs_ext (a b : Outputs α) (hm : a.misc = b.misc)
    (hx : a.x = b.x) (hv : a.values = b.values) : a = b := by
  cases a
  cases b
  simp_all

/-- Changing any future input leaves every current output unchanged. -/
theorem execute_causal (r : Resolved) (p : Profile) (i j : Inputs α) (t : Int)
    (h : InputsAgreeThrough i j t) : execute r p i t = execute r p j t := by
  cases r with
  | bypass =>
      simp only [execute, h.1 t (by omega), h.2.1 t (by omega)]
  | active c =>
      apply outputs_ext
      · exact h.1 _ (by omega)
      · change xWordCircuit c i t = xWordCircuit c j t
        simp only [xWordCircuit, xInputWord,
          h.2.1 (t - (xFinalLatency c : Int) - (xPrefixLatency c : Int)) (by omega)]
      · apply congrArg (fun f : Nat → Option Word => (List.range c.nPolys).map f)
        funext poly
        have he := evaluate_causal c p
          (sumCircuit (activeDegree c) c.multLatency poly (activeDegree c))
          i j (t - (c.convLatency : Int)) (inputs_agree_mono i j _ t h (by omega))
        simp only [executeValue, he]

/-- Longest represented register path; this is an exact optional-value fill depth. -/
def circuitDepth : Circuit → Nat
  | .x => 0
  | .coefficient _ _ => 0
  | .delay latency input => latency + circuitDepth input
  | .multiply latency left right => latency + max (circuitDepth left) (circuitDepth right)
  | .accumulate latency _ _ left right => latency + max (circuitDepth left) (circuitDepth right)

def InputReadyFrom (i : Inputs α) (start : Int) : Prop :=
  (∀ t, start ≤ t → ∃ w, i.x t = some w) ∧
  (∀ poly coefficient t, start ≤ t → ∃ w, i.coefficient poly coefficient t = some w)

def InputEmptyBefore (i : Inputs α) (start : Int) : Prop :=
  (∀ t, t < start → i.x t = none) ∧
  (∀ poly coefficient t, t < start → i.coefficient poly coefficient t = none)

theorem xInput_ready (c : ActiveConfig) (i : Inputs α) (start t : Int)
    (h : InputReadyFrom i start) (ht : start ≤ t) : ∃ v, xInput c i t = some v := by
  rcases h.1 t ht with ⟨w, hw⟩
  rcases convert_wrap_total (xFormat c) .truncate (wordValue w) with ⟨v, hv⟩
  exact ⟨wordValue v, by simp [xInput, xInputWord, hw, hv]⟩

theorem coefficientInput_ready (i : Inputs α) (start t : Int) (poly coefficient : Nat)
    (h : InputReadyFrom i start) (ht : start ≤ t) :
    ∃ v, coefficientInput i poly coefficient t = some v := by
  rcases h.2 poly coefficient t ht with ⟨w, hw⟩
  exact ⟨wordValue w, by simp [coefficientInput, hw]⟩

/-- Full-precision Add has no hidden child-composition or delivery assumption. -/
theorem fullAddition_stage (poly stage : Nat) (a b : Dyadic) :
    stageOption fullAddition poly stage (some a) (some b) = some (a.add b) := by rfl

/-- Resolved intermediate casts have no Error-overflow delivery filter.
Subtraction, signedness, widths, binary points and rounding remain unrestricted. -/
def TotalProfile (p : Profile) : Prop :=
  ∀ poly stage cast, p.precision poly stage = some cast →
    cast.overflow = .wrap ∨ cast.overflow = .saturate

theorem fullAddition_total : TotalProfile fullAddition := by
  intro poly stage cast h
  simp [fullAddition] at h

theorem stageValue_total (p : Profile) (hp : TotalProfile p)
    (poly stage : Nat) (a b : Dyadic) : ∃ v, stageValue p poly stage a b = some v := by
  let x := if p.subtract poly stage then a.sub b else a.add b
  change ∃ v, castDyadic (p.precision poly stage) x = some v
  cases hc : p.precision poly stage with
  | none => exact ⟨x, rfl⟩
  | some cast =>
      rcases hp poly stage cast hc with ho | ho
      · rcases convert_wrap_total cast.format cast.quantization x with ⟨w, hw⟩
        exact ⟨wordValue w, by simp [castDyadic, ho, hw]⟩
      · rcases convert_saturate_total cast.format cast.quantization x with ⟨w, hw⟩
        exact ⟨wordValue w, by simp [castDyadic, ho, hw]⟩

/-- General non-error profile progress, including arbitrary Add/Sub histories
and intermediate fixed-point casts. -/
theorem evaluate_profile_ready (c : ActiveConfig) (p : Profile) (hp : TotalProfile p)
    (i : Inputs α) (start : Int) (h : InputReadyFrom i start)
    (node : Circuit) (t : Int) (ht : start + (circuitDepth node : Int) ≤ t) :
    ∃ v, evaluate c p i node t = some v := by
  induction node generalizing t with
  | x => exact xInput_ready c i start t h (by simpa [circuitDepth] using ht)
  | coefficient poly coefficient =>
      exact coefficientInput_ready i start t poly coefficient h (by simpa [circuitDepth] using ht)
  | delay latency input ih =>
      have hd : start + (circuitDepth input : Int) ≤ t - (latency : Int) := by
        simp only [circuitDepth, Int.natCast_add] at ht
        omega
      exact ih _ hd
  | multiply latency left right ihl ihr =>
      have h₁ := Nat.le_max_left (circuitDepth left) (circuitDepth right)
      have h₂ := Nat.le_max_right (circuitDepth left) (circuitDepth right)
      simp only [circuitDepth, Int.natCast_add] at ht
      rcases ihl (t - (latency : Int)) (by omega) with ⟨a, ha⟩
      rcases ihr (t - (latency : Int)) (by omega) with ⟨b, hb⟩
      exact ⟨a.mul b, by simp [evaluate, ha, hb, map₂]⟩
  | accumulate latency poly stage left right ihl ihr =>
      have h₁ := Nat.le_max_left (circuitDepth left) (circuitDepth right)
      have h₂ := Nat.le_max_right (circuitDepth left) (circuitDepth right)
      simp only [circuitDepth, Int.natCast_add] at ht
      rcases ihl (t - (latency : Int)) (by omega) with ⟨a, ha⟩
      rcases ihr (t - (latency : Int)) (by omega) with ⟨b, hb⟩
      rcases stageValue_total p hp poly stage a b with ⟨v, hv⟩
      exact ⟨v, by simp [evaluate, ha, hb, stageOption, hv]⟩

/-- Input-side availability alone gives unbounded production after fill. -/
theorem evaluate_ready (c : ActiveConfig) (i : Inputs α) (start : Int)
    (h : InputReadyFrom i start) (node : Circuit) (t : Int)
    (ht : start + (circuitDepth node : Int) ≤ t) :
    ∃ v, evaluate c fullAddition i node t = some v := by
  exact evaluate_profile_ready c fullAddition fullAddition_total i start h node t ht

/-- A required not-yet-arrived leaf makes the output absent, even for zero payloads. -/
theorem evaluate_empty (c : ActiveConfig) (p : Profile) (i : Inputs α) (start : Int)
    (h : InputEmptyBefore i start) (node : Circuit) (t : Int)
    (ht : t < start + (circuitDepth node : Int)) : evaluate c p i node t = none := by
  induction node generalizing t with
  | x =>
      have hz := h.1 t (by simpa [circuitDepth] using ht)
      simp [evaluate, xInput, xInputWord, hz]
  | coefficient poly coefficient =>
      have hz := h.2 poly coefficient t (by simpa [circuitDepth] using ht)
      simp [evaluate, coefficientInput, hz]
  | delay latency input ih =>
      apply ih
      simp only [circuitDepth, Int.natCast_add] at ht
      omega
  | multiply latency left right ihl ihr =>
      by_cases hm : circuitDepth left ≤ circuitDepth right
      · simp only [circuitDepth, Nat.max_eq_right hm, Int.natCast_add] at ht
        have hb := ihr (t - (latency : Int)) (by omega)
        simp [evaluate, hb, map₂]
      · have hm' : circuitDepth right ≤ circuitDepth left := by omega
        simp only [circuitDepth, Nat.max_eq_left hm', Int.natCast_add] at ht
        have ha := ihl (t - (latency : Int)) (by omega)
        simp [evaluate, ha, map₂]
  | accumulate latency poly stage left right ihl ihr =>
      by_cases hm : circuitDepth left ≤ circuitDepth right
      · simp only [circuitDepth, Nat.max_eq_right hm, Int.natCast_add] at ht
        have hb := ihr (t - (latency : Int)) (by omega)
        simp [evaluate, hb, stageOption]
      · have hm' : circuitDepth right ≤ circuitDepth left := by omega
        simp only [circuitDepth, Nat.max_eq_left hm', Int.natCast_add] at ht
        have ha := ihl (t - (latency : Int)) (by omega)
        simp [evaluate, ha, stageOption]

/-- Exact fill depth, obtained from every actual source-wired register path. -/
def valueFillLatency (c : ActiveConfig) (poly : Nat) : Nat :=
  circuitDepth (sumCircuit (activeDegree c) c.multLatency poly (activeDegree c)) +
    c.convLatency

theorem tap_depth (l k : Nat) : circuitDepth (tapCircuit l k) = k * l := by
  induction k with
  | zero => simp [tapCircuit, circuitDepth]
  | succ k ih => simp [tapCircuit, circuitDepth, ih, Nat.add_mul, Nat.add_comm]

theorem power_depth (degree latency k : Nat) :
    circuitDepth (powerCircuit degree latency k) = k * latency := by
  induction k with
  | zero => simp [powerCircuit, circuitDepth]
  | succ k ih => simp [powerCircuit, circuitDepth, tap_depth, ih, Nat.add_mul, Nat.add_comm]

theorem term_depth (degree latency poly n : Nat) :
    circuitDepth (termCircuit degree latency poly (n + 1)) = (n + 1) * latency := by
  cases n <;> simp [termCircuit, circuitDepth, power_depth, Nat.add_mul, Nat.add_comm]

theorem sum_depth (degree latency poly n : Nat) :
    circuitDepth (sumCircuit degree latency poly n) = (n + 1) * latency := by
  induction n with
  | zero => simp [sumCircuit, termCircuit, circuitDepth]
  | succ n ih =>
      change latency + max (circuitDepth (sumCircuit degree latency poly n))
        (circuitDepth (termCircuit degree latency poly (n + 1))) = (n + 1 + 1) * latency
      rw [ih, term_depth]
      simp [Nat.add_mul, Nat.add_comm]

theorem sum_depth_one (degree latency poly : Nat) :
    circuitDepth (sumCircuit degree latency poly 1) = 2 * latency :=
  sum_depth degree latency poly 1

theorem value_fill_formula (c : ActiveConfig) (poly : Nat) :
    valueFillLatency c poly = (activeDegree c + 1) * c.multLatency + c.convLatency := by
  rw [valueFillLatency, sum_depth]

theorem value_empty_before_fill (c : ActiveConfig) (p : Profile) (i : Inputs α)
    (start : Int) (h : InputEmptyBefore i start) (poly : Nat) (t : Int)
    (ht : t < start + (valueFillLatency c poly : Int)) :
    executeValue c p i poly t = none := by
  have he := evaluate_empty c p i start h
    (sumCircuit (activeDegree c) c.multLatency poly (activeDegree c))
    (t - (c.convLatency : Int)) (by
      simp only [valueFillLatency, Int.natCast_add] at ht
      omega)
  simp [executeValue, convertOutput, he]

theorem value_ready_after_fill (c : ActiveConfig) (i : Inputs α)
    (start : Int) (h : InputReadyFrom i start)
    (ho : c.overflow = .wrap ∨ c.overflow = .saturate) (poly : Nat) (t : Int)
    (ht : start + (valueFillLatency c poly : Int) ≤ t) :
    ∃ w, executeValue c fullAddition i poly t = some w := by
  have he := evaluate_ready c i start h
    (sumCircuit (activeDegree c) c.multLatency poly (activeDegree c))
    (t - (c.convLatency : Int)) (by
      simp only [valueFillLatency, Int.natCast_add] at ht
      omega)
  rcases he with ⟨v, hv⟩
  rcases ho with ho | ho
  · rcases convert_wrap_total (outputFormat c fullAddition poly) c.quantization v with ⟨w, hw⟩
    exact ⟨w, by simp [executeValue, convertOutput, hv, ho, hw]⟩
  · rcases convert_saturate_total (outputFormat c fullAddition poly) c.quantization v with ⟨w, hw⟩
    exact ⟨w, by simp [executeValue, convertOutput, hv, ho, hw]⟩

/-- Exact startup presence and useful unbounded progress, including degree zero
under input-side supply and total conversion. -/
theorem value_presence_iff (c : ActiveConfig) (i : Inputs α) (start : Int)
    (hready : InputReadyFrom i start) (hempty : InputEmptyBefore i start)
    (ho : c.overflow = .wrap ∨ c.overflow = .saturate) (poly : Nat) (t : Int) :
    (∃ w, executeValue c fullAddition i poly t = some w) ↔
      start + (valueFillLatency c poly : Int) ≤ t := by
  constructor
  · rintro ⟨w, hw⟩
    by_cases hn : start + (valueFillLatency c poly : Int) ≤ t
    · exact hn
    · have he := value_empty_before_fill c fullAddition i start hempty poly t (by omega)
      rw [he] at hw
      contradiction
  · exact value_ready_after_fill c i start hready ho poly t

theorem value_profile_ready_after_fill (c : ActiveConfig) (p : Profile)
    (hp : TotalProfile p) (i : Inputs α) (start : Int) (h : InputReadyFrom i start)
    (ho : c.overflow = .wrap ∨ c.overflow = .saturate) (poly : Nat) (t : Int)
    (ht : start + (valueFillLatency c poly : Int) ≤ t) :
    ∃ w, executeValue c p i poly t = some w := by
  rcases evaluate_profile_ready c p hp i start h
    (sumCircuit (activeDegree c) c.multLatency poly (activeDegree c))
    (t - (c.convLatency : Int)) (by
      simp only [valueFillLatency, Int.natCast_add] at ht
      omega) with ⟨v, hv⟩
  rcases ho with ho | ho
  · rcases convert_wrap_total (outputFormat c p poly) c.quantization v with ⟨w, hw⟩
    exact ⟨w, by simp [executeValue, convertOutput, hv, ho, hw]⟩
  · rcases convert_saturate_total (outputFormat c p poly) c.quantization v with ⟨w, hw⟩
    exact ⟨w, by simp [executeValue, convertOutput, hv, ho, hw]⟩

/-- Arbitrary Add/Sub and non-error cast profiles have the same exact fill
condition; all scalar widths, binary points and signedness remain quantified. -/
theorem value_profile_presence_iff (c : ActiveConfig) (p : Profile)
    (hp : TotalProfile p) (i : Inputs α) (start : Int)
    (hready : InputReadyFrom i start) (hempty : InputEmptyBefore i start)
    (ho : c.overflow = .wrap ∨ c.overflow = .saturate) (poly : Nat) (t : Int) :
    (∃ w, executeValue c p i poly t = some w) ↔
      start + (valueFillLatency c poly : Int) ≤ t := by
  constructor
  · rintro ⟨w, hw⟩
    by_cases ht : start + (valueFillLatency c poly : Int) ≤ t
    · exact ht
    · have he := value_empty_before_fill c p i start hempty poly t (by omega)
      rw [he] at hw
      contradiction
  · exact value_profile_ready_after_fill c p hp i start hready ho poly t

/-- The unique coefficient event associated with an output clock. -/
def coefficientEvent (c : ActiveConfig) (outputClock : Int) : Int :=
  outputClock - (valueLatency c : Int)

def outputClock (c : ActiveConfig) (inputEvent : Int) : Int :=
  inputEvent + (valueLatency c : Int)

theorem coefficient_event_identity (c : ActiveConfig) (e : Int) :
    coefficientEvent c (outputClock c e) = e := by simp [coefficientEvent, outputClock]

theorem output_event_injective (c : ActiveConfig) (e f : Int) :
    outputClock c e = outputClock c f ↔ e = f := by
  simp [outputClock]

theorem output_event_order (c : ActiveConfig) (e f : Int) (h : e < f) :
    outputClock c e < outputClock c f := by
  unfold outputClock
  omega

/-- Every serviced coefficient event after fill is delivered at its exact clock. -/
theorem serviced_event_delivery (c : ActiveConfig) (i : Inputs α) (start : Int)
    (hready : InputReadyFrom i start)
    (ho : c.overflow = .wrap ∨ c.overflow = .saturate) (poly : Nat) (e : Int)
    (he : start + (valueFillLatency c poly : Int) ≤ outputClock c e) :
    ∃ w, executeValue c fullAddition i poly (outputClock c e) = some w :=
  value_ready_after_fill c i start hready ho poly (outputClock c e) he

theorem misc_event_delivery (c : ActiveConfig) (p : Profile) (i : Inputs α)
    (e : Int) : (executeActive c p i (e + (sidebandLatency c : Int))).misc = i.misc e := by
  simp [executeActive]

/-- Trace clock origins directly through generated wires, ignoring values.
This detects a mistimed tap even if x is constant or absent. -/
def xOrigins : Circuit → Int → List Int
  | .x, t => [t]
  | .coefficient _ _, _ => []
  | .delay l a, t => xOrigins a (t - l)
  | .multiply l a b, t => xOrigins a (t - l) ++ xOrigins b (t - l)
  | .accumulate l _ _ a b, t => xOrigins a (t - l) ++ xOrigins b (t - l)

def powerEvents (degree latency k : Nat) (e : Int) : List Int :=
  xOrigins (powerCircuit degree latency k) (e + (k * latency : Nat))

theorem tap_origins (l k : Nat) (t : Int) :
    xOrigins (tapCircuit l k) t = [t - (k * l : Nat)] := by
  induction k generalizing t with
  | zero => simp [tapCircuit, xOrigins]
  | succ k ih =>
    simp only [tapCircuit, xOrigins, ih, Nat.add_mul, Nat.one_mul, Int.natCast_add]
    congr 1
    omega

theorem power_events_aligned (degree latency k : Nat) (e : Int) :
    powerEvents degree latency k e = List.replicate (k + 1) e := by
  unfold powerEvents
  induction k with
  | zero => simp [powerCircuit, xOrigins]
  | succ k ih =>
    have ht : e + ((k + 1) * latency : Nat) - (latency : Int) = e + (k * latency : Nat) := by
      simp only [Nat.add_mul, Nat.one_mul, Int.natCast_add]
      omega
    rw [powerCircuit, xOrigins, ht, ih, tap_origins, Int.add_sub_cancel]
    rfl

theorem power_event_count (degree latency k : Nat) (e : Int) :
    (powerEvents degree latency k e).length = k + 1 := by
  simp [power_events_aligned]

def factorProduct (x : Trace Dyadic) : List Int → Option Dyadic
  | [] => some (Dyadic.ofInt 1)
  | event :: events => map₂ Dyadic.mul (x event) (factorProduct x events)

theorem powerSpec_factor_product (degree latency k : Nat) (x : Trace Dyadic) (e : Int) :
    powerSpec degree latency x k e = factorProduct x (powerEvents degree latency k e) := by
  rw [power_events_aligned]
  induction k with
  | zero =>
      change x e = map₂ Dyadic.mul (x e) (some (Dyadic.ofInt 1))
      cases x e <;> simp [map₂]
  | succ k ih => rw [powerSpec, ih]; rfl

theorem intermediate_power_factor_contract (degree latency k : Nat) (x : Trace Dyadic)
    (e : Int) :
    powerSpec degree latency x k e = factorProduct x (List.replicate (k + 1) e) := by
  rw [powerSpec_factor_product, power_events_aligned]

theorem final_power_factor_contract (degree latency : Nat) (x : Trace Dyadic)
    (e : Int) (hd : 1 ≤ degree) :
    powerSpec degree latency x (degree - 1) e = factorProduct x (List.replicate degree e) := by
  rw [intermediate_power_factor_contract, Nat.sub_add_cancel hd]

theorem powerSpec_event_identity (degree latency k : Nat) (x y : Trace Dyadic) (e : Int)
    (h : x e = y e) : powerSpec degree latency x k e = powerSpec degree latency y k e := by
  induction k with
  | zero => exact h
  | succ k ih => rw [powerSpec, powerSpec, h, ih]

def ordinaryPower (x : Trace Dyadic) : Nat → Int → Option Dyadic
  | 0, e => x e
  | k + 1, e => map₂ Dyadic.mul (x e) (ordinaryPower x k e)

def ordinarySum (p : Profile) (poly : Nat) (x : Trace Dyadic)
    (coefficient : Nat → Trace Dyadic) : Nat → Int → Option Dyadic
  | 0, e => coefficient 0 e
  | k + 1, e => stageOption p poly (k + 1)
      (ordinarySum p poly x coefficient k e)
      (map₂ Dyadic.mul (coefficient (k + 1) e) (ordinaryPower x k e))

theorem aligned_power (degree latency k : Nat) (x : Trace Dyadic) (e : Int) :
    powerSpec degree latency x k e = ordinaryPower x k e := by
  induction k with
  | zero => rfl
  | succ k ih => rw [powerSpec, ordinaryPower, ih]

theorem aligned_sum (degree latency n : Nat) (p : Profile) (poly : Nat)
    (x : Trace Dyadic) (coefficient : Nat → Trace Dyadic) (e : Int) :
    sumSpec degree latency p poly x coefficient n e = ordinarySum p poly x coefficient n e := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumSpec, ordinarySum, termSpec, aligned_power, ih]

/-- The reference has no tap, register, port map, or delayed event lookup.
It reads one column of the history and applies the resolved stage operations. -/
def eventValue (c : ActiveConfig) (p : Profile) (i : Inputs α)
    (poly n : Nat) (e : Int) : Option Word :=
  (ordinarySum p poly
    (fun t => ((i.x t).bind fun w =>
      convert ⟨c.bitsIn + 1, true, c.binPtIn⟩ .truncate .wrap (wordValue w)).map wordValue)
    (fun j t => (i.coefficient poly j t).map wordValue) n e).bind
    (convert ⟨c.bitsOut, p.outputSigned poly, c.binPtOut⟩ c.quantization c.overflow)

theorem aligned_value (c : ActiveConfig) (p : Profile) (i : Inputs α)
    (poly : Nat) (e : Int) :
    executeValue c p i poly (e + ((activeDegree c + 1) * c.multLatency + c.convLatency : Nat)) =
      eventValue c p i poly (activeDegree c) e := by
  rw [executeValue_contract, publicValueSpec, valueLatency, Int.add_sub_cancel, aligned_sum]
  rfl

/-- End-to-end observation, including sidebands and every output in port order. -/
theorem aligned_polynomial (c : ActiveConfig) (p : Profile) (i : Inputs α) (e : Int) :
    execute (.active c) p i (e + ((activeDegree c + 1) * c.multLatency + c.convLatency : Nat)) =
      ⟨i.misc e, (i.x e).bind (fun w =>
          convert ⟨c.bitsIn + 1, true, c.binPtIn⟩ .truncate .wrap (wordValue w)),
        (List.range c.nPolys).map (fun j => eventValue c p i j (activeDegree c) e)⟩ := by
  simp only [execute, executeActive, xWordCircuit_semantics, same_event_latency, valueLatency,
    Int.add_sub_cancel, aligned_value]
  rfl

theorem aligned_startup (c : ActiveConfig) (p : Profile) (hp : TotalProfile p)
    (i : Inputs α) (start : Int) (hready : InputReadyFrom i start)
    (hempty : InputEmptyBefore i start) (ho : c.overflow = .wrap ∨ c.overflow = .saturate)
    (poly : Nat) (e : Int) :
    (∃ w, executeValue c p i poly (e + (sidebandLatency c : Int)) = some w) ↔ start ≤ e := by
  rw [value_profile_presence_iff c p hp i start hready hempty ho, value_fill_formula,
    same_event_latency, valueLatency]
  omega

/-- Scalar reference for full precision addition, with no trace or clock
arguments. Missing x does not suppress the constant term. -/
def monomialPower (x : Option Dyadic) : Nat → Option Dyadic
  | 0 => x
  | k + 1 => x.bind fun v => (monomialPower x k).map v.mul

def fullPolynomial (a : Nat → Option Dyadic) (x : Option Dyadic) : Nat → Option Dyadic
  | 0 => a 0
  | k + 1 => do
    let prev ← fullPolynomial a x k
    let coeff ← a (k+1)
    let power ← monomialPower x k
    return prev.add (coeff.mul power)

theorem scalar_polynomial (a : Nat → Trace Dyadic) (x : Trace Dyadic)
    (poly n : Nat) (e : Int) :
    ordinarySum fullAddition poly x a n e = fullPolynomial (fun j => a j e) (x e) n := by
  have hp (k : Nat) : ordinaryPower x k e = monomialPower (x e) k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [ordinaryPower, ih]; rfl
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ordinarySum, ih, hp, fullPolynomial]
    cases fullPolynomial (fun j => a j e) (x e) n <;>
      cases a (n+1) e <;> cases monomialPower (x e) n <;> rfl

theorem full_polynomial_delivery (c : ActiveConfig) (i : Inputs α)
    (poly n : Nat) (hd : activeDegree c = n) (e : Int) :
    executeValue c fullAddition i poly (e + ((n+1)*c.multLatency + c.convLatency : Nat)) =
      (fullPolynomial (fun j => (i.coefficient poly j e).map wordValue) (xInput c i e) n).bind
        (convert ⟨c.bitsOut, true, c.binPtOut⟩ c.quantization c.overflow) := by
  subst n
  rw [aligned_value, eventValue, scalar_polynomial]
  rfl

/-- Specializations expose the actual term order on the generated result. -/
theorem constant_delivery (c : ActiveConfig) (i : Inputs α) (poly : Nat)
    (hd : activeDegree c = 0) (e : Int) :
    executeValue c fullAddition i poly (e + (c.multLatency + c.convLatency : Nat)) =
      (coefficientInput i poly 0 e).bind
        (convert ⟨c.bitsOut, true, c.binPtOut⟩ c.quantization c.overflow) := by
  simpa only [Nat.zero_add, Nat.one_mul, fullPolynomial, coefficientInput] using full_polynomial_delivery c i poly 0 hd e

theorem linear_delivery (c : ActiveConfig) (i : Inputs α) (poly : Nat)
    (hd : activeDegree c = 1) (e : Int) (x a0 a1 : Dyadic) (hx : xInput c i e = some x)
    (h0 : coefficientInput i poly 0 e = some a0)
    (h1 : coefficientInput i poly 1 e = some a1) :
    executeValue c fullAddition i poly (e + (2*c.multLatency + c.convLatency : Nat)) =
      convert ⟨c.bitsOut, true, c.binPtOut⟩ c.quantization c.overflow
        (a0.add (a1.mul x)) := by
  rw [full_polynomial_delivery c i poly 1 hd e, hx]
  change (fullPolynomial (fun j => coefficientInput i poly j e) (some x) 1).bind _ = _
  simp only [fullPolynomial, monomialPower, h0, h1]
  rfl

theorem quadratic_delivery (c : ActiveConfig) (i : Inputs α) (poly : Nat)
    (hd : activeDegree c = 2) (e : Int) (x a0 a1 a2 : Dyadic) (hx : xInput c i e = some x)
    (h0 : coefficientInput i poly 0 e = some a0)
    (h1 : coefficientInput i poly 1 e = some a1)
    (h2 : coefficientInput i poly 2 e = some a2) :
    executeValue c fullAddition i poly (e + (3*c.multLatency + c.convLatency : Nat)) =
      convert ⟨c.bitsOut, true, c.binPtOut⟩ c.quantization c.overflow
        ((a0.add (a1.mul x)).add (a2.mul (x.mul x))) := by
  rw [full_polynomial_delivery c i poly 2 hd e, hx]
  change (fullPolynomial (fun j => coefficientInput i poly j e) (some x) 2).bind _ = _
  simp only [fullPolynomial, monomialPower, h0, h1, h2]
  rfl

theorem cubic_delivery (c : ActiveConfig) (i : Inputs α) (poly : Nat)
    (hd : activeDegree c = 3) (e : Int) (x a0 a1 a2 a3 : Dyadic) (hx : xInput c i e = some x)
    (h0 : coefficientInput i poly 0 e = some a0)
    (h1 : coefficientInput i poly 1 e = some a1)
    (h2 : coefficientInput i poly 2 e = some a2)
    (h3 : coefficientInput i poly 3 e = some a3) :
    executeValue c fullAddition i poly (e + (4*c.multLatency + c.convLatency : Nat)) =
      convert ⟨c.bitsOut, true, c.binPtOut⟩ c.quantization c.overflow
        (((a0.add (a1.mul x)).add (a2.mul (x.mul x))).add (a3.mul (x.mul (x.mul x)))) := by
  rw [full_polynomial_delivery c i poly 3 hd e, hx]
  change (fullPolynomial (fun j => coefficientInput i poly j e) (some x) 3).bind _ = _
  simp only [fullPolynomial, monomialPower, h0, h1, h2, h3]
  rfl

theorem degree_zero_contract (latency : Nat) (p : Profile) (poly : Nat)
    (x : Trace Dyadic) (coefficient : Nat → Trace Dyadic) (e : Int) :
    sumSpec 0 latency p poly x coefficient 0 e = coefficient 0 e := rfl

theorem degree_one_contract (latency : Nat) (p : Profile) (poly : Nat)
    (x : Trace Dyadic) (coefficient : Nat → Trace Dyadic) (e : Int) :
    sumSpec 1 latency p poly x coefficient 1 e =
      stageOption p poly 1 (coefficient 0 e)
        (map₂ Dyadic.mul (coefficient 1 e) (x e)) := rfl

theorem degree_two_contract (latency : Nat) (p : Profile) (poly : Nat)
    (x : Trace Dyadic) (coefficient : Nat → Trace Dyadic) (e : Int) :
    sumSpec 2 latency p poly x coefficient 2 e =
      stageOption p poly 2
        (stageOption p poly 1 (coefficient 0 e)
          (map₂ Dyadic.mul (coefficient 1 e) (x e)))
        (map₂ Dyadic.mul (coefficient 2 e) (map₂ Dyadic.mul (x e) (x e))) := by
  simp [sumSpec, termSpec, powerSpec]

/-- Explicit all-size productive configuration; numerical modes remain quantified. -/
def productiveConfig (countPred degree latency conversionLatency : Nat)
    (q : Quantization) (o : Overflow) : ActiveConfig :=
  { nPolys := countPred + 1, degree := degree,
    multLatency := latency, convLatency := conversionLatency,
    bitsIn := 8, binPtIn := 0, bitsOut := 16, binPtOut := 0,
    quantization := q, overflow := o,
    nPolys_pos := by omega, bitsOut_pos := by decide,
    degree_nonnegative := by omega }

def integerWord (n : Int) : Word := encode ⟨16, true, 0⟩ n

/-- A nonzero witness for every size, degree, and latency; no output premise. -/
def constantWitnessInputs : Inputs Int :=
  { misc := fun t => some t,
    x := fun _ => some (integerWord 1),
    coefficient := fun _ n _ => some (integerWord (if n = 0 then 1 else 0)) }

theorem integer_word_one : wordValue (integerWord 1) = Dyadic.ofInt 1 := by decide

theorem integer_word_zero : wordValue (integerWord 0) = Dyadic.ofInt 0 := by decide

theorem witness_x_input (countPred degree latency conversionLatency : Nat)
    (q : Quantization) (o : Overflow) (t : Int) :
    xInput (productiveConfig countPred degree latency conversionLatency q o)
      constantWitnessInputs t = some (Dyadic.ofInt 1) := by
  change (convert ⟨9, true, 0⟩ .truncate .wrap (wordValue (integerWord 1))).map wordValue =
    some (Dyadic.ofInt 1)
  decide

theorem witness_coefficient_zero (poly : Nat) (t : Int) :
    coefficientInput constantWitnessInputs poly 0 t = some (Dyadic.ofInt 1) := by
  simp [coefficientInput, constantWitnessInputs, integer_word_one]

theorem witness_coefficient_succ (poly n : Nat) (t : Int) :
    coefficientInput constantWitnessInputs poly (n + 1) t = some (Dyadic.ofInt 0) := by
  simp [coefficientInput, constantWitnessInputs, integer_word_zero]

theorem constant_power_one (degree latency k : Nat) (e : Int) :
    powerSpec degree latency (fun _ => some (Dyadic.ofInt 1)) k e =
      some (Dyadic.ofInt 1) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [powerSpec, ih, map₂]

theorem constant_sum_one (degree latency poly n : Nat) (e : Int) :
    sumSpec degree latency fullAddition poly (fun _ => some (Dyadic.ofInt 1))
      (coefficientInput constantWitnessInputs poly) n e = some (Dyadic.ofInt 1) := by
  induction n with
  | zero => exact witness_coefficient_zero poly e
  | succ n ih =>
      simp [sumSpec, termSpec, ih, witness_coefficient_succ, constant_power_one,
        map₂, fullAddition_stage]

theorem convert_one_all_modes (q : Quantization) (o : Overflow) :
    convert ⟨16, true, 0⟩ q o (Dyadic.ofInt 1) = some (integerWord 1) := by
  cases q <;> cases o <;> decide

/-- Legal nonzero production for every positive size, every nonnegative degree,
every latency pair, all three rounding choices and all three overflow choices. -/
theorem all_size_productive_witness (countPred degree latency conversionLatency : Nat)
    (q : Quantization) (o : Overflow) (poly : Nat) (t : Int) :
    executeValue (productiveConfig countPred degree latency conversionLatency q o)
      fullAddition constantWitnessInputs poly t = some (integerWord 1) := by
  rw [executeValue_contract]
  have hx : xInput (productiveConfig countPred degree latency conversionLatency q o)
      constantWitnessInputs = fun _ => some (Dyadic.ofInt 1) := by
    funext s
    exact witness_x_input countPred degree latency conversionLatency q o s
  simp only [publicValueSpec, hx, constant_sum_one, convertOutput, Option.bind_some]
  exact convert_one_all_modes q o

/-- Changing x input starting at event zero. -/
def rampInputs (nonzeroCoefficient : Nat) : Inputs Int :=
  { misc := fun t => if 0 ≤ t then some t else none,
    x := fun t => if 0 ≤ t then some (integerWord (t + 1)) else none,
    coefficient := fun _ n t => if 0 ≤ t then
      some (integerWord (if n = nonzeroCoefficient then 1 else 0)) else none }

def cubicConfig : ActiveConfig := productiveConfig 0 3 1 0 .truncate .wrap

theorem cubic_ramp_alignment :
    (executeValue cubicConfig fullAddition (rampInputs 3) 0 5).map decode = some 8 ∧
    (executeValue cubicConfig fullAddition (rampInputs 2) 0 5).map decode = some 4 ∧
    powerEvents 3 1 2 1 = [1, 1, 1] := by decide

theorem cubic_startup_alignment :
    (executeActive cubicConfig fullAddition (rampInputs 3) 4).misc = some 0 ∧
    (executeValue cubicConfig fullAddition (rampInputs 3) 0 4).map decode = some 1 ∧
    valueLatency cubicConfig = 4 ∧ valueFillLatency cubicConfig 0 = 4 := by decide

/-- Finite-start zero inputs; the source has real input-side service after zero. -/
def zeroInputs : Inputs Int :=
  { misc := fun t => if 0 ≤ t then some t else none,
    x := fun t => if 0 ≤ t then some (integerWord 0) else none,
    coefficient := fun _ _ t => if 0 ≤ t then some (integerWord 0) else none }

theorem zero_xInput (c : ActiveConfig) (t : Int) (ht : 0 ≤ t) :
    xInput c zeroInputs t = some ⟨0, c.binPtIn⟩ := by
  have hz : (wordValue (integerWord 0)).numerator = 0 := by rw [integer_word_zero]; rfl
  simp only [xInput, xInputWord, zeroInputs, ite_eq_left ht, Option.bind_some]
  rw [convert_zero (xFormat c) .truncate .wrap _ hz]
  simp [encode_zero_value, xFormat]

theorem zero_coefficientInput (poly coefficient : Nat) (t : Int) (ht : 0 ≤ t) :
    coefficientInput zeroInputs poly coefficient t = some (Dyadic.ofInt 0) := by
  simp [coefficientInput, zeroInputs, ht, integer_word_zero]

/-- Every resolved stage preserves zero, even with arbitrary Error-mode casts. -/
theorem stageValue_zero (p : Profile) (poly stage : Nat) (a b : Dyadic)
    (ha : a.numerator = 0) (hb : b.numerator = 0) :
    ∃ v, stageValue p poly stage a b = some v ∧ v.numerator = 0 := by
  let x := if p.subtract poly stage then a.sub b else a.add b
  have hz : x.numerator = 0 := by
    dsimp only [x]
    split <;> simp [Dyadic.sub, Dyadic.add, liftNumerator, ha, hb]
  change ∃ v, castDyadic (p.precision poly stage) x = some v ∧ v.numerator = 0
  cases hc : p.precision poly stage with
  | none => exact ⟨x, rfl, hz⟩
  | some cast =>
      refine ⟨⟨0, cast.format.binPt⟩, ?_, rfl⟩
      simp [castDyadic, convert_zero cast.format cast.quantization cast.overflow x hz,
        encode_zero_value]

/-- A zero-numerator invariant for every node, with arbitrary profiles and
formats; no assumption says that the child already satisfies its contract. -/
theorem evaluate_zero (c : ActiveConfig) (p : Profile) (node : Circuit) (t : Int)
    (ht : (circuitDepth node : Int) ≤ t) :
    ∃ v, evaluate c p zeroInputs node t = some v ∧ v.numerator = 0 := by
  induction node generalizing t with
  | x =>
      refine ⟨⟨0, c.binPtIn⟩, ?_, rfl⟩
      exact zero_xInput c t (by simpa [circuitDepth] using ht)
  | coefficient poly coefficient =>
      refine ⟨Dyadic.ofInt 0, ?_, rfl⟩
      exact zero_coefficientInput poly coefficient t (by simpa [circuitDepth] using ht)
  | delay latency input ih =>
      have hd : (circuitDepth input : Int) ≤ t - (latency : Int) := by
        simp only [circuitDepth, Int.natCast_add] at ht
        omega
      exact ih _ hd
  | multiply latency left right ihl ihr =>
      have h₁ := Nat.le_max_left (circuitDepth left) (circuitDepth right)
      have h₂ := Nat.le_max_right (circuitDepth left) (circuitDepth right)
      simp only [circuitDepth, Int.natCast_add] at ht
      rcases ihl (t - (latency : Int)) (by omega) with ⟨a, ha, hza⟩
      rcases ihr (t - (latency : Int)) (by omega) with ⟨b, hb, hzb⟩
      exact ⟨a.mul b, by simp [evaluate, ha, hb, map₂], by simp [Dyadic.mul, hza]⟩
  | accumulate latency poly stage left right ihl ihr =>
      have h₁ := Nat.le_max_left (circuitDepth left) (circuitDepth right)
      have h₂ := Nat.le_max_right (circuitDepth left) (circuitDepth right)
      simp only [circuitDepth, Int.natCast_add] at ht
      rcases ihl (t - (latency : Int)) (by omega) with ⟨a, ha, hza⟩
      rcases ihr (t - (latency : Int)) (by omega) with ⟨b, hb, hzb⟩
      rcases stageValue_zero p poly stage a b hza hzb with ⟨v, hv, hz⟩
      exact ⟨v, by simp [evaluate, ha, hb, stageOption, hv], hz⟩

/-- Productive witness for EVERY accepted configuration and EVERY resolved
profile, including all signed degrees, widths, binary points, Add/Sub choices,
intermediate casts, output signedness, and all Error modes. -/
theorem generic_zero_productive_witness (c : ActiveConfig) (p : Profile)
    (poly : Nat) (t : Int) (ht : (valueFillLatency c poly : Int) ≤ t) :
    executeValue c p zeroInputs poly t = some (encode (outputFormat c p poly) 0) := by
  rcases evaluate_zero c p
    (sumCircuit (activeDegree c) c.multLatency poly (activeDegree c))
    (t - (c.convLatency : Int)) (by
      simp only [valueFillLatency, Int.natCast_add] at ht
      omega) with ⟨v, hv, hz⟩
  simp only [executeValue, hv, convertOutput, Option.bind_some]
  exact convert_zero (outputFormat c p poly) c.quantization c.overflow v hz

end Casper.Polynomial
