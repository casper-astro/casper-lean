import CasperLean.Blocks.PolynomialProperties

/-!
# Finite-word implementation of the polynomial circuit

Every internal node carries a complete finite word. Full multiplication uses
the sum of operand widths. Full Add/Sub uses the proved conservative signed
format `fullAddSubFormat`; it is canonical model metadata, not a claim about
an unset vendor result-width rule. Optional explicit stage casts retain their
resolved format. Both arithmetic operations are proved exact on positive
input widths, without a headroom or desired-output assumption.

The numeric bridge covers every source circuit, every operation/precision
profile, every output signedness choice, and arbitrary well-formed input
histories. Static inherited input formats are represented separately when
stating metadata propagation. The external MATLAB/vendor correspondence
boundary remains separate from these complete Lean finite-word semantics.
-/

namespace Casper.Polynomial

/-- A finite input word has a positive width and canonical low bits. -/
def WordWellFormed (w : Word) : Prop :=
  0 < w.format.width ∧ w.raw < 2 ^ w.format.width

/-- Input-side legality only; no pipeline, headroom or output property occurs. -/
def WellTypedInputs (i : Inputs α) : Prop :=
  (∀ t w, i.x t = some w → WordWellFormed w) ∧
  (∀ poly coefficient t w, i.coefficient poly coefficient t = some w → WordWellFormed w)

theorem convert_word_wellFormed (f : Format) (q : Quantization) (o : Overflow)
    (x : Dyadic) (w : Word) (hf : 0 < f.width)
    (h : convert f q o x = some w) : WordWellFormed w := by
  have hformat := convert_output_format f q o x w h
  have hraw := convert_output_width f q o x w h
  unfold WordWellFormed
  rw [hformat]
  exact ⟨hf, hraw⟩

theorem mulWord_wellFormed (a b : Word)
    (ha : WordWellFormed a) (hb : WordWellFormed b) :
    WordWellFormed (mulWord a b) := by
  unfold WordWellFormed
  rw [mulWord_format]
  exact ⟨fullProductFormat_positive a.format b.format ha.1 hb.1, mulWord_width a b⟩

theorem fullAddSubWord_wellFormed (subtract : Bool) (a b : Word) :
    WordWellFormed (fullAddSubWord subtract a b) := by
  unfold WordWellFormed
  rw [fullAddSubWord_format]
  exact ⟨fullAddSubFormat_positive a.format b.format, fullAddSubWord_width subtract a b⟩

def castWord (cast : Option Cast) (w : Word) : Option Word :=
  match cast with
  | none => some w
  | some c => convert c.format c.quantization c.overflow (wordValue w)

def stageWord (p : Profile) (poly stage : Nat) (a b : Word) : Option Word :=
  castWord (p.precision poly stage) (fullAddSubWord (p.subtract poly stage) a b)

def stageWordOption (p : Profile) (poly stage : Nat)
    (a b : Option Word) : Option Word :=
  a.bind fun x => b.bind fun y => stageWord p poly stage x y

theorem castWord_value (cast : Option Cast) (w : Word) :
    (castWord cast w).map wordValue = castDyadic cast (wordValue w) := by
  cases cast <;> rfl

theorem stageWord_value (p : Profile) (poly stage : Nat) (a b : Word)
    (ha : 0 < a.format.width) (hb : 0 < b.format.width) :
    (stageWord p poly stage a b).map wordValue =
      stageValue p poly stage (wordValue a) (wordValue b) := by
  simp only [stageWord, castWord_value, fullAddSubWord_exact _ _ _ ha hb, stageValue]

theorem castWord_wellFormed (cast : Option Cast) (a w : Word)
    (ha : WordWellFormed a) (h : castWord cast a = some w) : WordWellFormed w := by
  cases cast with
  | none =>
      simp only [castWord, Option.some.injEq] at h
      subst w
      exact ha
  | some c =>
      exact convert_word_wellFormed c.format c.quantization c.overflow
        (wordValue a) w c.width_pos h

theorem stageWord_wellFormed (p : Profile) (poly stage : Nat) (a b w : Word)
    (h : stageWord p poly stage a b = some w) : WordWellFormed w :=
  castWord_wellFormed (p.precision poly stage) _ w
    (fullAddSubWord_wellFormed (p.subtract poly stage) a b) h

/-- The same generated circuit, with actual finite words at every node. -/
def evaluateWord (c : ActiveConfig) (p : Profile) (i : Inputs α) :
    Circuit → Int → Option Word
  | .x, t => xInputWord c i t
  | .coefficient poly coefficient, t => i.coefficient poly coefficient t
  | .delay latency input, t => evaluateWord c p i input (t - (latency : Int))
  | .multiply latency left right, t =>
    map₂ mulWord (evaluateWord c p i left (t - (latency : Int)))
      (evaluateWord c p i right (t - (latency : Int)))
  | .accumulate latency poly stage left right, t =>
    stageWordOption p poly stage (evaluateWord c p i left (t - (latency : Int)))
      (evaluateWord c p i right (t - (latency : Int)))

/-- Positive widths and canonical low bits propagate through every internal node. -/
theorem evaluateWord_wellFormed (c : ActiveConfig) (p : Profile) (i : Inputs α)
    (h : WellTypedInputs i) (node : Circuit) (t : Int) (w : Word)
    (hw : evaluateWord c p i node t = some w) : WordWellFormed w := by
  induction node generalizing t w with
  | x =>
      simp only [evaluateWord, xInputWord] at hw
      cases hx : i.x t with
      | none => simp [hx] at hw
      | some a =>
          simp only [hx, Option.bind_some] at hw
          exact convert_word_wellFormed (xFormat c) .truncate .wrap (wordValue a) w
            (by simp [xFormat, xWidth]) hw
  | coefficient poly coefficient => exact h.2 poly coefficient t w hw
  | delay latency input ih => exact ih _ w hw
  | multiply latency left right ihl ihr =>
      simp only [evaluateWord] at hw
      cases hl : evaluateWord c p i left (t - (latency : Int)) with
      | none => simp [hl, map₂] at hw
      | some a =>
          cases hr : evaluateWord c p i right (t - (latency : Int)) with
          | none => simp [hr, map₂] at hw
          | some b =>
              simp only [hl, hr, map₂, Option.bind_some, Option.map_some,
                Option.some.injEq] at hw
              subst w
              exact mulWord_wellFormed a b (ihl _ a hl) (ihr _ b hr)
  | accumulate latency poly stage left right ihl ihr =>
      simp only [evaluateWord] at hw
      cases hl : evaluateWord c p i left (t - (latency : Int)) with
      | none => simp [hl, stageWordOption] at hw
      | some a =>
          cases hr : evaluateWord c p i right (t - (latency : Int)) with
          | none => simp [hr, stageWordOption] at hw
          | some b =>
              simp only [hl, hr, stageWordOption, Option.bind_some] at hw
              exact stageWord_wellFormed p poly stage a b w hw

theorem typed_multiply_value (a b : Option Word)
    (ha : ∀ w, a = some w → WordWellFormed w)
    (hb : ∀ w, b = some w → WordWellFormed w) :
    (map₂ mulWord a b).map wordValue =
      map₂ Dyadic.mul (a.map wordValue) (b.map wordValue) := by
  cases a with
  | none => rfl
  | some a =>
      cases b with
      | none => rfl
      | some b =>
          exact congrArg some (mulWord_exact a b (ha a rfl).1 (hb b rfl).1)

theorem typed_stage_value (p : Profile) (poly stage : Nat) (a b : Option Word)
    (ha : ∀ w, a = some w → WordWellFormed w)
    (hb : ∀ w, b = some w → WordWellFormed w) :
    (stageWordOption p poly stage a b).map wordValue =
      stageOption p poly stage (a.map wordValue) (b.map wordValue) := by
  cases a with
  | none => rfl
  | some a =>
      cases b with
      | none => rfl
      | some b => exact stageWord_value p poly stage a b (ha a rfl).1 (hb b rfl).1

/-- No primitive correctness premise is assumed: exactness follows by induction
from the proved finite multiplication, full Add/Sub and conversion operations. -/
theorem evaluateWord_numeric_bridge (c : ActiveConfig) (p : Profile) (i : Inputs α)
    (h : WellTypedInputs i) (node : Circuit) (t : Int) :
    (evaluateWord c p i node t).map wordValue = evaluate c p i node t := by
  induction node generalizing t with
  | x => rfl
  | coefficient poly coefficient => rfl
  | delay latency input ih => exact ih _
  | multiply latency left right ihl ihr =>
      simp only [evaluateWord, evaluate]
      rw [typed_multiply_value _ _
        (fun w hw => evaluateWord_wellFormed c p i h left _ w hw)
        (fun w hw => evaluateWord_wellFormed c p i h right _ w hw)]
      rw [ihl, ihr]
  | accumulate latency poly stage left right ihl ihr =>
      simp only [evaluateWord, evaluate]
      rw [typed_stage_value p poly stage _ _
        (fun w hw => evaluateWord_wellFormed c p i h left _ w hw)
        (fun w hw => evaluateWord_wellFormed c p i h right _ w hw)]
      rw [ihl, ihr]

/-- Inherited static formats, including independently typed coefficient ports. -/
structure InputFormats where
  x : Format
  coefficient : Nat → Nat → Format
  x_pos : 0 < x.width
  coefficient_pos : ∀ poly index, 0 < (coefficient poly index).width

def InputsHaveFormats (i : Inputs α) (f : InputFormats) : Prop :=
  (∀ t w, i.x t = some w → w.format = f.x) ∧
  (∀ poly coefficient t w, i.coefficient poly coefficient t = some w →
    w.format = f.coefficient poly coefficient)

def stageFormat (p : Profile) (poly stage : Nat) (a b : Format) : Format :=
  match p.precision poly stage with
  | none => fullAddSubFormat a b
  | some c => c.format

def circuitFormat (c : ActiveConfig) (p : Profile) (f : InputFormats) : Circuit → Format
  | .x => xFormat c
  | .coefficient poly coefficient => f.coefficient poly coefficient
  | .delay _ input => circuitFormat c p f input
  | .multiply _ left right =>
    fullProductFormat (circuitFormat c p f left) (circuitFormat c p f right)
  | .accumulate _ poly stage left right =>
    stageFormat p poly stage (circuitFormat c p f left) (circuitFormat c p f right)

theorem stageWord_format (p : Profile) (poly stage : Nat) (a b w : Word)
    (h : stageWord p poly stage a b = some w) :
    w.format = stageFormat p poly stage a.format b.format := by
  cases hc : p.precision poly stage with
  | none =>
      simp only [stageWord, hc, castWord, Option.some.injEq] at h
      subst w
      simp only [stageFormat, hc, fullAddSubWord_format]
  | some cast =>
      simp only [stageWord, hc, castWord] at h
      simpa only [stageFormat, hc] using
        convert_output_format cast.format cast.quantization cast.overflow _ w h

/-- Metadata follows the generated wiring, including different signedness and
binary points at different coefficient and intermediate conversion ports. -/
theorem evaluateWord_format (c : ActiveConfig) (p : Profile) (i : Inputs α)
    (f : InputFormats) (h : InputsHaveFormats i f) (node : Circuit) (t : Int) (w : Word)
    (hw : evaluateWord c p i node t = some w) : w.format = circuitFormat c p f node := by
  induction node generalizing t w with
  | x =>
      simp only [evaluateWord, xInputWord] at hw
      cases hx : i.x t with
      | none => simp [hx] at hw
      | some a =>
          simp only [hx, Option.bind_some] at hw
          exact convert_output_format (xFormat c) .truncate .wrap (wordValue a) w hw
  | coefficient poly coefficient => exact h.2 poly coefficient t w hw
  | delay latency input ih => exact ih _ w hw
  | multiply latency left right ihl ihr =>
      simp only [evaluateWord] at hw
      cases hl : evaluateWord c p i left (t - (latency : Int)) with
      | none => simp [hl, map₂] at hw
      | some a =>
          cases hr : evaluateWord c p i right (t - (latency : Int)) with
          | none => simp [hr, map₂] at hw
          | some b =>
              simp only [hl, hr, map₂, Option.bind_some, Option.map_some,
                Option.some.injEq] at hw
              subst w
              simp only [mulWord_format, circuitFormat, ihl _ a hl, ihr _ b hr]
  | accumulate latency poly stage left right ihl ihr =>
      simp only [evaluateWord] at hw
      cases hl : evaluateWord c p i left (t - (latency : Int)) with
      | none => simp [hl, stageWordOption] at hw
      | some a =>
          cases hr : evaluateWord c p i right (t - (latency : Int)) with
          | none => simp [hr, stageWordOption] at hw
          | some b =>
              simp only [hl, hr, stageWordOption, Option.bind_some] at hw
              rw [stageWord_format p poly stage a b w hw]
              simp only [circuitFormat, ihl _ a hl, ihr _ b hr]

theorem circuitFormat_positive (c : ActiveConfig) (p : Profile)
    (f : InputFormats) (node : Circuit) : 0 < (circuitFormat c p f node).width := by
  induction node with
  | x => simp [circuitFormat, xFormat, xWidth]
  | coefficient poly coefficient => exact f.coefficient_pos poly coefficient
  | delay latency input ih => exact ih
  | multiply latency left right ihl ihr =>
      exact fullProductFormat_positive _ _ ihl ihr
  | accumulate latency poly stage left right ihl ihr =>
      simp only [circuitFormat, stageFormat]
      cases hc : p.precision poly stage with
      | none => exact fullAddSubFormat_positive _ _
      | some cast => exact cast.width_pos

/-- Interpret the emitted vendor labels, including rejection of unknown labels. -/
def vendorConvert (f : Format) (labels : String × String) (v : Dyadic) : Option Word := do
  let q ← if labels.1 = "Truncate" then some Quantization.truncate
    else if labels.1 = "Round  (unbiased: +/- Inf)" then some .nearestAway
    else if labels.1 = "Round  (unbiased: Even Values)" then some .nearestEven else none
  let o ← if labels.2 = "Wrap" then some Overflow.wrap
    else if labels.2 = "Saturate" then some .saturate
    else if labels.2 = "Flag as error" then some .error else none
  convert f q o v

theorem emitted_convert_semantics (f : Format) (q : Quantization) (o : Overflow) (v : Dyadic) :
    vendorConvert f (convertOptions q o) v = convert f q o v := by
  cases q <;> cases o <;> rfl

theorem vendor_unknown_rejected (f : Format) (q o : String) (v : Dyadic)
    (h : (q ≠ "Truncate" ∧ q ≠ "Round  (unbiased: +/- Inf)" ∧ q ≠ "Round  (unbiased: Even Values)") ∨
      (o ≠ "Wrap" ∧ o ≠ "Saturate" ∧ o ≠ "Flag as error")) :
    vendorConvert f (q, o) v = none := by
  rcases h with ⟨a,b,d⟩ | ⟨a,b,d⟩
  · simp [vendorConvert, a, b, d]
  · simp [vendorConvert, a, b, d]
    repeat' first | rfl | split

def executeValueTyped (c : ActiveConfig) (p : Profile) (i : Inputs α)
    (poly : Nat) (t : Int) : Option Word :=
  (evaluateWord c p i
    (sumCircuit (activeDegree c) c.multLatency poly (activeDegree c))
    (t - (c.convLatency : Int))).bind fun w =>
      vendorConvert (outputFormat c p poly) (convertOptions c.quantization c.overflow) (wordValue w)

def executeActiveTyped (c : ActiveConfig) (p : Profile) (i : Inputs α) (t : Int) : Outputs α :=
  { misc := i.misc (t - (sidebandLatency c : Int)),
    x := xWordCircuit c i t,
    values := (List.range c.nPolys).map fun poly => executeValueTyped c p i poly t }

def executeTyped (r : Resolved) (p : Profile) (i : Inputs α) (t : Int) : Outputs α :=
  match r with
  | .bypass => { misc := i.misc t, x := i.x t, values := [] }
  | .active c => executeActiveTyped c p i t

theorem evaluateWord_xCircuit (c : ActiveConfig) (p : Profile) (i : Inputs α) (t : Int) :
    evaluateWord c p i (xCircuit c) t = xWordCircuit c i t := by
  have tap (k : Nat) (u : Int) :
      evaluateWord c p i (tapCircuit c.multLatency k) u =
        xInputWord c i (u - (k * c.multLatency : Nat)) := by
    induction k generalizing u with
    | zero => simp [tapCircuit, evaluateWord]
    | succ k ih =>
      simp only [tapCircuit, evaluateWord, ih, Nat.add_mul, Nat.one_mul, Int.natCast_add]
      congr 1
      omega
  rw [xCircuit, evaluateWord, tap]
  rfl

theorem xWordCircuit_metadata (c : ActiveConfig) (i : Inputs α) (t : Int) (w : Word)
    (h : xWordCircuit c i t = some w) : w.format = xFormat c ∧ WordWellFormed w := by
  unfold xWordCircuit xInputWord at h
  cases hx : i.x (t - (xFinalLatency c : Int) - (xPrefixLatency c : Int)) with
  | none => simp [hx] at h
  | some a =>
      simp only [hx, Option.bind_some] at h
      exact ⟨convert_output_format (xFormat c) .truncate .wrap (wordValue a) w h,
        convert_word_wellFormed (xFormat c) .truncate .wrap (wordValue a) w
          (by simp [xFormat, xWidth]) h⟩

theorem executeValueTyped_eq (c : ActiveConfig) (p : Profile) (i : Inputs α)
    (h : WellTypedInputs i) (poly : Nat) (t : Int) :
    executeValueTyped c p i poly t = executeValue c p i poly t := by
  unfold executeValueTyped executeValue convertOutput
  simp only [emitted_convert_semantics]
  rw [← evaluateWord_numeric_bridge c p i h]
  cases evaluateWord c p i
    (sumCircuit (activeDegree c) c.multLatency poly (activeDegree c))
    (t - (c.convLatency : Int)) <;> rfl

theorem executeActiveTyped_eq (c : ActiveConfig) (p : Profile) (i : Inputs α)
    (h : WellTypedInputs i) (t : Int) :
    executeActiveTyped c p i t = executeActive c p i t := by
  simp only [executeActiveTyped, executeActive, executeValueTyped_eq c p i h]

/-- The fully finite-word interpreter refines the numeric model by theorem,
not by an assumed child contract or output correctness premise. -/
theorem executeTyped_eq (r : Resolved) (p : Profile) (i : Inputs α)
    (h : WellTypedInputs i) (t : Int) : executeTyped r p i t = execute r p i t := by
  cases r with
  | bypass => rfl
  | active c => exact executeActiveTyped_eq c p i h t

/-- Complete finite-word circuit contract for every legal input history. -/
theorem executeTyped_contract (r : Resolved) (p : Profile) (i : Inputs α)
    (h : WellTypedInputs i) (t : Int) : executeTyped r p i t = publicSpec r p i t := by
  rw [executeTyped_eq r p i h, execute_contract]

theorem typed_event_delivery (c : ActiveConfig) (p : Profile) (i : Inputs α)
    (h : WellTypedInputs i) (poly : Nat) (e : Int) :
    executeValueTyped c p i poly (e + ((activeDegree c + 1) * c.multLatency + c.convLatency : Nat)) =
      eventValue c p i poly (activeDegree c) e := by
  rw [executeValueTyped_eq c p i h, aligned_value]

def runTyped (r : Resolved) (p : Profile) (i : Inputs α) (horizon : Nat) : List (Outputs α) :=
  (List.range horizon).map fun (t : Nat) => executeTyped r p i (t : Int)

theorem runTyped_contract (r : Resolved) (p : Profile) (i : Inputs α)
    (h : WellTypedInputs i) (horizon : Nat) :
    runTyped r p i horizon =
      (List.range horizon).map (fun (t : Nat) => publicSpec r p i (t : Int)) := by
  simp only [runTyped, executeTyped_contract r p i h]

theorem executeValueTyped_metadata (c : ActiveConfig) (p : Profile) (i : Inputs α)
    (poly : Nat) (t : Int) (w : Word) (h : executeValueTyped c p i poly t = some w) :
    w.format = outputFormat c p poly ∧ WordWellFormed w := by
  simp only [executeValueTyped, emitted_convert_semantics] at h
  cases hv : evaluateWord c p i
    (sumCircuit (activeDegree c) c.multLatency poly (activeDegree c))
    (t - (c.convLatency : Int)) with
  | none => simp [hv] at h
  | some v =>
      simp only [hv, Option.bind_some] at h
      exact ⟨convert_output_format (outputFormat c p poly) c.quantization c.overflow
          (wordValue v) w h,
        convert_word_wellFormed (outputFormat c p poly) c.quantization c.overflow
          (wordValue v) w c.bitsOut_pos h⟩

theorem integerWord_wellFormed (n : Int) : WordWellFormed (integerWord n) :=
  ⟨by change 0 < (16 : Nat); decide, encode_width _ _⟩

/-- The existing all-size nonzero witness satisfies the finite-input boundary. -/
theorem constantWitnessInputs_wellTyped : WellTypedInputs constantWitnessInputs := by
  constructor
  · intro t w h
    simp only [constantWitnessInputs, Option.some.injEq] at h
    subst w
    exact integerWord_wellFormed 1
  · intro poly coefficient t w h
    simp only [constantWitnessInputs, Option.some.injEq] at h
    subst w
    exact integerWord_wellFormed _

theorem all_size_typed_productive_witness (countPred degree latency conversionLatency : Nat)
    (q : Quantization) (o : Overflow) (poly : Nat) (t : Int) :
    executeValueTyped (productiveConfig countPred degree latency conversionLatency q o)
      fullAddition constantWitnessInputs poly t = some (integerWord 1) := by
  rw [executeValueTyped_eq _ _ _ constantWitnessInputs_wellTyped]
  exact all_size_productive_witness countPred degree latency conversionLatency q o poly t

theorem zeroInputs_wellTyped : WellTypedInputs zeroInputs := by
  constructor
  · intro t w h
    by_cases ht : 0 ≤ t
    · simp only [zeroInputs, ite_eq_left ht, Option.some.injEq] at h
      subst w
      exact integerWord_wellFormed 0
    · simp [zeroInputs, ht] at h
  · intro poly coefficient t w h
    by_cases ht : 0 ≤ t
    · simp only [zeroInputs, ite_eq_left ht, Option.some.injEq] at h
      subst w
      exact integerWord_wellFormed 0
    · simp [zeroInputs, ht] at h

/-- Finite-start delivery in every accepted configuration and every resolved
profile, including all intermediate and final Error modes. -/
theorem generic_zero_typed_productive_witness (c : ActiveConfig) (p : Profile)
    (poly : Nat) (t : Int) (ht : (valueFillLatency c poly : Int) ≤ t) :
    executeValueTyped c p zeroInputs poly t = some (encode (outputFormat c p poly) 0) := by
  rw [executeValueTyped_eq _ _ _ zeroInputs_wellTyped]
  exact generic_zero_productive_witness c p poly t ht

end Casper.Polynomial
