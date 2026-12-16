import Std

/-!
Resolved integer mask-check model for the pinned `raw_axi_register`.

The MATLAB expression evaluator, nonintegral/NaN/complex MATLAB values, Simulink
name validity, and vendor constructor acceptance are external boundaries. The
integer model starts after MATLAB numeric/vector shape validation and expression
resolution. It checks broadcast lengths, exact integer type codes, each positive
width and Boolean width one, then the total-width bound. A zero-field register
with scalar width/type/bin inputs still succeeds; this does not assert a driven
vendor netlist. Empty or nonvector raw MATLAB width arrays remain outside this
resolved list boundary.
-/

namespace Casper.Blocks.RawAxiRegister

def sourcePin : String := "399af2dbf3766648359443b6389f79f72bb1368b"
def catalogEntry : String := "xps_library/Memory/raw_axi_register"

theorem exact_source_identity :
    sourcePin = "399af2dbf3766648359443b6389f79f72bb1368b" ∧
      catalogEntry = "xps_library/Memory/raw_axi_register" := by
  decide

namespace Config

inductive Direction where
  | toProcessor
  | fromProcessor
  deriving DecidableEq

/-- Exact source branch: every non-To string takes draw_from. -/
def directionOf (raw : String) : Direction :=
  if raw = "To Processor" then .toProcessor else .fromProcessor

/-- Missing sim_port and every value except exact off preserve enabled ports. -/
def simEnabled (raw : Option String) : Bool := raw != some "off"

def formatEnabled (raw : String) : Bool := raw == "on"

/-- The fixed initializer never evaluates the unused Initial Value expression. -/
def initEvaluationCount (_rawDirection : String) : Nat := 0

/-- Raw control expressions are preserved, not interpreted by this checker. -/
structure Controls where
  ioDir : String := "To Processor"
  ioDelay : String := "0"
  initVal : String := "0"
  samplePeriod : String := "1"
  simPort : Option String := some "on"
  showFormat : String := "on"
  deriving DecidableEq

/-- Lists are the resolved integer outputs of MATLAB expression evaluation. -/
structure Raw where
  names : List String
  widths : List Int
  types : List Int
  bins : List Int
  controls : Controls := {}
  deriving DecidableEq

structure Resolved where
  names : List String
  widths : List Int
  types : List Int
  bins : List Int
  controls : Controls
  deriving DecidableEq

inductive Error where
  | widthLength
  | typeLength
  | binLength
  | typeRange
  | nonpositiveWidth
  | booleanWidth
  | totalWidth
  deriving DecidableEq

def SizeCompatible (n : Nat) (xs : List Int) : Prop :=
  xs.length = 1 ∨ xs.length = n

instance instDecidableSizeCompatible (n : Nat) (xs : List Int) : Decidable (SizeCompatible n xs) :=
  inferInstanceAs (Decidable (xs.length = 1 ∨ xs.length = n))

/-- Executable scalar expansion, in the same order as bitfield_maskcheck. -/
def expand (n : Nat) (xs : List Int) : List Int :=
  if xs.length = 1 then List.replicate n (xs.headD 0) else xs

def normalize (r : Raw) : Resolved :=
  { names := r.names
    widths := expand r.names.length r.widths
    types := expand r.names.length r.types
    bins := expand r.names.length r.bins
    controls := r.controls }

def CodesInRange (xs : List Int) : Prop :=
  ∀ t ∈ xs, 0 ≤ t ∧ t ≤ 2

instance instDecidableCodesInRange (xs : List Int) : Decidable (CodesInRange xs) := by
  unfold CodesInRange
  infer_instance

/-- The source examines fields in order, checking positivity before Boolean width. -/
def fieldError : List Int → List Int → Option Error
  | [], [] => none
  | width :: widths, kind :: kinds =>
      if 0 < width then
        if kind = 2 ∧ width ≠ 1 then some .booleanWidth
        else fieldError widths kinds
      else some .nonpositiveWidth
  | _, _ => some .widthLength

/-- Independent aligned-field predicate; no validator or error scanner is used. -/
def WidthsValid : List Int → List Int → Prop
  | [], [] => True
  | width :: widths, kind :: kinds =>
      0 < width ∧ (kind = 2 → width = 1) ∧ WidthsValid widths kinds
  | _, _ => False

theorem field_error_none_iff (widths kinds : List Int) :
    fieldError widths kinds = none ↔ WidthsValid widths kinds := by
  induction widths generalizing kinds with
  | nil => cases kinds <;> simp [fieldError, WidthsValid]
  | cons width widths ih =>
      cases kinds with
      | nil => simp [fieldError, WidthsValid]
      | cons kind kinds =>
          by_cases hp : 0 < width
          · by_cases hb : kind = 2 ∧ width ≠ 1
            · simp [fieldError, WidthsValid, hp, hb]
            · have hbool : kind = 2 → width = 1 := by
                intro hk
                by_cases he : width = 1
                · exact he
                · exact False.elim (hb ⟨hk, he⟩)
              simp only [fieldError, ite_eq_left hp, ite_eq_right hb, WidthsValid]
              rw [ih]
              exact ⟨fun h => ⟨hp, hbool, h⟩, fun h => h.2.2⟩
          · simp [fieldError, WidthsValid, hp]

/-- Lengths, exact type codes, per-field widths, then total-width priority. -/
def validate (r : Raw) : Except Error Resolved :=
  if SizeCompatible r.names.length r.widths then
    if SizeCompatible r.names.length r.types then
      if SizeCompatible r.names.length r.bins then
        if CodesInRange (expand r.names.length r.types) then
          match fieldError (expand r.names.length r.widths) (expand r.names.length r.types) with
          | some error => .error error
          | none =>
              if (expand r.names.length r.widths).sum ≤ 32 then
                .ok (normalize r)
              else .error .totalWidth
        else .error .typeRange
      else .error .binLength
    else .error .typeLength
  else .error .widthLength

/- Independent specification. Broadcast is a relation on input/output lists;
   Accepted does not call validate, normalize, or expand. -/
def Broadcast (n : Nat) (input output : List Int) : Prop :=
  (∃ x, input = [x] ∧ output = List.replicate n x) ∨
    (input.length = n ∧ output = input)

def Accepted (r : Raw) (q : Resolved) : Prop :=
  q.names = r.names ∧
  q.controls = r.controls ∧
  Broadcast r.names.length r.widths q.widths ∧
  Broadcast r.names.length r.types q.types ∧
  Broadcast r.names.length r.bins q.bins ∧
  (∀ t ∈ q.types, 0 ≤ t ∧ t ≤ 2) ∧
  WidthsValid q.widths q.types ∧ q.widths.sum ≤ 32

theorem singleton_of_length_one {xs : List Int} (h : xs.length = 1) :
    ∃ x, xs = [x] := by
  cases xs with
  | nil => simp at h
  | cons x tail =>
    cases tail with
    | nil => exact ⟨x, rfl⟩
    | cons y rest => simp at h

theorem expand_singleton (n : Nat) (x : Int) :
    expand n [x] = List.replicate n x := by
  simp [expand]

theorem expand_of_matching_length (n : Nat) (xs : List Int)
    (h : xs.length = n) : expand n xs = xs := by
  by_cases h1 : xs.length = 1
  · obtain ⟨x, rfl⟩ := singleton_of_length_one h1
    have hn : n = 1 := by simpa using h.symm
    simp [expand, hn]
  · simp [expand, h1]

theorem expand_length (n : Nat) (xs : List Int)
    (h : SizeCompatible n xs) : (expand n xs).length = n := by
  rcases h with h | h
  · simp [expand, h]
  · rw [expand_of_matching_length n xs h]
    exact h

theorem broadcast_iff (n : Nat) (xs ys : List Int) :
    Broadcast n xs ys ↔ SizeCompatible n xs ∧ ys = expand n xs := by
  constructor
  · rintro (⟨x, rfl, rfl⟩ | ⟨h, rfl⟩)
    · exact ⟨Or.inl (by simp), (expand_singleton n x).symm⟩
    · exact ⟨Or.inr h, (expand_of_matching_length n _ h).symm⟩
  · rintro ⟨h, rfl⟩
    rcases h with h | h
    · obtain ⟨x, rfl⟩ := singleton_of_length_one h
      exact Or.inl ⟨x, rfl, expand_singleton n x⟩
    · exact Or.inr ⟨h, expand_of_matching_length n xs h⟩

theorem accepted_normal_form (r : Raw) (q : Resolved) :
    Accepted r q ↔
      SizeCompatible r.names.length r.widths ∧
      SizeCompatible r.names.length r.types ∧
      SizeCompatible r.names.length r.bins ∧
      CodesInRange (expand r.names.length r.types) ∧
      WidthsValid (expand r.names.length r.widths) (expand r.names.length r.types) ∧
      (expand r.names.length r.widths).sum ≤ 32 ∧
      q = normalize r := by
  constructor
  · rintro ⟨hn, hc, hw, ht, hb, hr, hf, hs⟩
    obtain ⟨hwc, hwe⟩ := (broadcast_iff _ _ _).mp hw
    obtain ⟨htc, hte⟩ := (broadcast_iff _ _ _).mp ht
    obtain ⟨hbc, hbe⟩ := (broadcast_iff _ _ _).mp hb
    have hq : q = normalize r := by
      cases q
      simp_all [normalize]
    subst q
    exact ⟨hwc, htc, hbc, hr, hf, hs, rfl⟩
  · rintro ⟨hw, ht, hb, hr, hf, hs, rfl⟩
    exact ⟨rfl, rfl, (broadcast_iff _ _ _).mpr ⟨hw, rfl⟩,
      (broadcast_iff _ _ _).mpr ⟨ht, rfl⟩,
      (broadcast_iff _ _ _).mpr ⟨hb, rfl⟩, hr, hf, hs⟩

/-- Complete mask-check refinement against the independent list relation. -/
theorem validate_contract (r : Raw) (q : Resolved) :
    validate r = .ok q ↔ Accepted r q := by
  rw [accepted_normal_form]
  by_cases hw : SizeCompatible r.names.length r.widths
  · by_cases ht : SizeCompatible r.names.length r.types
    · by_cases hb : SizeCompatible r.names.length r.bins
      · by_cases hr : CodesInRange (expand r.names.length r.types)
        · cases he : fieldError (expand r.names.length r.widths)
              (expand r.names.length r.types) with
          | none =>
              have hf := (field_error_none_iff _ _).mp he
              by_cases hs : (expand r.names.length r.widths).sum ≤ 32
              · simp [validate, hw, ht, hb, hr, he, hf, hs, eq_comm]
              · simp [validate, hw, ht, hb, hr, he, hf, hs]
          | some error =>
              have hf : ¬ WidthsValid (expand r.names.length r.widths)
                  (expand r.names.length r.types) := by
                intro h
                have hn := (field_error_none_iff _ _).mpr h
                rw [he] at hn
                contradiction
              simp [validate, hw, ht, hb, hr, he, hf]
        · simp [validate, hw, ht, hb, hr]
      · simp [validate, hw, ht, hb]
    · simp [validate, hw, ht]
  · simp [validate, hw]

theorem accepted_vector_lengths {r : Raw} {q : Resolved} (h : Accepted r q) :
    q.widths.length = q.names.length ∧
    q.types.length = q.names.length ∧
    q.bins.length = q.names.length := by
  obtain ⟨hw, ht, hb, _, _, _, rfl⟩ := (accepted_normal_form r q).mp h
  exact ⟨expand_length _ _ hw, expand_length _ _ ht, expand_length _ _ hb⟩

theorem accepted_unique {r : Raw} {p q : Resolved}
    (hp : Accepted r p) (hq : Accepted r q) : p = q := by
  have hp' := (accepted_normal_form r p).mp hp
  have hq' := (accepted_normal_form r q).mp hq
  exact hp'.2.2.2.2.2.2.trans hq'.2.2.2.2.2.2.symm

theorem width_error_priority (r : Raw)
    (h : ¬ SizeCompatible r.names.length r.widths) :
    validate r = .error .widthLength := by
  simp [validate, h]

theorem type_length_error_priority (r : Raw)
    (hw : SizeCompatible r.names.length r.widths)
    (ht : ¬ SizeCompatible r.names.length r.types) :
    validate r = .error .typeLength := by
  simp [validate, hw, ht]

theorem bin_length_error_priority (r : Raw)
    (hw : SizeCompatible r.names.length r.widths)
    (ht : SizeCompatible r.names.length r.types)
    (hb : ¬ SizeCompatible r.names.length r.bins) :
    validate r = .error .binLength := by
  simp [validate, hw, ht, hb]

theorem type_range_error_priority (r : Raw)
    (hw : SizeCompatible r.names.length r.widths)
    (ht : SizeCompatible r.names.length r.types)
    (hb : SizeCompatible r.names.length r.bins)
    (hr : ¬ CodesInRange (expand r.names.length r.types)) :
    validate r = .error .typeRange := by
  simp [validate, hw, ht, hb, hr]

theorem total_width_error_priority (r : Raw)
    (hw : SizeCompatible r.names.length r.widths)
    (ht : SizeCompatible r.names.length r.types)
    (hb : SizeCompatible r.names.length r.bins)
    (hr : CodesInRange (expand r.names.length r.types))
    (hf : WidthsValid (expand r.names.length r.widths) (expand r.names.length r.types))
    (hs : ¬ (expand r.names.length r.widths).sum ≤ 32) :
    validate r = .error .totalWidth := by
  have he := (field_error_none_iff _ _).mpr hf
  simp [validate, hw, ht, hb, hr, he, hs]

theorem field_error_priority (r : Raw) (error : Error)
    (hw : SizeCompatible r.names.length r.widths)
    (ht : SizeCompatible r.names.length r.types)
    (hb : SizeCompatible r.names.length r.bins)
    (hr : CodesInRange (expand r.names.length r.types))
    (he : fieldError (expand r.names.length r.widths)
      (expand r.names.length r.types) = some error) :
    validate r = .error error := by
  simp [validate, hw, ht, hb, hr, he]

theorem valid_widths_positive (widths kinds : List Int)
    (h : WidthsValid widths kinds) : ∀ width ∈ widths, 0 < width := by
  induction widths generalizing kinds with
  | nil => simp
  | cons width widths ih =>
      cases kinds with
      | nil => simp [WidthsValid] at h
      | cons kind kinds =>
          simp only [WidthsValid] at h
          intro value hv
          rcases List.mem_cons.mp hv with rfl | ht
          · exact h.1
          · exact ih kinds h.2.2 value ht

theorem valid_boolean_width (widths kinds : List Int)
    (h : WidthsValid widths kinds) (index : Nat)
    (hk : kinds[index]? = some 2) : widths[index]? = some 1 := by
  induction widths generalizing kinds index with
  | nil => cases kinds <;> simp_all [WidthsValid]
  | cons width widths ih =>
      cases kinds with
      | nil => simp [WidthsValid] at h
      | cons kind kinds =>
          simp only [WidthsValid] at h
          cases index with
          | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
              simp [h.2.1 hk]
          | succ index =>
              simp only [List.getElem?_cons_succ] at hk ⊢
              exact ih kinds h.2.2 index hk

theorem accepted_width_contract {r : Raw} {q : Resolved} (h : Accepted r q) :
    (∀ width ∈ q.widths, 0 < width) ∧
      (∀ (index : Nat), q.types[index]? = some 2 → q.widths[index]? = some 1) := by
  have hf := h.2.2.2.2.2.2.1
  exact ⟨valid_widths_positive _ _ hf, valid_boolean_width _ _ hf⟩

/-- Within the resolved integer domain, the range test is exactly 0/1/2. -/
theorem integer_type_partition (t : Int) :
    (0 ≤ t ∧ t ≤ 2) ↔ t = 0 ∨ t = 1 ∨ t = 2 := by
  omega

theorem accepted_type_partition {r : Raw} {q : Resolved}
    (h : Accepted r q) (t : Int) (ht : t ∈ q.types) :
    t = 0 ∨ t = 1 ∨ t = 2 :=
  (integer_type_partition t).mp (h.2.2.2.2.2.1 t ht)

def defaults : Raw :=
  { names := ["reg"], widths := [32], types := [0], bins := [0] }

theorem default_accepted : validate defaults = .ok (normalize defaults) := by
  rfl

def empty : Raw :=
  { names := [], widths := [32], types := [0], bins := [0] }

/-- Successful empty mask check, not a claim of a driven vendor circuit. -/
theorem empty_accepted : validate empty = .ok (normalize empty) := by
  rfl

theorem empty_expands_to_empty :
    (normalize empty).widths = [] ∧ (normalize empty).types = [] ∧
      (normalize empty).bins = [] := by
  decide

def zeroWidth : Raw := { defaults with widths := [0] }
def negativeWidth : Raw := { defaults with widths := [-1] }
def cancellation : Raw :=
  { names := ["wide", "negative"], widths := [40, -8], types := [0], bins := [0] }

theorem zero_width_mask_rejected :
    validate zeroWidth = .error .nonpositiveWidth := by
  rfl

theorem negative_width_mask_rejected :
    validate negativeWidth = .error .nonpositiveWidth := by
  rfl

theorem cancellation_mask_rejected :
    validate cancellation = .error .nonpositiveWidth ∧
      (normalize cancellation).widths = [40, -8] := by
  exact ⟨rfl, rfl⟩

theorem width_overflow_rejected :
    validate { defaults with widths := [33] } = .error .totalWidth := by
  rfl

theorem negative_type_rejected :
    validate { defaults with types := [-1] } = .error .typeRange := by
  rfl

theorem high_type_rejected :
    validate { defaults with types := [3] } = .error .typeRange := by
  rfl

theorem type_error_precedes_width_overflow :
    validate { defaults with widths := [33], types := [3] } = .error .typeRange := by
  rfl

theorem length_error_precedes_type_error :
    validate { defaults with widths := [], types := [3] } = .error .widthLength := by
  rfl

/-- An arbitrary collection of resolved fields of identical integer format. -/
def scalarRaw (names : List String) (width bin typeCode : Int)
    (controls : Controls) : Raw :=
  { names := names, widths := [width], types := [typeCode], bins := [bin],
    controls := controls }

theorem scalar_configuration_accepted (names : List String) (width bin typeCode : Int)
    (controls : Controls) (ht : 0 ≤ typeCode ∧ typeCode ≤ 2)
    (positive : 0 < width) (booleanWidth : typeCode = 2 → width = 1)
    (hw : (List.replicate names.length width).sum ≤ 32) :
    Accepted (scalarRaw names width bin typeCode controls)
      (normalize (scalarRaw names width bin typeCode controls)) := by
  rw [accepted_normal_form]
  refine ⟨Or.inl (by simp [scalarRaw]), Or.inl (by simp [scalarRaw]),
    Or.inl (by simp [scalarRaw]), ?_, ?_, ?_, rfl⟩
  · intro t hmem
    have heq : t = typeCode := by
      simpa [scalarRaw, expand] using (List.mem_replicate.mp hmem).2
    simpa [heq] using ht
  · simp only [scalarRaw, expand, List.length_singleton, ↓reduceIte, List.headD_cons]
    have replicated (n : Nat) :
        WidthsValid (List.replicate n width) (List.replicate n typeCode) := by
      induction n with
      | zero => trivial
      | succ n ih => exact ⟨positive, booleanWidth, ih⟩
    exact replicated names.length
  · simpa [scalarRaw, expand] using hw

theorem controls_preserved {r : Raw} {q : Resolved} (h : Accepted r q) :
    q.controls = r.controls := h.2.1

theorem to_processor_exact (s : String) :
    directionOf s = .toProcessor ↔ s = "To Processor" := by
  by_cases h : s = "To Processor"
  · simp [directionOf, h]
  · simp [directionOf, h]

theorem from_processor_fallback (s : String) :
    directionOf s = .fromProcessor ↔ s ≠ "To Processor" := by
  by_cases h : s = "To Processor"
  · simp [directionOf, h]
  · simp [directionOf, h]

theorem missing_sim_port_enabled : simEnabled none = true := by decide
theorem exact_sim_port_disabled : simEnabled (some "off") = false := by decide
theorem unexpected_sim_port_enabled : simEnabled (some "OFF") = true := by decide
theorem exact_format_only : formatEnabled "on" = true ∧ formatEnabled "ON" = false := by decide

theorem init_evaluation_partition :
    initEvaluationCount "To Processor" = 0 ∧
      initEvaluationCount "From Processor" = 0 ∧
      initEvaluationCount "other" = 0 := by
  decide

/-- Numeric type code one selects signed RWV conversion in the repaired source. -/
def fromSimulationSigned (typeCode : Int) : Bool := decide (typeCode = 1)

theorem signed_simulation_source_fixed (typeCode : Int) :
    fromSimulationSigned typeCode = true ↔ typeCode = 1 := by
  simp [fromSimulationSigned]

theorem initial_value_never_evaluated (rawDirection : String) :
    initEvaluationCount rawDirection = 0 := rfl

theorem boolean_width_mask_rejected :
    validate { defaults with widths := [2], types := [2] } = .error .booleanWidth := rfl

theorem field_scan_error_order :
    fieldError [0, 2] [2, 2] = some .nonpositiveWidth ∧
      fieldError [2, 0] [2, 0] = some .booleanWidth := by decide

end Config
end Casper.Blocks.RawAxiRegister
