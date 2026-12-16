import Std

/-!
# Resolved `xps_library/Memory/software_register` configuration

This is the `swreg_init` / `swreg_maskcheck` / `bitfield_maskcheck` family at
mlib_devel 399af2dbf3766648359443b6389f79f72bb1368b.  In particular it is NOT
the unrelated legacy `software_register_init` initializer.

`checkMask` mirrors the source integer-vector checks.  `resolve` additionally
checks the explicit canonical primitive domain used by this Lean model.  An
error from that latter check is not asserted to be a MATLAB mask error.
Names have already been tokenized; MATLAB evaluation, noninteger values,
matrix orientation, block-name collisions and vendor execution are boundaries.
The sample-period and initialization expressions are preserved as metadata:
the former is forwarded to Gateway In and the latter to the hardware backend.
-/

namespace Casper.SoftwareRegister

inductive Direction where
  | toProcessor
  | fromProcessor
  deriving DecidableEq

inductive Arith where
  | unsigned
  | signed
  | boolean
  deriving DecidableEq

structure Field where
  name : String
  width : Nat
  binPoint : Int
  arith : Arith
  deriving DecidableEq

def totalWidth (fs : List Field) : Nat := (fs.map (·.width)).sum

@[simp] theorem totalWidth_nil : totalWidth [] = 0 := rfl

@[simp] theorem totalWidth_cons (f : Field) (fs : List Field) :
    totalWidth (f :: fs) = f.width + totalWidth fs := rfl

structure Config where
  fields : List Field
  direction : Direction
  ioDelay : Nat
  simPort : Bool
  showFormat : Bool
  samplePeriod : String
  initVal : String
  deriving DecidableEq

/-- Canonical fixed-point/Boolean child domain, separate from source mask acceptance. -/
def fieldLegal (f : Field) : Bool :=
  decide (0 < f.width) &&
    (if f.arith = .boolean then decide (f.width = 1 ∧ f.binPoint = 0) else true)

def Config.Legal (c : Config) : Prop :=
  totalWidth c.fields ≤ 32 ∧ c.fields.all fieldLegal = true

instance (c : Config) : Decidable c.Legal := by
  unfold Config.Legal
  infer_instance

theorem legal_width_bound (c : Config) (h : c.Legal) : totalWidth c.fields ≤ 32 := h.1

theorem fieldLegal_iff (f : Field) : fieldLegal f = true ↔
    0 < f.width ∧ (f.arith = .boolean → f.width = 1 ∧ f.binPoint = 0) := by
  by_cases hb : f.arith = .boolean <;> simp [fieldLegal, hb]

theorem legal_field (c : Config) (h : c.Legal) (f : Field) (hf : f ∈ c.fields) :
    0 < f.width ∧ (f.arith = .boolean → f.width = 1 ∧ f.binPoint = 0) := by
  apply (fieldLegal_iff f).mp
  exact (List.all_eq_true.mp h.2) f hf

/-- Resolved source integers retain negative values instead of silently coercing to naturals. -/
structure Resolved where
  names : List String
  widths : List Int
  bins : List Int
  types : List Int
  ioDir : String
  ioDelay : Int
  simPort : Option String
  showFormat : String
  samplePeriod : String
  initVal : String
  deriving DecidableEq

structure Normalized where
  names : List String
  widths : List Int
  bins : List Int
  types : List Int
  deriving DecidableEq

inductive MaskError where
  | widthLength
  | typeLength
  | binLength
  | arithmetic (code : Int)
  | nonPositiveWidth (index : Nat) (bits : Int)
  | booleanWidth (index : Nat) (bits : Int)
  | totalWidth (bits : Int)
  deriving DecidableEq

/-- Source singleton broadcasting takes priority even when the name list is empty. -/
def expand (n : Nat) (xs : List Int) : Option (List Int) :=
  match xs with
  | [x] => some (List.replicate n x)
  | _ => if xs.length = n then some xs else none

@[simp] theorem expand_singleton (n : Nat) (x : Int) :
    expand n [x] = some (List.replicate n x) := rfl

@[simp] theorem expand_empty : expand 0 [] = some [] := rfl

theorem expand_preserves_length (n : Nat) (xs ys : List Int)
    (h : expand n xs = some ys) : ys.length = n := by
  cases xs with
  | nil =>
      simp only [expand, List.length_nil] at h
      split at h <;> simp_all
  | cons x xs =>
      cases xs with
      | nil => simp [expand] at h; subst ys; simp
      | cons y xs =>
          simp only [expand] at h
          split at h
          · simp only [Option.some.injEq] at h
            subst ys
            assumption
          · contradiction

/-- First out-of-range code, in field order, exactly as the source loop. -/
def firstBadType : List Int → Option Int
  | [] => none
  | t :: ts => if t < 0 ∨ 2 < t then some t else firstBadType ts

@[simp] theorem firstBadType_nil : firstBadType [] = none := rfl

theorem firstBadType_head (t : Int) (ts : List Int) (h : t < 0 ∨ 2 < t) :
    firstBadType (t :: ts) = some t := by simp [firstBadType, h]

theorem firstBadType_valid_head (t : Int) (ts : List Int) (h0 : 0 ≤ t) (h2 : t ≤ 2) :
    firstBadType (t :: ts) = firstBadType ts := by
  have h : ¬ (t < 0 ∨ 2 < t) := by omega
  simp [firstBadType, h]

theorem integer_type_partition (t : Int) (h0 : 0 ≤ t) (h2 : t ≤ 2) :
    t = 0 ∨ t = 1 ∨ t = 2 := by omega

/-- The repaired mask validates each width before summing, in field order.
The resolved domain contains integers; MATLAB's real/finite/integer checks
and expression evaluation occur before this adapter. -/
def firstBadWidth : Nat → List Int → List Int → Option MaskError
  | i, w :: ws, t :: ts =>
      if w ≤ 0 then some (.nonPositiveWidth i w)
      else if t = 2 ∧ w ≠ 1 then some (.booleanWidth i w)
      else firstBadWidth (i + 1) ws ts
  | _, _, _ => none

/-- Independent fieldwise specification of the repaired width checks. -/
def WidthsLegal : List Int → List Int → Prop
  | w :: ws, t :: ts => 0 < w ∧ (t = 2 → w = 1) ∧ WidthsLegal ws ts
  | _, _ => True

theorem firstBadWidth_none_iff (i : Nat) (ws ts : List Int) :
    firstBadWidth i ws ts = none ↔ WidthsLegal ws ts := by
  induction ws generalizing i ts with
  | nil => simp [firstBadWidth, WidthsLegal]
  | cons w ws ih =>
      cases ts with
      | nil => simp [firstBadWidth, WidthsLegal]
      | cons t ts =>
          by_cases hw : w ≤ 0
          · have hp : ¬ 0 < w := by omega
            simp [firstBadWidth, WidthsLegal, hw, hp]
          · have hp : 0 < w := by omega
            by_cases hb : t = 2 ∧ w ≠ 1
            · simp [firstBadWidth, WidthsLegal, hw, hb, hp]
            · have hg : t = 2 → w = 1 := by
                intro ht
                by_cases he : w = 1
                · exact he
                · exact False.elim (hb ⟨ht, he⟩)
              simp [firstBadWidth, WidthsLegal, hw, hb, hp, ih]
              exact fun _ => hg

theorem widthsLegal_member (ws ts : List Int) (h : WidthsLegal ws ts)
    (w t : Int) (hm : (w, t) ∈ ws.zip ts) : 0 < w ∧ (t = 2 → w = 1) := by
  induction ws generalizing ts with
  | nil => simp at hm
  | cons a ws ih =>
      cases ts with
      | nil => simp at hm
      | cons b ts =>
          simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm
          rcases hm with ⟨rfl, rfl⟩ | hm
          · exact ⟨h.1, h.2.1⟩
          · exact ih ts h.2.2 hm

def checkMask (p : Resolved) : Except MaskError Normalized :=
  match expand p.names.length p.widths with
  | none => .error .widthLength
  | some ws =>
    match expand p.names.length p.types with
    | none => .error .typeLength
    | some ts =>
      match expand p.names.length p.bins with
      | none => .error .binLength
      | some bs =>
        match firstBadType ts with
        | some bad => .error (.arithmetic bad)
        | none =>
          match firstBadWidth 0 ws ts with
          | some bad => .error bad
          | none =>
            if 32 < ws.sum then .error (.totalWidth ws.sum)
            else .ok ⟨p.names, ws, bs, ts⟩

theorem mask_width_error_priority (p : Resolved)
    (hw : expand p.names.length p.widths = none) :
    checkMask p = .error .widthLength := by simp [checkMask, hw]

theorem mask_type_length_priority (p : Resolved) (ws : List Int)
    (hw : expand p.names.length p.widths = some ws)
    (ht : expand p.names.length p.types = none) :
    checkMask p = .error .typeLength := by simp [checkMask, hw, ht]

theorem mask_bin_length_priority (p : Resolved) (ws ts : List Int)
    (hw : expand p.names.length p.widths = some ws)
    (ht : expand p.names.length p.types = some ts)
    (hb : expand p.names.length p.bins = none) :
    checkMask p = .error .binLength := by simp [checkMask, hw, ht, hb]

theorem mask_type_value_priority (p : Resolved) (ws ts bs : List Int) (bad : Int)
    (hw : expand p.names.length p.widths = some ws)
    (ht : expand p.names.length p.types = some ts)
    (hb : expand p.names.length p.bins = some bs)
    (hbad : firstBadType ts = some bad) :
    checkMask p = .error (.arithmetic bad) := by simp [checkMask, hw, ht, hb, hbad]

theorem mask_total_width_error (p : Resolved) (ws ts bs : List Int)
    (hw : expand p.names.length p.widths = some ws)
    (ht : expand p.names.length p.types = some ts)
    (hb : expand p.names.length p.bins = some bs)
    (hgood : firstBadType ts = none) (hfields : firstBadWidth 0 ws ts = none)
    (hwide : 32 < ws.sum) :
    checkMask p = .error (.totalWidth ws.sum) := by
  simp [checkMask, hw, ht, hb, hgood, hfields, hwide]

theorem mask_individual_width_error_priority (p : Resolved) (ws ts bs : List Int)
    (hw : expand p.names.length p.widths = some ws)
    (ht : expand p.names.length p.types = some ts)
    (hb : expand p.names.length p.bins = some bs)
    (hgood : firstBadType ts = none) (error : MaskError)
    (hbad : firstBadWidth 0 ws ts = some error) :
    checkMask p = .error error := by
  simp [checkMask, hw, ht, hb, hgood, hbad]

theorem mask_success (p : Resolved) (ws ts bs : List Int)
    (hw : expand p.names.length p.widths = some ws)
    (ht : expand p.names.length p.types = some ts)
    (hb : expand p.names.length p.bins = some bs)
    (hgood : firstBadType ts = none) (hfields : firstBadWidth 0 ws ts = none)
    (hfit : ws.sum ≤ 32) :
    checkMask p = .ok ⟨p.names, ws, bs, ts⟩ := by
  have hwide : ¬ 32 < ws.sum := by omega
  simp [checkMask, hw, ht, hb, hgood, hfields, hwide]

/-- Declarative mask-success conditions with all normalized values exposed. -/
def MaskSuccess (p : Resolved) (n : Normalized) : Prop :=
  n.names = p.names ∧
  expand p.names.length p.widths = some n.widths ∧
  expand p.names.length p.types = some n.types ∧
  expand p.names.length p.bins = some n.bins ∧
  firstBadType n.types = none ∧ firstBadWidth 0 n.widths n.types = none ∧
  n.widths.sum ≤ 32

theorem checkMask_complete (p : Resolved) (n : Normalized) :
    checkMask p = .ok n ↔ MaskSuccess p n := by
  constructor
  · intro h
    unfold checkMask at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    cases h
    simp_all [MaskSuccess]
  · intro h
    rcases n with ⟨ns, ws, bs, ts⟩
    rcases h with ⟨hn, hw, ht, hb, hgood, hfields, hfit⟩
    cases hn
    exact mask_success p ws ts bs hw ht hb hgood hfields hfit

/-- CASPER-368: every accepted integer-resolved field has positive width;
each Boolean field has exactly one bit, independently of the total width. -/
theorem mask_success_individual_widths (p : Resolved) (n : Normalized)
    (h : checkMask p = .ok n) (w t : Int) (hm : (w, t) ∈ n.widths.zip n.types) :
    0 < w ∧ (t = 2 → w = 1) := by
  have hg := (checkMask_complete p n).mp h
  exact widthsLegal_member n.widths n.types
    ((firstBadWidth_none_iff 0 n.widths n.types).mp hg.2.2.2.2.2.1) w t hm

theorem mask_success_lengths (p : Resolved) (n : Normalized) (h : checkMask p = .ok n) :
    n.widths.length = n.names.length ∧ n.types.length = n.names.length ∧
    n.bins.length = n.names.length := by
  rcases (checkMask_complete p n).mp h with ⟨hn, hw, ht, hb, _, _⟩
  rw [hn]
  exact ⟨expand_preserves_length _ _ _ hw, expand_preserves_length _ _ _ ht,
    expand_preserves_length _ _ _ hb⟩

def decodeDirection (s : String) : Direction :=
  if s = "To Processor" then .toProcessor else .fromProcessor

def decodeSimPort (s : Option String) : Bool := s != some "off"

def decodeArith (t : Int) : Arith :=
  if t = 1 then .signed else if t = 2 then .boolean else .unsigned

@[simp] theorem direction_to : decodeDirection "To Processor" = .toProcessor := rfl

theorem direction_else (s : String) (h : s ≠ "To Processor") :
    decodeDirection s = .fromProcessor := by simp [decodeDirection, h]

@[simp] theorem missing_sim_port_enabled : decodeSimPort none = true := rfl
@[simp] theorem off_sim_port_disabled : decodeSimPort (some "off") = false := rfl
@[simp] theorem on_sim_port_enabled : decodeSimPort (some "on") = true := rfl
@[simp] theorem decodeArith_zero : decodeArith 0 = .unsigned := rfl
@[simp] theorem decodeArith_one : decodeArith 1 = .signed := rfl
@[simp] theorem decodeArith_two : decodeArith 2 = .boolean := rfl

def makeFields : List String → List Int → List Int → List Int → List Field
  | name :: ns, w :: ws, b :: bs, t :: ts =>
      ⟨name, w.toNat, b, decodeArith t⟩ :: makeFields ns ws bs ts
  | _, _, _, _ => []

theorem makeFields_length (ns : List String) (ws bs ts : List Int)
    (hw : ws.length = ns.length) (hb : bs.length = ns.length)
    (ht : ts.length = ns.length) :
    (makeFields ns ws bs ts).length = ns.length := by
  induction ns generalizing ws bs ts with
  | nil => cases ws <;> cases bs <;> cases ts <;> simp_all [makeFields]
  | cons name ns ih =>
      cases ws <;> cases bs <;> cases ts <;> simp_all [makeFields]

def normalizedConfig (p : Resolved) (n : Normalized) : Config :=
  { fields := makeFields n.names n.widths n.bins n.types
    direction := decodeDirection p.ioDir
    ioDelay := p.ioDelay.toNat
    simPort := decodeSimPort p.simPort
    showFormat := p.showFormat == "on"
    samplePeriod := p.samplePeriod
    initVal := p.initVal }

inductive ResolveError where
  | mask (error : MaskError)
  | negativeDelay (delay : Int)
  | primitiveDomain
  deriving DecidableEq

/-- Source mask errors are reported before explicit Lean primitive-domain errors. -/
def resolve (p : Resolved) : Except ResolveError Config :=
  match checkMask p with
  | .error e => .error (.mask e)
  | .ok n =>
      if p.ioDelay < 0 then .error (.negativeDelay p.ioDelay)
      else
        let c := normalizedConfig p n
        if c.Legal then .ok c else .error .primitiveDomain

theorem resolve_mask_error_priority (p : Resolved) (e : MaskError)
    (h : checkMask p = .error e) : resolve p = .error (.mask e) := by
  simp [resolve, h]

theorem resolve_negative_delay (p : Resolved) (n : Normalized)
    (h : checkMask p = .ok n) (hd : p.ioDelay < 0) :
    resolve p = .error (.negativeDelay p.ioDelay) := by simp [resolve, h, hd]

theorem resolve_success (p : Resolved) (n : Normalized)
    (h : checkMask p = .ok n) (hd : 0 ≤ p.ioDelay)
    (hc : (normalizedConfig p n).Legal) : resolve p = .ok (normalizedConfig p n) := by
  have hn : ¬ p.ioDelay < 0 := by omega
  simp [resolve, h, hn, hc]

theorem resolve_legal (p : Resolved) (c : Config) (h : resolve p = .ok c) : c.Legal := by
  unfold resolve at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  dsimp only at h
  split at h <;> try contradiction
  cases h
  assumption

theorem resolve_fields_length (p : Resolved) (c : Config) (h : resolve p = .ok c) :
    c.fields.length = p.names.length := by
  unfold resolve at h
  split at h <;> try contradiction
  next n hm =>
    have hh := (checkMask_complete p n).mp hm
    have hl := mask_success_lengths p n hm
    split at h <;> try contradiction
    dsimp only at h
    split at h <;> try contradiction
    cases h
    simp only [normalizedConfig]
    rw [makeFields_length _ _ _ _ hl.1 hl.2.2 hl.2.1, hh.1]

/-- The complete partition includes source rejections, model-domain rejections and all successes. -/
theorem resolved_configuration_partition (p : Resolved) :
    (∃ e, resolve p = .error (.mask e)) ∨
    (∃ d, resolve p = .error (.negativeDelay d)) ∨
    resolve p = .error .primitiveDomain ∨
    (∃ c, resolve p = .ok c ∧ c.Legal) := by
  cases h : resolve p with
  | error e =>
      cases e with
      | mask e => exact Or.inl ⟨e, rfl⟩
      | negativeDelay d => exact Or.inr (Or.inl ⟨d, rfl⟩)
      | primitiveDomain => exact Or.inr (Or.inr (Or.inl rfl))
  | ok c => exact Or.inr (Or.inr (Or.inr ⟨c, rfl, resolve_legal p c h⟩))

/-- The public library-mask defaults; `swreg_init` has no competing numeric fallback defaults. -/
def libraryDefaults : Resolved :=
  { names := ["reg"], widths := [32], bins := [0], types := [0]
    ioDir := "To Processor", ioDelay := 0, simPort := some "on"
    showFormat := "on", samplePeriod := "1", initVal := "dec2hex(0)" }

def defaultConfig : Config :=
  { fields := [⟨"reg", 32, 0, .unsigned⟩], direction := .toProcessor
    ioDelay := 0, simPort := true, showFormat := true
    samplePeriod := "1", initVal := "dec2hex(0)" }

theorem library_defaults_resolve : resolve libraryDefaults = .ok defaultConfig := by rfl

theorem empty_fields_mask_success :
    checkMask { libraryDefaults with names := [] } = .ok ⟨[], [], [], []⟩ := by rfl

theorem empty_fields_resolve :
    resolve { libraryDefaults with names := [] } =
      .ok { defaultConfig with fields := [] } := by rfl

theorem negative_width_rejected_by_mask :
    checkMask { libraryDefaults with widths := [-1] } =
      .error (.nonPositiveWidth 0 (-1)) := by rfl

theorem negative_width_rejected_before_primitives :
    resolve { libraryDefaults with widths := [-1] } =
      .error (.mask (.nonPositiveWidth 0 (-1))) := by rfl

theorem zero_width_rejected_before_primitives :
    resolve { libraryDefaults with widths := [0] } =
      .error (.mask (.nonPositiveWidth 0 0)) := by rfl

theorem negative_delay_primitive_boundary :
    resolve { libraryDefaults with ioDelay := -1 } = .error (.negativeDelay (-1)) := by rfl

theorem width_error_precedes_type_error :
    checkMask { libraryDefaults with widths := [], types := [7] } = .error .widthLength := by rfl

theorem type_error_precedes_total_width :
    checkMask { libraryDefaults with widths := [33], types := [7] } =
      .error (.arithmetic 7) := by rfl

theorem maximum_width_accepted :
    checkMask libraryDefaults = .ok ⟨["reg"], [32], [0], [0]⟩ := by rfl

theorem excessive_width_rejected :
    checkMask { libraryDefaults with widths := [33] } = .error (.totalWidth 33) := by rfl

theorem negative_binary_point_accepted :
    resolve { libraryDefaults with bins := [-3], types := [1] } =
      .ok { defaultConfig with fields := [⟨"reg", 32, -3, .signed⟩] } := by rfl

theorem boolean_field_accepted :
    resolve { libraryDefaults with widths := [1], types := [2] } =
      .ok { defaultConfig with fields := [⟨"reg", 1, 0, .boolean⟩] } := by rfl

theorem noncanonical_boolean_rejected_by_mask :
    resolve { libraryDefaults with types := [2] } =
      .error (.mask (.booleanWidth 0 32)) := by rfl

theorem singleton_broadcast_witness :
    checkMask { libraryDefaults with names := ["hi", "lo"], widths := [16] } =
      .ok ⟨["hi", "lo"], [16, 16], [0, 0], [0, 0]⟩ := by rfl

theorem totalWidth_replicate (n : Nat) (f : Field) :
    totalWidth (List.replicate n f) = n * f.width := by
  induction n with
  | zero => simp [totalWidth]
  | succ n ih => simp [List.replicate_succ, totalWidth_cons, ih, Nat.add_mul, Nat.add_comm]

/-- Indexed lanes may carry equal display names; vendor name allocation is a separate boundary. -/
def uniformConfig (n : Nat) (f : Field) (direction : Direction) (delay : Nat)
    (simPort : Bool) : Config :=
  { fields := List.replicate n f, direction := direction, ioDelay := delay
    simPort := simPort, showFormat := true, samplePeriod := "1", initVal := "0" }

theorem uniform_config_legal (n : Nat) (f : Field) (direction : Direction) (delay : Nat)
    (simPort : Bool) (hf : fieldLegal f = true) (hfit : n * f.width ≤ 32) :
    (uniformConfig n f direction delay simPort).Legal := by
  constructor
  · simpa [uniformConfig, totalWidth_replicate] using hfit
  · change (List.replicate n f).all fieldLegal = true
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, hf]

theorem uniform_config_field_count (n : Nat) (f : Field) (direction : Direction)
    (delay : Nat) (simPort : Bool) :
    (uniformConfig n f direction delay simPort).fields.length = n := by
  simp [uniformConfig]

end Casper.SoftwareRegister
