import CasperLean.Blocks.BusAddsubFamilyConfig
import CasperLean.Blocks.BusAddsubFamilyArithmetic

/-!
Success invariants of the source-transcribed resolver. These statements turn an
actual `.generated` result into routing, format and size facts. They do not
assume those facts in a separate validity structure supplied by a caller.
-/
namespace Casper.BusAddsubFamily

def FieldValid (f : Field) : Prop :=
  0 < f.width ∧ f.binaryPoint ≤ (f.width : Int) ∧
    (f.arithmeticType = 0 ∨ f.arithmeticType = 1 ∨ f.arithmeticType = 2) ∧
    (f.arithmeticType = 2 → f.width = 1 ∧ f.binaryPoint = 0)

def FieldsValid (fields : List Field) : Prop := ∀ f ∈ fields, FieldValid f

def LaneRouted (a b : List Field) (lane : Lane) : Prop :=
  a[lane.aSource]? = some lane.a ∧ b[lane.bSource]? = some lane.b

def LaneModeValid (p : Params) (lane : Lane) : Prop :=
  0 < lane.out.width ∧ lane.out.binaryPoint ≤ (lane.out.width : Int) ∧
    (lane.out.arithmeticType = 0 ∨ lane.out.arithmeticType = 1) ∧
    (p.floatingPoint = true →
      2 ≤ p.fractionWidth ∧ lane.a.width = lane.b.width ∧
        p.fractionWidth.toNat + 2 ≤ lane.a.width ∧
        lane.out.width = lane.a.width ∧ lane.out.binaryPoint = 0 ∧ lane.out.arithmeticType = 0)

def SwitchValid (s : SwitchState) : Prop := ∀ o, s.overflow = some o → o ≤ 2

theorem initial_switch_valid : SwitchValid ({} : SwitchState) := by
  intro o h
  cases h

theorem selectSwitches_valid (s : SwitchState) (ty q ov op : Int) (_h : SwitchValid s) :
    SwitchValid (selectSwitches s ty q ov op) := by
  intro o ho
  by_cases h0 : ov = 0
  · simp [selectSwitches, h0] at ho
    omega
  · by_cases h1 : ov = 1
    · simp [selectSwitches, h1] at ho
      omega
    · by_cases h2 : ov = 2
      · simp [selectSwitches, h2] at ho
        omega
      · simp [selectSwitches, h0, h1, h2] at ho

/-- Discarded fields do not reach this result; every retained child output has
the source's positive width, binary-point bound and Boolean-format constraint. -/
theorem childFieldsAux_success (side : String) (index : Nat) (widths points types : List Int)
    (fields : List Field) (h : childFieldsAux side index widths points types = .ok fields) :
    FieldsValid fields := by
  induction widths generalizing index points types fields with
  | nil =>
      simp [childFieldsAux] at h
      subst fields
      intro f hf
      cases hf
  | cons w ws ih =>
      unfold childFieldsAux at h
      dsimp only at h
      split at h <;> (try simp only [bind, pure, Except.bind, Except.pure] at h) <;>
        try contradiction
      split at h <;> (try simp only [bind, pure, Except.bind, Except.pure, Functor.map, Except.map, MonadExceptOf.throw] at h) <;>
        try contradiction
      split at h <;> (try simp only [bind, pure, Except.bind, Except.pure, Functor.map, Except.map, MonadExceptOf.throw] at h) <;>
        try contradiction
      split at h <;> (try simp only [bind, pure, Except.bind, Except.pure, Functor.map, Except.map, MonadExceptOf.throw] at h) <;>
        try contradiction
      cases hrest : childFieldsAux side (index + 1) ws points.tail types.tail with
      | error e => simp [hrest] at h
      | ok rest =>
          simp only [hrest] at h
          have ht := ih (index + 1) points.tail types.tail rest hrest
          split at h
          · simp only [Except.ok.injEq] at h
            subst fields
            exact ht
          · simp only [Except.ok.injEq] at h
            subst fields
            intro field hf
            simp only [List.mem_cons] at hf
            cases hf with
            | inl he =>
                subst field
                unfold FieldValid
                simp_all
                omega
            | inr hm => exact ht field hm

theorem childFields_success (side : String) (widths points types : Expanded)
    (fields : List Field) (h : childFields side widths points types = .ok fields) :
    FieldsValid fields := by
  unfold childFields at h
  split at h <;> (try simp only [bind, pure, Except.bind, Except.pure, Functor.map, Except.map, MonadExceptOf.throw] at h) <;>
        try contradiction
  exact childFieldsAux_success side 0 _ _ _ _ h

/-- Every successful recursive lane step preserves the actual field lookups,
the source output formats, and the closed overflow-mode set. In particular,
neither scalar broadcast nor lane selectors introduce unproved routing. -/
theorem makeLanes_success (p : Params) (n : Normalized) (a b : List Field)
    (remaining start : Nat) (previous : SwitchState) (lanes : List Lane)
    (hprevious : SwitchValid previous)
    (h : makeLanes p n a b remaining start previous = .ok lanes) :
    lanes.length = remaining ∧
      ∀ lane ∈ lanes, LaneRouted a b lane ∧ LaneModeValid p lane ∧ lane.overflowMode ≤ 2 := by
  induction remaining generalizing start previous lanes with
  | zero =>
      simp [makeLanes] at h
      subst lanes
      exact ⟨rfl, by intro lane hm; cases hm⟩
  | succ remaining ih =>
      unfold makeLanes at h
      dsimp only at h
      cases hq : n.quantizations.values[start]? <;>
        simp only [hq, bind, pure, Except.bind, Except.pure] at h <;> try contradiction
      rename_i q
      generalize hswEq : selectSwitches previous (n.outTypes.values.getD start 0) q
        (n.overflows.values.getD start 0) (n.operations.values.getD start 0) = sw at h
      have hsw : SwitchValid sw := by
        rw [← hswEq]
        exact selectSwitches_valid previous (n.outTypes.values.getD start 0) q
          (n.overflows.values.getD start 0) (n.operations.values.getD start 0) hprevious
      cases hsub : sw.subtract <;>
        simp only [hsub] at h <;> try contradiction
      rename_i sub
      cases hsigned : sw.signed <;>
        simp only [hsigned] at h <;> try contradiction
      rename_i signed
      cases hnearest : sw.nearestAway <;>
        simp only [hnearest] at h <;> try contradiction
      rename_i nearest
      cases hoverflow : sw.overflow <;>
        simp only [hoverflow] at h <;> try contradiction
      rename_i overflow
      have himplementation : ¬ (p.implementation ≠ "behavioral HDL" ∧
          p.implementation ≠ "fabric core" ∧ p.implementation ≠ "DSP48 core") := by
        intro hbad
        simp only [ite_eq_left hbad] at h <;> contradiction
      simp only [ite_eq_right himplementation] at h
      have hlatency : ¬ p.latency < 0 := by
        intro hbad
        simp only [ite_eq_left hbad] at h <;> contradiction
      simp only [ite_eq_right hlatency] at h
      have hwidth : ¬ ((!p.floatingPoint &&
          decide (n.outWidths.values.getD start 0 ≤ 0)) = true) := by
        intro hbad
        simp only [ite_eq_left hbad] at h <;> contradiction
      simp only [ite_eq_right hwidth] at h
      have hpoint : ¬ ((!p.floatingPoint &&
          decide (n.outWidths.values.getD start 0 < n.outPoints.values.getD start 0)) = true) := by
        intro hbad
        simp only [ite_eq_left hbad] at h <;> contradiction
      simp only [ite_eq_right hpoint] at h
      cases hav : a[start % n.aCount]? <;>
        simp only [hav] at h <;> try contradiction
      rename_i av
      cases hbv : b[start % n.bCount]? <;>
        simp only [hbv] at h <;> try contradiction
      rename_i bv
      have hformat : ¬ ((p.floatingPoint &&
          (decide (p.fractionWidth < 2) || av.width != bv.width ||
            decide (av.width < p.fractionWidth.toNat + 2))) = true) := by
        intro hbad
        simp only [ite_eq_left hbad] at h <;> contradiction
      simp only [ite_eq_right hformat] at h
      cases htail : makeLanes p n a b remaining (start + 1) sw with
      | error e => simp [htail] at h
      | ok tail =>
          simp only [htail] at h
          have ht := ih (start + 1) sw tail hsw htail
          simp only [Except.ok.injEq] at h
          subst lanes
          constructor
          · simp [ht.1]
          · intro lane hlane
            simp only [List.mem_cons] at hlane
            cases hlane with
            | inr hm => exact ht.2 lane hm
            | inl he =>
                subst lane
                refine ⟨⟨hav, hbv⟩, ?_, hsw overflow hoverflow⟩
                cases hf : p.floatingPoint <;> simp_all [LaneModeValid]
                all_goals omega

/-- Facts needed by the public represented-circuit contract. No property here
is an environmental premise: successful resolver generation discharges it. -/
structure ConfigWellFormed (c : Config) : Prop where
  aFields : FieldsValid c.aFields
  bFields : FieldsValid c.bFields
  routing : ∀ lane ∈ c.lanes, LaneRouted c.aFields c.bFields lane
  outputWidth : ∀ lane ∈ c.lanes, 0 < lane.out.width
  outputBinaryPoint : ∀ lane ∈ c.lanes, lane.out.binaryPoint ≤ (lane.out.width : Int)
  outputType : ∀ lane ∈ c.lanes, lane.out.arithmeticType = 0 ∨ lane.out.arithmeticType = 1
  overflowMode : ∀ lane ∈ c.lanes, lane.overflowMode ≤ 2
  floating : c.floatingPoint = true → ∀ lane ∈ c.lanes,
    2 ≤ c.fractionWidth ∧ lane.a.width = lane.b.width ∧
      c.fractionWidth + 2 ≤ lane.a.width ∧ lane.out.width = lane.a.width ∧
      lane.out.binaryPoint = 0 ∧ lane.out.arithmeticType = 0
  pipelineDisabled : c.pipelineEnabled = false → c.pipeline = 0

theorem generate_success (p : Params) (n : Normalized) (c : Config)
    (h : generate p n = .ok c) : ConfigWellFormed c ∧ c.lanes.length = n.count := by
  unfold generate at h
  dsimp only at h
  split at h <;> (try simp only [bind, pure, Except.bind, Except.pure] at h) <;>
        try contradiction
  cases ha : childFields "a" n.aWidths n.aPoints n.aTypes <;>
    simp only [ha] at h <;> try contradiction
  rename_i a
  cases hb : childFields "b" n.bWidths n.bPoints n.bTypes <;>
    simp only [hb] at h <;> try contradiction
  rename_i b
  cases hlanes : makeLanes p n a b n.count 0 {} <;>
    simp only [hlanes] at h <;> try contradiction
  rename_i lanes
  have hva := childFields_success "a" _ _ _ a ha
  have hvb := childFields_success "b" _ _ _ b hb
  have hls := makeLanes_success p n a b n.count 0 {} lanes initial_switch_valid hlanes
  simp only [Except.ok.injEq] at h
  subst c
  refine ⟨?_, hls.1⟩
  constructor
  · exact hva
  · exact hvb
  · intro lane hl; exact (hls.2 lane hl).1
  · intro lane hl; exact (hls.2 lane hl).2.1.1
  · intro lane hl; exact (hls.2 lane hl).2.1.2.1
  · intro lane hl; exact (hls.2 lane hl).2.1.2.2.1
  · intro lane hl; exact (hls.2 lane hl).2.2
  · intro hf lane hl
    have hh := (hls.2 lane hl).2.1.2.2.2 hf
    refine ⟨?_, hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.1, hh.2.2.2.2.2⟩
    change 2 ≤ p.fractionWidth.toNat
    omega
  · intro hp
    change p.pipelineEnabled = false at hp
    simp [hp]

/-- Successful public initialization supplies the complete internal-wiring
invariant. The proof follows every earlier empty, return and error branch. -/
theorem resolveConfig_generated (raw : Params) (c : Config)
    (h : resolveConfig raw = .generated c) :
    ∃ n, normalize (floatSetup raw) = .ok n ∧ generate (floatSetup raw) n = .ok c := by
  unfold resolveConfig at h
  split at h <;> try contradiction
  rename_i opt hp
  cases opt with
  | none => contradiction
  | some n =>
    simp only [draw] at h
    split at h <;> try contradiction
    rename_i cfg hg
    cases h
    refine ⟨n, ?_, hg⟩
    unfold prepare at hp
    dsimp only at hp
    repeat' first | contradiction | split at hp
    · cases hp
    have extract (r : Except InitError Normalized) (h : r.map some = .ok (some n)) : r = .ok n := by
      cases r <;> simp [Except.map] at h ⊢
      exact h
    exact extract _ hp

theorem resolveConfig_wellFormed (raw : Params) (c : Config)
    (h : resolveConfig raw = .generated c) : ConfigWellFormed c := by
  obtain ⟨n, _, hg⟩ := resolveConfig_generated raw c h
  exact (generate_success _ _ _ hg).1

theorem expandParameter_denominator_positive (name : String) (v : Parameter)
    (count denominator : Nat) (complex : Bool) (expanded : Expanded)
    (h : expandParameter name v count denominator complex = .ok expanded) :
    0 < denominator := by
  by_cases hz : denominator = 0
  · simp [expandParameter, hz, bind, pure, Except.bind, Except.pure] at h
  · omega

/-- Normalization cannot silently generate a zero-lane circuit: the first
replication already requires a nonempty input-width vector. Its successful
final count is exactly the source's maximum input count, doubled if complex. -/
theorem normalize_fields (p : Params) (n : Normalized)
    (h : normalize p = .ok n) :
    (n.count = (if p.complex then 2 * componentCount p else componentCount p) ∧
      0 < componentCount p) ∧
    expandParameter "quantization" p.quantization (componentCount p)
      p.quantization.values.length p.complex = .ok n.quantizations := by
  dsimp only [normalize] at h
  cases haw : expandParameter "n_bits_a" p.nBitsA (maximum (aLengths p))
      p.nBitsA.values.length p.complex <;>
    simp only [haw, bind, pure, Except.bind, Except.pure] at h <;> try contradiction
  rename_i aw
  have hd := expandParameter_denominator_positive "n_bits_a" p.nBitsA
    (maximum (aLengths p)) p.nBitsA.values.length p.complex aw haw
  have ha : 0 < maximum (aLengths p) := by
    simp only [maximum, aLengths, List.foldl_cons, List.foldl_nil, Nat.zero_max]
    exact Nat.lt_of_lt_of_le hd
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
  have hc : 0 < componentCount p := Nat.lt_of_lt_of_le ha (Nat.le_max_left _ _)
  cases hap : expandParameter "bin_pt_a" p.binPtA (maximum (aLengths p))
      p.binPtA.values.length p.complex <;>
    simp only [hap] at h <;> try contradiction
  cases hat : expandParameter "type_a" p.typeA (maximum (aLengths p))
      p.typeA.values.length p.complex <;>
    simp only [hat] at h <;> try contradiction
  cases hbw : expandParameter "n_bits_b" p.nBitsB (maximum (bLengths p))
      p.nBitsB.values.length p.complex <;>
    simp only [hbw] at h <;> try contradiction
  cases hbp : expandParameter "bin_pt_b" p.binPtB (maximum (bLengths p))
      p.binPtB.values.length p.complex <;>
    simp only [hbp] at h <;> try contradiction
  cases hbt : expandParameter "type_b" p.typeB (maximum (bLengths p))
      p.typeB.values.length p.complex <;>
    simp only [hbt] at h <;> try contradiction
  cases how : expandParameter "n_bits_out" p.nBitsOut (max (maximum (aLengths p)) (maximum (bLengths p)))
      p.nBitsOut.values.length p.complex <;>
    simp only [how] at h <;> try contradiction
  cases hop : expandParameter "bin_pt_out" p.binPtOut (max (maximum (aLengths p)) (maximum (bLengths p)))
      p.binPtOut.values.length p.complex <;>
    simp only [hop] at h <;> try contradiction
  cases hot : expandParameter "type_out" p.typeOut (max (maximum (aLengths p)) (maximum (bLengths p)))
      p.typeOut.values.length p.complex <;>
    simp only [hot] at h <;> try contradiction
  cases hov : expandParameter "overflow" p.overflow (max (maximum (aLengths p)) (maximum (bLengths p)))
      p.overflow.values.length p.complex <;>
    simp only [hov] at h <;> try contradiction
  cases hom : expandParameter "opmode" p.opmode (max (maximum (aLengths p)) (maximum (bLengths p)))
      p.opmode.values.length p.complex <;>
    simp only [hom] at h <;> try contradiction
  cases hq : expandParameter "quantization" p.quantization (max (maximum (aLengths p)) (maximum (bLengths p)))
      p.quantization.values.length p.complex <;>
    simp only [hq] at h <;> try contradiction
  simp only [Except.ok.injEq] at h
  subst n
  exact ⟨⟨rfl, hc⟩, hq⟩

theorem normalize_success_count (p : Params) (n : Normalized)
    (h : normalize p = .ok n) :
    n.count = (if p.complex then 2 * componentCount p else componentCount p) ∧
      0 < componentCount p :=
  (normalize_fields p n h).1

/-- Every successful top-level drawing has a positive number of arithmetic
lanes. Empty placeholders and empty-vector errors are distinct outcomes. -/
theorem generated_lanes_nonempty (raw : Params) (c : Config)
    (h : resolveConfig raw = .generated c) : 0 < c.lanes.length := by
  obtain ⟨n, hn, hg⟩ := resolveConfig_generated raw c h
  have hcount := (generate_success _ _ _ hg).2
  have hnorm := normalize_success_count _ _ hn
  rw [hcount, hnorm.1]
  split <;> omega

/-- Successful source selection cannot contain a dangling input port. -/
theorem generated_lane_lookup (raw : Params) (c : Config)
    (h : resolveConfig raw = .generated c) (lane : Lane) (hl : lane ∈ c.lanes) :
    c.aFields[lane.aSource]? = some lane.a ∧ c.bFields[lane.bSource]? = some lane.b :=
  (resolveConfig_wellFormed raw c h).routing lane hl

theorem generated_lane_index_bounds (raw : Params) (c : Config)
    (h : resolveConfig raw = .generated c) (lane : Lane) (hl : lane ∈ c.lanes) :
    lane.aSource < c.aFields.length ∧ lane.bSource < c.bFields.length := by
  have hr := generated_lane_lookup raw c h lane hl
  constructor
  · by_cases hn : lane.aSource < c.aFields.length
    · exact hn
    · have he : c.aFields[lane.aSource]? = none := List.getElem?_eq_none (by omega)
      rw [he] at hr
      cases hr.1
  · by_cases hn : lane.bSource < c.bFields.length
    · exact hn
    · have he : c.bFields[lane.bSource]? = none := List.getElem?_eq_none (by omega)
      rw [he] at hr
      cases hr.2

theorem generated_output_width_positive (raw : Params) (c : Config)
    (h : resolveConfig raw = .generated c) (lane : Lane) (hl : lane ∈ c.lanes) :
    0 < lane.out.width := (resolveConfig_wellFormed raw c h).outputWidth lane hl

theorem generated_float_format (raw : Params) (c : Config)
    (h : resolveConfig raw = .generated c) (hf : c.floatingPoint = true)
    (lane : Lane) (hl : lane ∈ c.lanes) :
    (FloatFormat.mk (lane.a.width - c.fractionWidth) c.fractionWidth).Valid := by
  have hv := (resolveConfig_wellFormed raw c h).floating hf lane hl
  change 2 ≤ lane.a.width - c.fractionWidth ∧ 2 ≤ c.fractionWidth
  omega

theorem valid_codes (name : String) (limit : Int) (v : Parameter) :
    modeError name limit v = none ↔ ∀ x ∈ v.values, 0 ≤ x ∧ x ≤ limit := by
  simp [modeError, List.findIdx?_eq_none_iff]

theorem discard_not_admissible (v : Parameter) (name : String) (h : (9:Int) ∈ v.values) :
    modeError name 2 v ≠ none := by
  intro hv
  have bad := ((valid_codes _ _ _).mp hv 9 h).2
  omega

theorem expand_full_vector (name : String) (v : Parameter) (h : v.values.length ≠ 0)
    (complex : Bool) :
    expandParameter name v v.values.length v.values.length complex =
      .ok ⟨if complex then duplicateRow v.values else v.values, 1⟩ := by
  cases complex <;>
    simp [expandParameter, h, Nat.div_self (Nat.pos_of_ne_zero h), List.replicate_succ,
      pure, Except.pure]

theorem expand_scalar (name : String) (x : Int) (count : Nat) (complex : Bool) :
    expandParameter name (scalar x) count 1 complex =
      .ok ⟨if complex then duplicateRow (List.replicate count x) else List.replicate count x, 1⟩ := by
  have rep : (List.replicate count [x]).flatten = List.replicate count x := by
    induction count with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, ih]
  cases complex <;> simp [expandParameter, scalar, rep, pure, Except.pure] <;> omega

theorem normalized_quantization (p : Params) (n : Normalized)
    (h : normalize p = .ok n) :
    expandParameter "quantization" p.quantization (componentCount p)
      p.quantization.values.length p.complex = .ok n.quantizations :=
  (normalize_fields p n h).2

end Casper.BusAddsubFamily
