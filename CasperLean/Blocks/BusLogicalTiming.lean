import CasperLean.Core.Netlist

/-!
The temporal component of the represented `bus_logical` circuit interpreter.
`pipeline` executes registers by folding over their actual state at each clock,
then composing the requested number of registers.  Its independent contract
selects an indexed event from an input-side history.  This module makes no claim
about `Netlist.run`, vendor execution, or a physical meaning for `Option.none`.
-/
namespace Casper.BusLogical

open Casper.HW

/-- A finite prefix includes both clock zero and the requested final clock. -/
def finiteStream {α : Type} (data : Nat → α) (T : Nat) : Array α :=
  (List.range (T + 1)).toArray.map data

@[simp] theorem finiteStream_size {α : Type} (data : Nat → α) (T : Nat) :
    (finiteStream data T).size = T + 1 := by simp [finiteStream]

@[simp] theorem finiteStream_at {α : Type} (data : Nat → α) (T t : Nat)
    (ht : t ≤ T) : (finiteStream data T)[t]? = some (data t) := by
  simp [finiteStream, show t < T + 1 by omega]

/-- Executable register: output the old state, then conditionally capture data.
The enable at clock `t` controls the transition to clock `t+1`. -/
def runRegister {α : Type} (initial : α) (data : Array α)
    (en : Nat → Bool) (T : Nat) : Array α :=
  ((List.range (T + 1)).foldl (fun (acc : α × Array α) t =>
    (if en t then data[t]?.getD initial else acc.1, acc.2.push acc.1))
      (initial, #[])).2

/-- Operational cascade of registers with common enable. At latency zero the
input prefix is passed through and enable has no effect. -/
def runPipeline {α : Type} (L : Nat) (initial : α) (data : Nat → α)
    (en : Nat → Bool) (T : Nat) : Array α :=
  (List.range L).foldl (fun acc _ => runRegister initial acc en T)
    (finiteStream data T)

/-- Public typed pipeline used by the family circuit interpreter. -/
def pipeline (L : Nat) (initial : Option TV) (data : Nat → Option TV)
    (en : Nat → Bool) (T : Nat) : Array (Option TV) :=
  runPipeline L initial data en T

/-- Independent input-side sequence, newest admitted event first. A missing
payload can be an admitted event; it is distinct from an unfilled register. -/
def history {α : Type} (data : Nat → α) (en : Nat → Bool) : Nat → List α
  | 0 => []
  | t + 1 => if en t then data t :: history data en t else history data en t

/-- Number of actual service events strictly before the observation clock. -/
def serviceCount (en : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => serviceCount en t + if en t then 1 else 0

/-- Public event-indexed specification, independent of register execution. -/
def outputAt {α : Type} (L : Nat) (initial : α) (data : Nat → α)
    (en : Nat → Bool) (t : Nat) : α :=
  if L = 0 then data t else (history data en t)[L - 1]?.getD initial

/-- Event identity is independent of payload, including equal or absent data.
`none` means startup, while `some n` identifies the input event at clock `n`. -/
def origin (L : Nat) (en : Nat → Bool) (t : Nat) : Option Nat :=
  if L = 0 then some t else (history id en t)[L - 1]?

theorem outputAt_step {α : Type} (L : Nat) (initial : α) (data : Nat → α)
    (en : Nat → Bool) (t : Nat) :
    outputAt (L + 1) initial data en (t + 1) =
      if en t then outputAt L initial data en t
      else outputAt (L + 1) initial data en t := by
  cases he : en t
  · simp [outputAt, history, he]
  · cases L <;> simp [outputAt, history, he]

private def registerState {α : Type} (initial : α) (data : Array α)
    (en : Nat → Bool) : Nat → α
  | 0 => initial
  | t + 1 => if en t then data[t]?.getD initial else registerState initial data en t

private theorem fold_states {α : Type} (state : Nat → α) (step : Nat → α → α)
    (hstep : ∀ t, step t (state t) = state (t + 1)) (n : Nat) :
    (List.range n).foldl (fun (acc : α × Array α) t =>
      (step t acc.1, acc.2.push acc.1)) (state 0, #[]) =
        (state n, (List.range n).toArray.map state) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, hstep]
    congr 1
    apply Array.toList_inj.mp
    simp

private theorem runRegister_eq {α : Type} (initial : α) (data : Array α)
    (en : Nat → Bool) (T : Nat) :
    runRegister initial data en T = finiteStream (registerState initial data en) T := by
  have h := fold_states (registerState initial data en)
    (fun t st => if en t then data[t]?.getD initial else st) (fun _ => rfl) (T + 1)
  exact congrArg Prod.snd h

theorem runPipeline_succ {α : Type} (L : Nat) (initial : α) (data : Nat → α)
    (en : Nat → Bool) (T : Nat) :
    runPipeline (L + 1) initial data en T =
      runRegister initial (runPipeline L initial data en T) en T := by
  simp [runPipeline, List.range_succ, List.foldl_append]

/-- The operational register cascade satisfies the independent history
specification at every clock in every finite prefix. No output hypothesis. -/
theorem runPipeline_at {α : Type} (L : Nat) (initial : α) (data : Nat → α)
    (en : Nat → Bool) (T t : Nat) (ht : t ≤ T) :
    (runPipeline L initial data en T)[t]? = some (outputAt L initial data en t) := by
  induction L generalizing t with
  | zero => simpa [runPipeline, outputAt] using finiteStream_at data T t ht
  | succ L ih =>
    rw [runPipeline_succ, runRegister_eq, finiteStream_at _ T t ht]
    congr 1
    have hstate : ∀ s ≤ T,
        registerState initial (runPipeline L initial data en T) en s =
          outputAt (L + 1) initial data en s := by
      intro s hs
      induction s with
      | zero => simp [registerState, outputAt, history]
      | succ s hsih =>
        rw [registerState, outputAt_step]
        have hp := ih s (by omega)
        rw [hp]
        cases he : en s <;> simp [hsih (by omega)]
    exact hstate t ht

theorem runPipeline_size {α : Type} (L : Nat) (initial : α) (data : Nat → α)
    (en : Nat → Bool) (T : Nat) :
    (runPipeline L initial data en T).size = T + 1 := by
  cases L with
  | zero => simp [runPipeline]
  | succ L => rw [runPipeline_succ, runRegister_eq]; simp

theorem pipeline_at (L : Nat) (initial : Option TV) (data : Nat → Option TV)
    (en : Nat → Bool) (T t : Nat) (ht : t ≤ T) :
    (pipeline L initial data en T)[t]?.getD none = outputAt L initial data en t := by
  simp [pipeline, runPipeline_at L initial data en T t ht]

theorem pipeline_size (L : Nat) (initial : Option TV) (data : Nat → Option TV)
    (en : Nat → Bool) (T : Nat) : (pipeline L initial data en T).size = T + 1 :=
  runPipeline_size L initial data en T

@[simp] theorem pipeline_zero (initial : Option TV) (data : Nat → Option TV)
    (en : Nat → Bool) (T : Nat) : pipeline 0 initial data en T = finiteStream data T := rfl

theorem history_length {α : Type} (data : Nat → α) (en : Nat → Bool) (t : Nat) :
    (history data en t).length = serviceCount en t := by
  induction t with
  | zero => rfl
  | succ t ih => cases he : en t <;> simp [history, serviceCount, he, ih]

theorem serviceCount_mono (en : Nat → Bool) {s t : Nat} (hst : s ≤ t) :
    serviceCount en s ≤ serviceCount en t := by
  induction t with
  | zero =>
    have hs : s = 0 := by omega
    simp [hs]
  | succ t ih =>
    by_cases h : s ≤ t
    · have hh := ih h
      cases he : en t <;> simp [serviceCount, he] <;> omega
    · have hs : s = t + 1 := by omega
      simp [hs]

@[simp] theorem serviceCount_always (t : Nat) : serviceCount (fun _ => true) t = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [serviceCount, ih]

theorem history_map {α : Type} (data : Nat → α) (en : Nat → Bool) (t : Nat) :
    history data en t = (history id en t).map data := by
  induction t with
  | zero => rfl
  | succ t ih => cases he : en t <;> simp [history, he, ih]

theorem outputAt_origin {α : Type} (L : Nat) (initial : α) (data : Nat → α)
    (en : Nat → Bool) (t : Nat) :
    outputAt L initial data en t =
      match origin L en t with | none => initial | some n => data n := by
  by_cases hL : L = 0
  · simp [outputAt, origin, hL]
  · rw [outputAt, ite_eq_right hL, history_map]
    simp only [List.getElem?_map]
    cases h : (history id en t)[L - 1]? <;> simp [origin, hL, h]

theorem origin_mem (en : Nat → Bool) (t n : Nat) :
    n ∈ history id en t ↔ n < t ∧ en n = true := by
  induction t with
  | zero => simp [history]
  | succ t ih =>
    cases he : en t
    · simp only [history, he, Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · intro h; exact ⟨by omega, h.2⟩
      · rintro ⟨hn, he'⟩
        have hne : n ≠ t := by intro h; subst n; simp [he] at he'
        exact ⟨by omega, he'⟩
    · simp only [history, he, ↓reduceIte, id_eq, List.mem_cons, ih]
      constructor
      · rintro (rfl | h)
        · exact ⟨by omega, he⟩
        · exact ⟨by omega, h.2⟩
      · rintro ⟨hn, he'⟩
        by_cases h : n = t
        · exact Or.inl h
        · exact Or.inr ⟨by omega, he'⟩

theorem history_nodup (en : Nat → Bool) (t : Nat) : (history id en t).Nodup := by
  induction t with
  | zero => simp [history]
  | succ t ih =>
    cases he : en t
    · simpa [history, he] using ih
    · simp [history, he, List.nodup_cons, origin_mem, ih]

/-- Exact position of every admitted clock event, with no payload premise. -/
theorem history_identity {α : Type} (data : Nat → α) (en : Nat → Bool) (n t : Nat)
    (hnt : n < t) (hen : en n = true) :
    (history data en t)[serviceCount en t - serviceCount en (n + 1)]? = some (data n) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hnt' : n < t
    · have hp := ih hnt'
      have hc := serviceCount_mono en (show n + 1 ≤ t by omega)
      cases he : en t
      · simpa [history, serviceCount, he] using hp
      · have hi : serviceCount en t + 1 - serviceCount en (n + 1) =
            (serviceCount en t - serviceCount en (n + 1)) + 1 := by omega
        simp only [history, he, ↓reduceIte]
        rw [show serviceCount en (t + 1) = serviceCount en t + 1 by simp [serviceCount, he], hi]
        simpa using hp
    · have h : n = t := by omega
      subst n
      simp [history, hen]

/-- Complete input-event characterization, including exactly how much service
has occurred since admission. Equal payloads do not weaken this identity. -/
theorem origin_eq_some_iff (L : Nat) (hL : 0 < L) (en : Nat → Bool) (t n : Nat) :
    origin L en t = some n ↔
      n < t ∧ en n = true ∧ serviceCount en t = serviceCount en (n + 1) + (L - 1) := by
  have hL0 : L ≠ 0 := by omega
  simp only [origin, hL0, ↓reduceIte]
  constructor
  · intro h
    have hm := (origin_mem en t n).mp (List.mem_of_getElem? h)
    have hi := history_identity id en n t hm.1 hm.2
    have hb := (List.getElem?_eq_some_iff.mp h).1
    have hindex : L - 1 = serviceCount en t - serviceCount en (n + 1) :=
      (List.Nodup.getElem?_inj hb (history_nodup en t)).mp (h.trans hi.symm)
    have hc := serviceCount_mono en (show n + 1 ≤ t by omega)
    exact ⟨hm.1, hm.2, by omega⟩
  · rintro ⟨hnt, hen, hservice⟩
    have h := history_identity id en n t hnt hen
    have hi : serviceCount en t - serviceCount en (n + 1) = L - 1 := by omega
    simpa [hi] using h

theorem origin_startup (L : Nat) (hL : 0 < L) (en : Nat → Bool) (t : Nat) :
    origin L en t = none ↔ serviceCount en t < L := by
  simp [origin, show L ≠ 0 by omega, history_length]; omega

theorem pipeline_startup (L : Nat) (hL : 0 < L) (initial : Option TV)
    (data : Nat → Option TV) (en : Nat → Bool) (T t : Nat) (ht : t ≤ T)
    (hfill : serviceCount en t < L) :
    (pipeline L initial data en T)[t]?.getD none = initial := by
  rw [pipeline_at L initial data en T t ht, outputAt_origin,
    (origin_startup L hL en t).mpr hfill]

theorem pipeline_hold (L : Nat) (hL : 0 < L) (initial : Option TV)
    (data : Nat → Option TV) (en : Nat → Bool) (T t : Nat) (ht : t + 1 ≤ T)
    (he : en t = false) :
    (pipeline L initial data en T)[t + 1]?.getD none =
      (pipeline L initial data en T)[t]?.getD none := by
  rw [pipeline_at L initial data en T (t + 1) ht,
    pipeline_at L initial data en T t (by omega)]
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
  rw [outputAt_step, he]
  rfl

/-- Every actual stage is initialized, including stages whose final output has
not filled. Stage zero denotes the combinational data prefix. -/
theorem pipeline_stage_initial (k : Nat) (initial : Option TV)
    (data : Nat → Option TV) (en : Nat → Bool) (T : Nat) :
    (pipeline (k + 1) initial data en T)[0]?.getD none = initial := by
  rw [pipeline_at (k + 1) initial data en T 0 (by omega)]
  simp [outputAt, history]

/-- All stages update simultaneously from their preceding stage's old value;
disabled clocks hold each stage. This describes the entire pipeline state. -/
theorem pipeline_stage_transition (k : Nat) (initial : Option TV)
    (data : Nat → Option TV) (en : Nat → Bool) (T t : Nat) (ht : t + 1 ≤ T) :
    (pipeline (k + 1) initial data en T)[t + 1]?.getD none =
      if en t then (pipeline k initial data en T)[t]?.getD none
      else (pipeline (k + 1) initial data en T)[t]?.getD none := by
  rw [pipeline_at (k + 1) initial data en T (t + 1) ht,
    pipeline_at k initial data en T t (by omega),
    pipeline_at (k + 1) initial data en T t (by omega)]
  exact outputAt_step k initial data en t

theorem pipeline_origin (L : Nat) (initial : Option TV) (data : Nat → Option TV)
    (en : Nat → Bool) (T t n : Nat) (ht : t ≤ T) (ho : origin L en t = some n) :
    (pipeline L initial data en T)[t]?.getD none = data n := by
  rw [pipeline_at L initial data en T t ht, outputAt_origin, ho]

/-- No admitted event can be emitted at two different service counts. Repeated
wall-clock observations during a stall are holds, not duplicate emissions. -/
theorem origin_no_service_duplication (L : Nat) (hL : 0 < L) (en : Nat → Bool)
    (n s t : Nat) (hs : origin L en s = some n) (ht : origin L en t = some n) :
    serviceCount en s = serviceCount en t := by
  have a := (origin_eq_some_iff L hL en s n).mp hs
  have b := (origin_eq_some_iff L hL en t n).mp ht
  omega

/-- Strictly later service emissions contain strictly later admitted events. -/
theorem origin_service_order (L : Nat) (hL : 0 < L) (en : Nat → Bool)
    (a b s t : Nat) (hs : origin L en s = some a) (ht : origin L en t = some b)
    (hst : serviceCount en s < serviceCount en t) : a < b := by
  have ha := (origin_eq_some_iff L hL en s a).mp hs
  have hb := (origin_eq_some_iff L hL en t b).mp ht
  by_contra h
  have hc := serviceCount_mono en (show b + 1 ≤ a + 1 by omega)
  omega

theorem origin_clock_order (L : Nat) (hL : 0 < L) (en : Nat → Bool)
    (a b s t : Nat) (hs : origin L en s = some a) (ht : origin L en t = some b)
    (hst : s ≤ t) : a ≤ b := by
  have ha := (origin_eq_some_iff L hL en s a).mp hs
  have hb := (origin_eq_some_iff L hL en t b).mp ht
  have hstc := serviceCount_mono en hst
  by_contra h
  have hc := serviceCount_mono en (show b + 1 ≤ a by omega)
  have hsuc : serviceCount en (a + 1) = serviceCount en a + 1 := by simp [serviceCount, ha.2.1]
  omega

/-- Sufficient input-side service cannot skip an intermediate service count. -/
theorem serviceCount_reaches (en : Nat → Bool) (n k T : Nat) (hnT : n ≤ T)
    (hc : serviceCount en n + k ≤ serviceCount en T) :
    ∃ t, n ≤ t ∧ t ≤ T ∧ serviceCount en t = serviceCount en n + k := by
  induction T with
  | zero =>
    have hn : n = 0 := by omega
    have hk : k = 0 := by simpa [hn, serviceCount] using hc
    exact ⟨0, by omega, by omega, by simp [hn, hk]⟩
  | succ T ih =>
    by_cases hn : n ≤ T
    · by_cases hprev : serviceCount en n + k ≤ serviceCount en T
      · obtain ⟨t, hnt, htT, hct⟩ := ih hn hprev
        exact ⟨t, hnt, by omega, hct⟩
      · refine ⟨T + 1, hnT, Nat.le_refl _, ?_⟩
        cases he : en T <;> simp [serviceCount, he] at hc ⊢ <;> omega
    · have heq : n = T + 1 := by omega
      have hk : k = 0 := by rw [heq] at hc; omega
      exact ⟨T + 1, by omega, Nat.le_refl _, by simp [heq, hk]⟩

/-- Every admitted input is delivered once enough later service events occur;
the conclusion identifies the event even if its payload equals other inputs. -/
theorem origin_progress (L : Nat) (hL : 0 < L) (en : Nat → Bool) (n T : Nat)
    (hnT : n + 1 ≤ T) (hen : en n = true)
    (hc : serviceCount en (n + 1) + (L - 1) ≤ serviceCount en T) :
    ∃ t, n < t ∧ t ≤ T ∧ origin L en t = some n := by
  obtain ⟨t, hnt, htT, hcount⟩ := serviceCount_reaches en (n + 1) (L - 1) T hnT hc
  exact ⟨t, by omega, htT, (origin_eq_some_iff L hL en t n).mpr ⟨by omega, hen, hcount⟩⟩

theorem pipeline_progress (L : Nat) (hL : 0 < L) (initial : Option TV)
    (data : Nat → Option TV) (en : Nat → Bool) (n T : Nat)
    (hnT : n + 1 ≤ T) (hen : en n = true)
    (hc : serviceCount en (n + 1) + (L - 1) ≤ serviceCount en T) :
    ∃ t, n < t ∧ t ≤ T ∧ origin L en t = some n ∧
      (pipeline L initial data en T)[t]?.getD none = data n := by
  obtain ⟨t, hnt, htT, ho⟩ := origin_progress L hL en n T hnT hen hc
  exact ⟨t, hnt, htT, ho, pipeline_origin L initial data en T t n htT ho⟩

theorem pipeline_progress_present (L : Nat) (hL : 0 < L) (initial : Option TV)
    (data : Nat → Option TV) (en : Nat → Bool) (n T : Nat) (v : TV)
    (hnT : n + 1 ≤ T) (hen : en n = true) (hv : data n = some v)
    (hc : serviceCount en (n + 1) + (L - 1) ≤ serviceCount en T) :
    ∃ t, n < t ∧ t ≤ T ∧ origin L en t = some n ∧
      (pipeline L initial data en T)[t]?.getD none = some v := by
  obtain ⟨t, hnt, htT, ho, hout⟩ := pipeline_progress L hL initial data en n T hnT hen hc
  exact ⟨t, hnt, htT, ho, hout.trans hv⟩

/-- Unbounded input-side service; no output behavior is assumed. -/
def FairService (en : Nat → Bool) : Prop := ∀ k, ∃ T, k ≤ serviceCount en T

theorem origin_eventual (L : Nat) (hL : 0 < L) (en : Nat → Bool)
    (hf : FairService en) (n : Nat) (hen : en n = true) :
    ∃ t, n < t ∧ origin L en t = some n := by
  obtain ⟨T, hT⟩ := hf (serviceCount en (n + 1) + (L - 1))
  have hm := serviceCount_mono en (Nat.le_max_left T (n + 1))
  obtain ⟨t, hnt, _, ho⟩ := origin_progress L hL en n (max T (n + 1))
    (Nat.le_max_right _ _) hen (by omega)
  exact ⟨t, hnt, ho⟩

/-- Arbitrarily long execution is represented by consistent finite prefixes;
under unbounded input-side service every admitted event has a delivery prefix. -/
theorem pipeline_eventual (L : Nat) (hL : 0 < L) (initial : Option TV)
    (data : Nat → Option TV) (en : Nat → Bool) (hf : FairService en)
    (n : Nat) (hen : en n = true) :
    ∃ t, n < t ∧ origin L en t = some n ∧
      (pipeline L initial data en t)[t]?.getD none = data n := by
  obtain ⟨t, hnt, ho⟩ := origin_eventual L hL en hf n hen
  exact ⟨t, hnt, ho, pipeline_origin L initial data en t t n (by omega) ho⟩

theorem pipeline_productive (L : Nat) (initial : Option TV) (v : TV) :
    (pipeline L initial (fun _ => some v) (fun _ => true) L)[L]?.getD none = some v := by
  by_cases hL : L = 0
  · simp [hL, pipeline, runPipeline, finiteStream]
  · have ho : origin L (fun _ => true) L = some 0 := by
      apply (origin_eq_some_iff L (by omega) _ _ _).mpr
      simp only [serviceCount_always]
      exact ⟨by omega, by trivial, by omega⟩
    exact pipeline_origin L initial (fun _ => some v) (fun _ => true) L L 0 (by omega) ho

/-- Legal nonzero delivery is possible for every latency and positive output
width. Thus the temporal domain is not limited to zero or never-serviced data. -/
theorem pipeline_nonzero_witness (L : Nat) (ty : Ty) (hw : 0 < ty.w) :
    (1 : Nat) < 2 ^ ty.w ∧
    (pipeline L (some ⟨ty, 0⟩) (fun _ => some ⟨ty, 1⟩) (fun _ => true) L)[L]?.getD none =
      some ⟨ty, 1⟩ := by
  exact ⟨Nat.one_lt_two_pow (by omega), pipeline_productive L (some ⟨ty, 0⟩) ⟨ty, 1⟩⟩

/-- The continuously serviced case has exact clock latency, with no missing
startup event and no off-by-one shift. The statement also includes latency zero. -/
theorem origin_always (L t : Nat) :
    origin L (fun _ => true) t = if L ≤ t then some (t - L) else none := by
  by_cases hL : L = 0
  · simp [origin, hL]
  · by_cases hLt : L ≤ t
    · rw [ite_eq_left hLt]
      apply (origin_eq_some_iff L (by omega) _ _ _).mpr
      simp only [serviceCount_always]
      exact ⟨by omega, by trivial, by omega⟩
    · rw [ite_eq_right hLt]
      exact (origin_startup L (by omega) _ t).mpr (by simpa using Nat.lt_of_not_ge hLt)

theorem pipeline_clocked (L : Nat) (initial : Option TV) (data : Nat → Option TV)
    (T t : Nat) (ht : t ≤ T) :
    (pipeline L initial data (fun _ => true) T)[t]?.getD none =
      if L ≤ t then data (t - L) else initial := by
  rw [pipeline_at L initial data (fun _ => true) T t ht, outputAt_origin, origin_always]
  split_ifs <;> rfl

theorem always_fair : FairService (fun _ => true) := by
  intro k
  exact ⟨k, by simp⟩

/-- Every state/output invariant supplied on the initial word and input prefix
is retained. No invariant about an implementation output is a premise. -/
theorem outputAt_preserves {α : Type} (P : α → Prop) (L : Nat) (initial : α)
    (data : Nat → α) (en : Nat → Bool) (t : Nat) (hi : P initial)
    (hd : ∀ s ≤ t, P (data s)) : P (outputAt L initial data en t) := by
  induction t generalizing L with
  | zero =>
    cases L
    · exact hd 0 (by omega)
    · exact hi
  | succ t ih =>
    cases L with
    | zero => exact hd (t + 1) (by omega)
    | succ L =>
      rw [outputAt_step]
      split_ifs <;> apply ih <;> intro s hs <;> exact hd s (by omega)

theorem pipeline_preserves (P : Option TV → Prop) (L : Nat) (initial : Option TV)
    (data : Nat → Option TV) (en : Nat → Bool) (T t : Nat) (ht : t ≤ T)
    (hi : P initial) (hd : ∀ s ≤ t, P (data s)) :
    P ((pipeline L initial data en T)[t]?.getD none) := by
  rw [pipeline_at L initial data en T t ht]
  exact outputAt_preserves P L initial data en t hi hd

/-- Present legal data yields a present initialized or delivered word at every
clock, even when enables stall forever. Delivery of an admitted event has the
separate input-service hypotheses in `pipeline_progress`. -/
theorem pipeline_present (L : Nat) (initial : TV) (data : Nat → Option TV)
    (en : Nat → Bool) (T t : Nat) (ht : t ≤ T)
    (hd : ∀ s ≤ t, ∃ v, data s = some v) :
    ∃ v, (pipeline L (some initial) data en T)[t]?.getD none = some v := by
  exact pipeline_preserves (fun x => ∃ v, x = some v) L (some initial) data en T t ht
    ⟨initial, rfl⟩ hd

/-- Different finite horizons agree wherever they both represent a clock. -/
theorem pipeline_prefix (L : Nat) (initial : Option TV) (data : Nat → Option TV)
    (en : Nat → Bool) (T U t : Nat) (ht : t ≤ T) (hu : t ≤ U) :
    (pipeline L initial data en T)[t]?.getD none =
      (pipeline L initial data en U)[t]?.getD none := by
  rw [pipeline_at L initial data en T t ht, pipeline_at L initial data en U t hu]

theorem history_congr {α : Type} (data data' : Nat → α) (en en' : Nat → Bool)
    (t : Nat) (hd : ∀ s < t, data s = data' s) (he : ∀ s < t, en s = en' s) :
    history data en t = history data' en' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [history, history, he t (by omega), hd t (by omega),
      ih (by intro s hs; apply hd s; omega) (by intro s hs; apply he s; omega)]

/-- Later data and controls cannot alter an already represented output. -/
theorem pipeline_input_prefix (L : Nat) (initial : Option TV)
    (data data' : Nat → Option TV) (en en' : Nat → Bool) (T U t : Nat)
    (ht : t ≤ T) (hu : t ≤ U) (hd : ∀ s ≤ t, data s = data' s)
    (he : ∀ s < t, en s = en' s) :
    (pipeline L initial data en T)[t]?.getD none =
      (pipeline L initial data' en' U)[t]?.getD none := by
  rw [pipeline_at L initial data en T t ht, pipeline_at L initial data' en' U t hu]
  unfold outputAt
  rw [hd t (by omega), history_congr data data' en en' t
    (by intro s hs; exact hd s (by omega)) he]

/-- Optional data does not erase event identity: two equal payloads are still
two distinct events and are delivered at distinct service counts. -/
theorem equal_payload_origins (v : TV) :
    origin 1 (fun _ => true) 1 = some 0 ∧
    origin 1 (fun _ => true) 2 = some 1 ∧
    (pipeline 1 (some ⟨v.ty, 0⟩) (fun _ => some v) (fun _ => true) 2)[1]?.getD none = some v ∧
    (pipeline 1 (some ⟨v.ty, 0⟩) (fun _ => some v) (fun _ => true) 2)[2]?.getD none = some v := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · exact pipeline_origin 1 _ _ _ 2 1 0 (by omega) (by decide)
  · exact pipeline_origin 1 _ _ _ 2 2 1 (by omega) (by decide)

/-- A stall before the first admission retains initialization; the next
admitted event is clock one, irrespective of the unadmitted clock-zero data. -/
theorem stall_witness (initial a b : TV) :
    origin 1 (fun t => decide (t = 1)) 1 = none ∧
    origin 1 (fun t => decide (t = 1)) 2 = some 1 ∧
    (pipeline 1 (some initial) (fun t => some (if t = 0 then a else b))
      (fun t => decide (t = 1)) 2)[1]?.getD none = some initial ∧
    (pipeline 1 (some initial) (fun t => some (if t = 0 then a else b))
      (fun t => decide (t = 1)) 2)[2]?.getD none = some b := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · exact pipeline_startup 1 (by omega) _ _ _ 2 1 (by omega) (by decide)
  · simpa using pipeline_origin 1 (some initial)
      (fun t => some (if t = 0 then a else b)) (fun t => decide (t = 1)) 2 2 1
      (by omega) (by decide)

/-- An admitted missing payload has an origin, unlike startup. Option absence
is an explicit software-model value, not an inferred physical validity pin. -/
theorem missing_payload_witness (ty : Ty) :
    origin 1 (fun _ => true) 0 = none ∧ origin 1 (fun _ => true) 1 = some 0 ∧
    (pipeline 1 (some ⟨ty, 0⟩) (fun _ => none) (fun _ => true) 1)[0]?.getD none = some ⟨ty, 0⟩ ∧
    (pipeline 1 (some ⟨ty, 0⟩) (fun _ => none) (fun _ => true) 1)[1]?.getD none = none := by
  exact ⟨by decide, by decide, pipeline_stage_initial 0 _ _ _ 1,
    pipeline_origin 1 _ _ _ 1 1 0 (by omega) (by decide)⟩

theorem zero_latency_disabled (data : Nat → Option TV) (T t : Nat) (ht : t ≤ T) :
    (pipeline 0 none data (fun _ => false) T)[t]?.getD none = data t := by
  rw [pipeline_at 0 none data (fun _ => false) T t ht]
  rfl

end Casper.BusLogical
