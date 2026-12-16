import CasperLean.Core.Ports
import CasperLean.Blocks.SpeadUnpackMachine

/-! Independent history contract. The specification retains the complete ordered
list of captured source events and an unbounded payload-service count. It does
not call run, step, updateController, observe, or the executable register bank.
The controller recurrence below is the public header-service scheduling rule;
the finite register model is connected to this history by induction. -/
namespace Casper.Blocks.SpeadUnpack

def delayed {α : Type} (zero : α) : Nat → (Nat → α) → Nat → α
  | 0, signal, t => signal t
  | _ + 1, _, 0 => zero
  | d + 1, signal, t + 1 => delayed zero d signal t

def rawHistory (u : Nat → Input) (t : Nat) : RawStage := ⟨u t, some t⟩
def previousInput (u : Nat → Input) : Nat → RawStage := delayed default 1 (rawHistory u)

structure Ledger where
  armed : Bool := false
  consumed : Nat := 0
  wasBusy : Bool := false
  events : List Tagged := []
  payloadServices : Nat := 0
  deriving Inhabited

def headerBusy (c : Config) (l : Ledger) : Bool :=
  l.armed && decide (l.consumed < c.headerLimit)

def headerDone (c : Config) (l : Ledger) : Bool := l.wasBusy && !(headerBusy c l)

def headerService (c : Config) (u : Nat → Input) (t : Nat) (l : Ledger) : Bool :=
  headerBusy c l && (previousInput u t).sample.valid

def rearm (u : Nat → Input) (t : Nat) : Bool :=
  (previousInput u t).sample.eof && !(u t).eof

def ledger (c : Config) (u : Nat → Input) : Nat → Ledger
  | 0 => ⟨false, 0, false, [], 0⟩
  | t + 1 =>
    let l := ledger c u t
    { armed := if headerDone c l then false else if rearm u t then true else l.armed
      consumed := if rearm u t then 0 else if headerService c u t l then l.consumed + 1 else l.consumed
      wasBusy := headerBusy c l
      events := if headerService c u t l then (previousInput u t).word :: l.events else l.events
      payloadServices := if headerBusy c l then 0 else
        l.payloadServices + (if (previousInput u t).sample.valid then 1 else 0) }

def eventAt (c : Config) (u : Nat → Input) (t j : Nat) : Tagged :=
  ((ledger c u t).events[j]?).getD default

def fieldHistory (c : Config) (u : Nat → Input) (t : Nat) (j : Fin c.itemCount) : Field :=
  lowField c (eventAt c u t (c.itemCount - 1 - j.val))

def mismatchHistory (c : Config) (u : Nat → Input) (t : Nat) (j : Fin c.itemCount) : Bool :=
  decide (identifier c (eventAt c u t (c.itemCount - 1 - j.val)).data ≠ c.expectedIds[j.val]!)

def firstHistory (c : Config) (u : Nat → Input) (t : Nat) : Word :=
  (eventAt c u t c.itemCount).data

def rawRising (u : Nat → Input) (t : Nat) : Bool :=
  (u t).eof && !(delayed false 1 (fun k => (u k).eof) t)

def pipelineEof (u : Nat → Input) (t : Nat) : Bool :=
  (previousInput u t).sample.eof &&
    !(delayed default 2 (rawHistory u) t).sample.eof

def validHistory (c : Config) (u : Nat → Input) (t : Nat) : Bool :=
  (previousInput u t).sample.valid && !(headerBusy c (ledger c u t))

def firstErrorHistory (c : Config) (u : Nat → Input) (t : Nat) : Bool :=
  decide ((delayed 0 1 (firstHistory c u) t).toNat ≠ c.expectedHeader)

def specFields (c : Config) (u : Nat → Input) (t : Nat) (j : Fin c.itemCount) : Field :=
  delayed default 2 (fun k => fieldHistory c u k j) t

def specItemErrors (c : Config) (u : Nat → Input) (t : Nat) (j : Fin c.itemCount) : Bool :=
  delayed false 1 (fun k => mismatchHistory c u k j) t

@[simp] theorem specFields_zero (c : Config) (u : Nat → Input) :
    specFields c u 0 = fun _ => default := rfl

@[simp] theorem specFields_succ (c : Config) (u : Nat → Input) (t : Nat) :
    specFields c u (t + 1) = fun j => delayed default 1 (fun k => fieldHistory c u k j) t := rfl

@[simp] theorem specItemErrors_zero (c : Config) (u : Nat → Input) :
    specItemErrors c u 0 = fun _ => false := rfl

@[simp] theorem specItemErrors_succ (c : Config) (u : Nat → Input) (t : Nat) :
    specItemErrors c u (t + 1) = mismatchHistory c u t := rfl

def specLengthError (c : Config) (u : Nat → Input) (t : Nat) : Bool :=
  decide (((ledger c u t).payloadServices % 2 ^ c.dataBits) * 8 ≠
    (if h : 3 < c.itemCount then (specFields c u t ⟨3, h⟩).value else 0)) &&
    delayed false 1 (pipelineEof u) t

def specification (c : Config) (u : Nat → Input) (t : Nat) : Output c :=
  { pktStart := delayed false 1 (fun k => headerDone c (ledger c u k)) t
    data64 := (delayed default 3 (rawHistory u) t).sample.data
    dataOrigin := (delayed default 3 (rawHistory u) t).origin
    valid64 := delayed false 2 (validHistory c u) t
    eof64 := delayed false 2 (pipelineEof u) t
    fields := specFields c u t
    headerError := delayed false 1 (firstErrorHistory c u) t
    lengthError := specLengthError c u t
    itemErrors := specItemErrors c u t
    combinedError := (delayed false 1 (specLengthError c u) t ||
      delayed false 1 (firstErrorHistory c u) t ||
      (List.ofFn (specItemErrors c u t)).any id) && delayed false 2 (pipelineEof u) t }

def realization (c : Config) (u : Nat → Input) (t : Nat) : State c :=
  { control := ⟨(ledger c u t).armed, (ledger c u t).consumed, (ledger c u t).wasBusy⟩
    raw1 := previousInput u t
    raw2 := delayed default 2 (rawHistory u) t
    raw3 := delayed default 3 (rawHistory u) t
    bank := fun j => eventAt c u t j.val
    field1 := fun j => delayed default 1 (fun k => fieldHistory c u k j) t
    field2 := specFields c u t
    itemError := specItemErrors c u t
    firstDelay := delayed 0 1 (firstHistory c u) t
    headerError := delayed false 1 (firstErrorHistory c u) t
    lengthError1 := delayed false 1 (specLengthError c u) t
    dataCount := (ledger c u t).payloadServices % 2 ^ c.dataBits
    valid1 := delayed false 1 (validHistory c u) t
    valid2 := delayed false 2 (validHistory c u) t
    eof1 := delayed false 1 (pipelineEof u) t
    eof2 := delayed false 2 (pipelineEof u) t
    done1 := delayed false 1 (fun k => headerDone c (ledger c u k)) t }

theorem pushCell_history {n : Nat} (v : Tagged) (xs : List Tagged) :
    pushCell v (fun j : Fin (n + 1) => (xs[j.val]?).getD default) =
      fun j => ((v :: xs)[j.val]?).getD default := by
  funext j
  rcases j with ⟨j, hj⟩
  cases j with
  | zero => rfl
  | succ j => simp [pushCell]

theorem realization_initial (c : Config) (u : Nat → Input) : realization c u 0 = initial c := by
  simp [realization, initial, ledger, previousInput, delayed, eventAt]
  rfl

theorem realization_step (c : Config) (u : Nat → Input) (t : Nat) :
    step c t (realization c u t) (u t) = realization c u (t + 1) := by
  unfold step realization
  congr 1
  · change (if headerService c u t (ledger c u t) then
        pushCell (previousInput u t).word (fun j => eventAt c u t j.val)
      else fun j => eventAt c u t j.val) =
      fun j : Fin (c.itemCount + 1) => eventAt c u (t + 1) j.val
    by_cases hc : headerService c u t (ledger c u t) = true <;>
      simp [eventAt, ledger, hc, pushCell_history]
  · change (if headerBusy c (ledger c u t) then 0 else
        if (previousInput u t).sample.valid then
          ((ledger c u t).payloadServices % 2 ^ c.dataBits + 1) % 2 ^ c.dataBits
        else (ledger c u t).payloadServices % 2 ^ c.dataBits) =
      (ledger c u (t + 1)).payloadServices % 2 ^ c.dataBits
    by_cases hb : headerBusy c (ledger c u t) = true <;>
      by_cases hv : (previousInput u t).sample.valid = true <;>
      simp [ledger, hb, hv, Nat.add_mod]

theorem run_realizes (c : Config) (u : Nat → Input) (t : Nat) :
    run c u t = realization c u t := by
  induction t with
  | zero => exact (realization_initial c u).symm
  | succ t ih => rw [run, ih, realization_step]

theorem complete_contract (c : Config) (u : Nat → Input) (t : Nat) :
    observe c (run c u t) = specification c u t := by
  rw [run_realizes]
  rfl

theorem data_delivery (c : Config) (u : Nat → Input) (t : Nat) :
    (observe c (run c u (t + 3))).data64 = (u t).data ∧
    (observe c (run c u (t + 3))).dataOrigin = some t := by
  rw [complete_contract]
  exact ⟨rfl, rfl⟩

theorem data_no_duplication (c : Config) (u : Nat → Input) (t s k : Nat)
    (ht : (observe c (run c u (t + 3))).dataOrigin = some k)
    (hs : (observe c (run c u (s + 3))).dataOrigin = some k) : t = s := by
  have a := (data_delivery c u t).2
  have b := (data_delivery c u s).2
  rw [a] at ht
  rw [b] at hs
  simp only [Option.some.injEq] at ht hs
  omega

theorem data_order (t s : Nat) (h : t < s) : t + 3 < s + 3 := by omega

theorem item_values (c : Config) (u : Nat → Input) (t : Nat) (j : Fin c.itemCount) :
    (observe c (run c u (t + 2))).fields j =
      lowField c (eventAt c u t (c.itemCount - 1 - j.val)) := by
  rw [complete_contract]
  rfl

theorem item_identifiers (c : Config) (u : Nat → Input) (t : Nat) (j : Fin c.itemCount) :
    (observe c (run c u (t + 1))).itemErrors j =
      decide (identifier c (eventAt c u t (c.itemCount - 1 - j.val)).data ≠
        c.expectedIds[j.val]!) := by
  rw [complete_contract]
  rfl

theorem payload_count (c : Config) (u : Nat → Input) (t : Nat) :
    (run c u t).dataCount = (ledger c u t).payloadServices % 2 ^ c.dataBits := by
  rw [run_realizes]
  rfl

theorem payload_count_bound (c : Config) (u : Nat → Input) (t : Nat) :
    (run c u t).dataCount < 2 ^ c.dataBits := by
  rw [payload_count]
  exact Nat.mod_lt _ (Nat.pow_pos (by decide))

/-- A three-bit zero suffix scales the full count, without narrowing either operand. -/
theorem payload_bytes_exact (wordCount : Nat) :
    payloadBytes wordCount = wordCount * 8 := rfl

theorem payload_bytes_fit_widened_counter (bits wordCount : Nat)
    (h : wordCount < 2 ^ bits) : payloadBytes wordCount < 2 ^ (bits + 3) := by
  unfold payloadBytes
  rw [Nat.pow_add]
  change wordCount * 8 < 2 ^ bits * 8
  omega

theorem payload_bytes_injective (a b : Nat) : payloadBytes a = payloadBytes b ↔ a = b := by
  unfold payloadBytes
  omega

theorem payload_bytes_div_eight (wordCount : Nat) : payloadBytes wordCount / 8 = wordCount := by
  simp [payloadBytes]

theorem payload_bytes_mod_eight (wordCount : Nat) : payloadBytes wordCount % 8 = 0 := by
  simp [payloadBytes]

/-- The byte comparison follows the finite counter, including its specified wrap. -/
theorem payload_byte_count (c : Config) (u : Nat → Input) (t : Nat) :
    payloadBytes (run c u t).dataCount =
      ((ledger c u t).payloadServices % 2 ^ c.dataBits) * 8 := by
  rw [payload_count]
  rfl

theorem payload_byte_count_bound (c : Config) (u : Nat → Input) (t : Nat) :
    payloadBytes (run c u t).dataCount < 2 ^ (c.dataBits + 3) :=
  payload_bytes_fit_widened_counter c.dataBits _ (payload_count_bound c u t)

/-- Before counter wrap, every serviced word contributes exactly eight bytes. -/
theorem payload_byte_count_before_wrap (c : Config) (u : Nat → Input) (t : Nat)
    (h : (ledger c u t).payloadServices < 2 ^ c.dataBits) :
    payloadBytes (run c u t).dataCount = (ledger c u t).payloadServices * 8 := by
  rw [payload_byte_count, Nat.mod_eq_of_lt h]

theorem value_bound (c : Config) (w : Tagged) : (lowField c w).value < 2 ^ c.lowBits :=
  Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem header_count_bound (c : Config) (u : Nat → Input) (t : Nat) :
    (run c u t).control.count ≤ c.headerLimit := by
  induction t with
  | zero => change 0 ≤ c.headerLimit; omega
  | succ t ih =>
    simp only [run, step, updateController]
    split
    · omega
    · split
      · rename_i h
        simp only [Bool.and_eq_true, busy, decide_eq_true_eq] at h
        omega
      · exact ih

theorem header_counter_no_wrap (c : Config) (u : Nat → Input) (t modulus : Nat)
    (hm : c.headerLimit < modulus) :
    finiteHeaderNext modulus (run c u t).control.count
        (start (run c u t) (u t)) (capture c (run c u t)) =
      (run c u (t + 1)).control.count := by
  have hcap : capture c (run c u t) = true → (run c u t).control.count < c.headerLimit := by
    intro h
    simp only [capture, busy, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.2
  have h := (finite_header_counter_refinement c.headerLimit modulus
    (run c u t).control.count (start (run c u t) (u t)) (capture c (run c u t))
    (header_count_bound c u t) hm hcap).1
  simpa [run, step, updateController, unboundedHeaderNext, capture] using h

theorem no_service_holds_headers (c : Config) (u : Nat → Input) (t : Nat)
    (h : capture c (run c u t) = false) :
    (run c u (t + 1)).bank = (run c u t).bank := by
  simp [run, step, h]

theorem reset_count_priority (c : Config) (u : Nat → Input) (t : Nat)
    (h : start (run c u t) (u t) = true) :
    (run c u (t + 1)).control.count = 0 := by
  simp [run, step, updateController, h]

theorem completion_reset_priority (c : Config) (u : Nat → Input) (t : Nat)
    (h : finished c (run c u t).control = true) :
    (run c u (t + 1)).control.armed = false := by
  simp [run, step, updateController, h]

theorem prefix_consistency (c : Config) (u v : Nat → Input) (t : Nat)
    (h : ∀ k < t, u k = v k) : run c u t = run c v t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run, run, ih (fun k hk => h k (by omega)), h t (by omega)]

theorem public_prefix_consistency (c : Config) (u v : Nat → Input) (t : Nat)
    (h : ∀ k < t, u k = v k) :
    publicPorts c (observe c (run c u t)) = publicPorts c (observe c (run c v t)) := by
  rw [prefix_consistency c u v t h]

theorem eof_timing (c : Config) (u : Nat → Input) (t : Nat) :
    (observe c (run c u (t + 3))).eof64 = rawRising u t := by
  rw [complete_contract]
  cases t <;> rfl

theorem valid_timing (c : Config) (u : Nat → Input) (t : Nat) :
    (observe c (run c u (t + 3))).valid64 =
      ((u t).valid && !(headerBusy c (ledger c u (t + 1)))) := by
  rw [complete_contract]
  rfl

theorem valid_delivery_iff (c : Config) (u : Nat → Input) (t : Nat) :
    (observe c (run c u (t + 3))).valid64 = true ↔
      (u t).valid = true ∧ headerBusy c (ledger c u (t + 1)) = false := by
  rw [valid_timing]
  simp

theorem start_excludes_valid (c : Config) (u : Nat → Input) (t : Nat) :
    ((observe c (run c u t)).pktStart && (observe c (run c u t)).valid64) = false := by
  rw [complete_contract]
  cases t with
  | zero => rfl
  | succ t =>
    cases t with
    | zero => rfl
    | succ t =>
      simp only [specification, delayed, headerDone, ledger, validHistory]
      by_cases hb : headerBusy c (ledger c u t) = true <;> simp_all

theorem adjacent_rises_excluded (u : Nat → Input) (t : Nat) :
    (rawRising u (t + 1) && rawRising u t) = false := by
  simp only [rawRising, delayed]
  cases (u t).eof <;> simp

theorem eof_gates_disjoint (c : Config) (u : Nat → Input) (t : Nat) :
    ((run c u t).eof1 && (run c u t).eof2) = false := by
  rw [run_realizes]
  cases t with
  | zero => rfl
  | succ t =>
    cases t with
    | zero => rfl
    | succ t =>
      cases t with
      | zero => simp [realization, delayed, pipelineEof, previousInput, rawHistory]
      | succ t =>
        simp only [realization, delayed, pipelineEof, previousInput, rawHistory]
        by_cases he : (u t).eof = true <;> simp_all

/-- The new delay aligns the already EOF-qualified mismatch with the public EOF. -/
theorem delayed_length_error_aligned (c : Config) (u : Nat → Input) (t : Nat)
    (h : (run c u t).lengthError1 = true) : (run c u t).eof2 = true := by
  cases t with
  | zero => cases h
  | succ t =>
    change lengthErrorTotal c (run c u t) = true at h
    simp only [lengthErrorTotal, Bool.and_eq_true] at h
    exact h.2

theorem length_error_delayed_one_clock (c : Config) (u : Nat → Input) (t : Nat) :
    (run c u (t + 1)).lengthError1 = (observe c (run c u t)).lengthError := rfl

/-- Every length error reaches the combined error on the next clock, independently
of first-header and item-ID errors and for every input history. -/
theorem combined_includes_length_error (c : Config) (u : Nat → Input) (t : Nat)
    (h : (observe c (run c u t)).lengthError = true) :
    (observe c (run c u (t + 1))).combinedError = true := by
  have hl : (run c u (t + 1)).lengthError1 = true := h
  have he := delayed_length_error_aligned c u (t + 1) hl
  simp [observe, hl, he]

theorem combined_error_contract (c : Config) (u : Nat → Input) (t : Nat) :
    (observe c (run c u t)).combinedError =
      ((delayed false 1 (specLengthError c u) t ||
        delayed false 1 (firstErrorHistory c u) t ||
        (List.ofFn (specItemErrors c u t)).any id) &&
        delayed false 2 (pipelineEof u) t) := by
  rw [complete_contract]
  rfl

theorem combined_error_only_at_eof (c : Config) (u : Nat → Input) (t : Nat)
    (h : (observe c (run c u t)).combinedError = true) :
    (observe c (run c u t)).eof64 = true := by
  simp only [observe, Bool.and_eq_true] at h
  exact h.2

theorem captured_event (c : Config) (u : Nat → Input) (t : Nat)
    (h : headerService c u t (ledger c u t) = true) :
    eventAt c u (t + 1) 0 = (previousInput u t).word := by
  simp [eventAt, ledger, h]

theorem captures_shift_without_loss (c : Config) (u : Nat → Input) (t j : Nat)
    (h : headerService c u t (ledger c u t) = true) :
    eventAt c u (t + 1) (j + 1) = eventAt c u t j := by
  simp [eventAt, ledger, h]

theorem no_capture_preserves_history (c : Config) (u : Nat → Input) (t j : Nat)
    (h : headerService c u t (ledger c u t) = false) :
    eventAt c u (t + 1) j = eventAt c u t j := by
  simp [eventAt, ledger, h]

theorem event_origin_bound (c : Config) (u : Nat → Input) (t j k : Nat)
    (h : (eventAt c u t j).origin = some k) : k + 1 < t := by
  induction t generalizing j k with
  | zero => change (none : Option Nat) = some k at h; contradiction
  | succ t ih =>
    by_cases hc : headerService c u t (ledger c u t) = true
    · cases t with
      | zero => change false = true at hc; contradiction
      | succ t =>
        cases j with
        | zero =>
          rw [captured_event c u (t + 1) hc] at h
          simp [previousInput, delayed, rawHistory, RawStage.word] at h
          omega
        | succ j =>
          rw [captures_shift_without_loss c u (t + 1) j hc] at h
          have := ih j k h
          omega
    · have hn : headerService c u t (ledger c u t) = false := by simpa using hc
      rw [no_capture_preserves_history c u t j hn] at h
      have := ih j k h
      omega

theorem captured_origins_unique (c : Config) (u : Nat → Input) (t a b k : Nat)
    (ha : (eventAt c u t a).origin = some k)
    (hb : (eventAt c u t b).origin = some k) : a = b := by
  induction t generalizing a b k with
  | zero => change (none : Option Nat) = some k at ha; contradiction
  | succ t ih =>
    by_cases hc : headerService c u t (ledger c u t) = true
    · cases t with
      | zero => change false = true at hc; contradiction
      | succ t =>
        cases a with
        | zero =>
          rw [captured_event c u (t + 1) hc] at ha
          simp [previousInput, delayed, rawHistory, RawStage.word] at ha
          cases b with
          | zero => rfl
          | succ b =>
            rw [captures_shift_without_loss c u (t + 1) b hc] at hb
            have := event_origin_bound c u (t + 1) b k hb
            omega
        | succ a =>
          rw [captures_shift_without_loss c u (t + 1) a hc] at ha
          cases b with
          | zero =>
            rw [captured_event c u (t + 1) hc] at hb
            simp [previousInput, delayed, rawHistory, RawStage.word] at hb
            have := event_origin_bound c u (t + 1) a k ha
            omega
          | succ b =>
            rw [captures_shift_without_loss c u (t + 1) b hc] at hb
            have := ih a b k ha hb
            omega
    · have hn : headerService c u t (ledger c u t) = false := by simpa using hc
      rw [no_capture_preserves_history c u t a hn] at ha
      rw [no_capture_preserves_history c u t b hn] at hb
      exact ih a b k ha hb

theorem item_origins_no_duplication (c : Config) (u : Nat → Input) (t k : Nat)
    (a b : Fin c.itemCount)
    (ha : ((observe c (run c u (t + 2))).fields a).origin = some k)
    (hb : ((observe c (run c u (t + 2))).fields b).origin = some k) : a = b := by
  rw [item_values] at ha hb
  have h := captured_origins_unique c u t (c.itemCount - 1 - a.val)
    (c.itemCount - 1 - b.val) k ha hb
  apply Fin.ext
  have := a.isLt
  have := b.isLt
  omega

theorem captured_origins_chronological (c : Config) (u : Nat → Input)
    (t a b ka kb : Nat) (hab : a < b)
    (ha : (eventAt c u t a).origin = some ka)
    (hb : (eventAt c u t b).origin = some kb) : kb < ka := by
  induction t generalizing a b ka kb with
  | zero => change (none : Option Nat) = some ka at ha; contradiction
  | succ t ih =>
    by_cases hc : headerService c u t (ledger c u t) = true
    · cases t with
      | zero => change false = true at hc; contradiction
      | succ t =>
        cases b with
        | zero => omega
        | succ b =>
          rw [captures_shift_without_loss c u (t + 1) b hc] at hb
          cases a with
          | zero =>
            rw [captured_event c u (t + 1) hc] at ha
            simp [previousInput, delayed, rawHistory, RawStage.word] at ha
            have := event_origin_bound c u (t + 1) b kb hb
            omega
          | succ a =>
            rw [captures_shift_without_loss c u (t + 1) a hc] at ha
            exact ih a b ka kb (by omega) ha hb
    · have hn : headerService c u t (ledger c u t) = false := by simpa using hc
      rw [no_capture_preserves_history c u t a hn] at ha
      rw [no_capture_preserves_history c u t b hn] at hb
      exact ih a b ka kb hab ha hb

theorem item_origins_order (c : Config) (u : Nat → Input) (t ka kb : Nat)
    (a b : Fin c.itemCount) (hab : a.val < b.val)
    (ha : ((observe c (run c u (t + 2))).fields a).origin = some ka)
    (hb : ((observe c (run c u (t + 2))).fields b).origin = some kb) : ka < kb := by
  rw [item_values] at ha hb
  apply captured_origins_chronological c u t (c.itemCount - 1 - b.val)
    (c.itemCount - 1 - a.val) kb ka _ hb ha
  have := a.isLt
  have := b.isLt
  omega

theorem captured_event_delivery (c : Config) (u : Nat → Input) (t : Nat)
    (hCount : 0 < c.itemCount)
    (h : headerService c u t (ledger c u t) = true) :
    (observe c (run c u (t + 3))).fields ⟨c.itemCount - 1, by omega⟩ =
      lowField c (previousInput u t).word := by
  rw [show t + 3 = (t + 1) + 2 by omega, item_values]
  simp only [Nat.sub_self]
  rw [captured_event c u t h]

theorem captured_raw_delivery (c : Config) (u : Nat → Input) (t : Nat)
    (hCount : 0 < c.itemCount)
    (h : headerService c u (t + 1) (ledger c u (t + 1)) = true) :
    (observe c (run c u (t + 4))).fields ⟨c.itemCount - 1, by omega⟩ =
      ⟨(u t).data.toNat % 2 ^ c.lowBits, some t⟩ := by
  have hd := captured_event_delivery c u (t + 1) hCount h
  simpa [previousInput, delayed, rawHistory, RawStage.word, lowField, Nat.add_assoc] using hd

theorem first_header_error_timing (c : Config) (u : Nat → Input) (t : Nat) :
    (observe c (run c u (t + 2))).headerError =
      decide ((eventAt c u t c.itemCount).data.toNat ≠ c.expectedHeader) := by
  rw [complete_contract]
  rfl

theorem length_error_contract (c : Config) (u : Nat → Input) (t : Nat) :
    (observe c (run c u t)).lengthError =
      (decide (((ledger c u t).payloadServices % 2 ^ c.dataBits) * 8 ≠
        (if h : 3 < c.itemCount then (specFields c u t ⟨3, h⟩).value else 0)) &&
        delayed false 1 (pipelineEof u) t) := by
  rw [complete_contract]
  rfl

/-- The independent history comparison uses full bytes on both sides at its gate. -/
theorem length_error_byte_comparison (c : Config) (u : Nat → Input) (t : Nat)
    (hh : 3 < c.itemCount) :
    (observe c (run c u t)).lengthError =
      (decide (((ledger c u t).payloadServices % 2 ^ c.dataBits) * 8 ≠
        (specFields c u t ⟨3, hh⟩).value) && delayed false 1 (pipelineEof u) t) := by
  rw [length_error_contract]
  simp [hh]

theorem length_error_at_gate_iff (c : Config) (u : Nat → Input) (t : Nat)
    (hh : 3 < c.itemCount) (he : delayed false 1 (pipelineEof u) t = true) :
    (observe c (run c u t)).lengthError = true ↔
      ((ledger c u t).payloadServices % 2 ^ c.dataBits) * 8 ≠
        (specFields c u t ⟨3, hh⟩).value := by
  rw [length_error_byte_comparison c u t hh, he]
  simp

theorem byte_length_match_is_clean (c : Config) (u : Nat → Input) (t : Nat)
    (hh : 3 < c.itemCount)
    (h : (specFields c u t ⟨3, hh⟩).value =
      ((ledger c u t).payloadServices % 2 ^ c.dataBits) * 8) :
    (observe c (run c u t)).lengthError = false := by
  rw [length_error_byte_comparison c u t hh, h]
  simp

/-- A partial byte count cannot accidentally compare equal to a whole-word count. -/
theorem nonintegral_byte_length_rejected (c : Config) (u : Nat → Input) (t : Nat)
    (hh : 3 < c.itemCount) (he : delayed false 1 (pipelineEof u) t = true)
    (h : (specFields c u t ⟨3, hh⟩).value % 8 ≠ 0) :
    (observe c (run c u t)).lengthError = true := by
  apply (length_error_at_gate_iff c u t hh he).2
  intro heq
  apply h
  rw [← heq]
  simp

theorem source_width_counter_step (c : Config) (u : Nat → Input) (t : Nat) :
    finiteHeaderNext (2 ^ c.headerCounterBits) (run c u t).control.count
      (start (run c u t) (u t)) (capture c (run c u t)) =
      (run c u (t + 1)).control.count :=
  header_counter_no_wrap c u t (2 ^ c.headerCounterBits)
    (header_counter_power_contains_limit c)

end Casper.Blocks.SpeadUnpack

namespace Casper.Blocks.SpeadUnpack
namespace Simulink
open Casper.Simulink

inductive Pin | data | valid | eof

inductive OutPin (c : Config)
  | pktStart | data64 | valid64 | eof64 | field (i : Fin c.itemCount)
  | combined (h : c.combineErrors = true)
  | headerError (h : c.combineErrors = false)
  | lengthError (h : c.combineErrors = false)
  | itemError (i : Fin c.itemCount) (h : c.combineErrors = false)

def inputs : Ports :=
  ⟨Pin, fun
    | .data => unsignedTy 64
    | _ => flagTy, true⟩

def outputs (c : Config) : Ports :=
  ⟨OutPin c, fun
    | .data64 => unsignedTy 64
    | .field _ => unsignedTy c.lowBits
    | _ => flagTy, true⟩

def pins (x : Stream inputs) (t : Nat) : Input :=
  ⟨(x t).data .data, (x t).data .valid == 1, (x t).data .eof == 1⟩

/-- Align the pulse only to the raw data path. Packet start and valid have separate pins. -/
def frame (c : Config) (pulse : Nat → Bool) (o : Output c) : PortFrame (outputs c) :=
  ⟨fun
    | .pktStart => BitVec.ofBool o.pktStart
    | .data64 => o.data64
    | .valid64 => BitVec.ofBool o.valid64
    | .eof64 => BitVec.ofBool o.eof64
    | .field i => BitVec.ofNat c.lowBits (o.fields i).value
    | .combined _ => BitVec.ofBool o.combinedError
    | .headerError _ => BitVec.ofBool o.headerError
    | .lengthError _ => BitVec.ofBool o.lengthError
    | .itemError i _ => BitVec.ofBool (o.itemErrors i), (o.dataOrigin.map pulse).getD false⟩

def block (c : Config) : SimulinkBlock inputs (outputs c) :=
  ⟨fun x t => frame c (pulses x) (observe c (run c (pins x) t))⟩

theorem spec (c : Config) :
    Spec (block c) (fun x t => frame c (pulses x) (specification c (pins x) t)) := by
  intro x
  funext t
  exact congrArg (frame c (pulses x)) (complete_contract c (pins x) t)

theorem sync (c : Config) : SyncContract (block c) 3 := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  rw [spec c x]
  funext t
  match t with
  | 0 | 1 | 2 => rfl
  | t + 3 =>
    change (true && pulses x t) = _
    simp [shift]

end Simulink
end Casper.Blocks.SpeadUnpack
