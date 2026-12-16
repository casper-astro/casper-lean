import CasperLean.Blocks.SharedBramTypes

/-!
Source-faithful resolved cycle semantics of shared_bram_sim_sfunc. A cycle records
Outputs from the prior pipeline tail, then executes Update and shifts the full
pipeline. Wishbone samples before its write; AXI and standalone sample after it.
The payload remains arbitrary, so CASPER-072 (wide-word Float64 precision) is not
assumed away. Histories are newest first; history input t contains t cycles.
-/
namespace Casper.SharedBram

universe u

structure Request (α : Type u) (depth : Nat) where
  address : Fin depth
  data : α
  write : Bool

structure Cell (α : Type u) where
  value : α
  writer : Option Nat
  deriving Repr, DecidableEq

structure Sample (α : Type u) (depth : Nat) where
  event : Nat
  address : Fin depth
  cell : Cell α
  deriving Repr, DecidableEq

/-- The middle position is used only by a three-slot FIFO; oldest is used by
    two/three slots. Unused normalized positions are not physical DWork cells. -/
structure ScalarState (α : Type u) (depth : Nat) where
  memory : Fin depth → α
  newest : α
  middle : α
  oldest : α
  output : Option α

def scalarInitial (zero : α) (initial : List α) : ScalarState α depth :=
  ⟨fun a => initial[a.val]?.getD zero, zero, zero, zero, none⟩

/-- Outputs is evaluated before this cycle's Update. -/
def scalarOutput (latency : Latency) (s : ScalarState α depth) : α :=
  match latency with
  | .one => s.newest
  | .two | .three => s.oldest

def scalarStep (bus : Bus) (latency : Latency) (s : ScalarState α depth)
    (q : Request α depth) : ScalarState α depth :=
  let mem := fun a => if q.write && a == q.address then q.data else s.memory a
  let value := if bus = .wishbone then s.memory q.address else mem q.address
  match latency with
  | .one => ⟨mem, value, s.middle, s.oldest, some (scalarOutput latency s)⟩
  | .two => ⟨mem, value, s.middle, s.newest, some (scalarOutput latency s)⟩
  | .three => ⟨mem, value, s.newest, s.middle, some (scalarOutput latency s)⟩

def scalarRun (zero : α) (bus : Bus) (latency : Latency) (initial : List α) :
    List (Request α depth) → ScalarState α depth
  | [] => scalarInitial zero initial
  | q :: h => scalarStep bus latency (scalarRun zero bus latency initial h) q

structure MemoryState (α : Type u) (depth : Nat) where
  memory : Fin depth → Cell α
  ticks : Nat
  newest : Option (Sample α depth)
  middle : Option (Sample α depth)
  oldest : Option (Sample α depth)
  output : Option (Sample α depth)

def initialState (zero : α) (initial : List α) : MemoryState α depth :=
  ⟨fun a => ⟨initial[a.val]?.getD zero, none⟩, 0, none, none, none, none⟩

def memoryOutput (latency : Latency) (s : MemoryState α depth) : Option (Sample α depth) :=
  match latency with
  | .one => s.newest
  | .two | .three => s.oldest

def memoryStep (bus : Bus) (latency : Latency) (s : MemoryState α depth)
    (q : Request α depth) : MemoryState α depth :=
  let mem := fun a => if q.write && a == q.address
    then Cell.mk q.data (some s.ticks) else s.memory a
  let sample : Sample α depth :=
    ⟨s.ticks, q.address, if bus = .wishbone then s.memory q.address else mem q.address⟩
  match latency with
  | .one => ⟨mem, s.ticks + 1, some sample, s.middle, s.oldest, memoryOutput latency s⟩
  | .two => ⟨mem, s.ticks + 1, some sample, s.middle, s.newest, memoryOutput latency s⟩
  | .three => ⟨mem, s.ticks + 1, some sample, s.newest, s.middle, memoryOutput latency s⟩

def memoryRun (zero : α) (bus : Bus) (latency : Latency) (initial : List α) :
    List (Request α depth) → MemoryState α depth
  | [] => initialState zero initial
  | q :: h => memoryStep bus latency (memoryRun zero bus latency initial h) q

def sampleValue (zero : α) (s : Option (Sample α depth)) : α :=
  match s with
  | none => zero
  | some x => x.cell.value

def eraseState (zero : α) (s : MemoryState α depth) : ScalarState α depth :=
  ⟨fun a => (s.memory a).value, sampleValue zero s.newest,
    sampleValue zero s.middle, sampleValue zero s.oldest,
    if s.ticks = 0 then none else some (sampleValue zero s.output)⟩

theorem erase_initial (zero : α) (initial : List α) :
    eraseState zero (initialState (depth := depth) zero initial) =
      scalarInitial zero initial := rfl

theorem erase_step (zero : α) (bus : Bus) (latency : Latency) (s : MemoryState α depth)
    (q : Request α depth) :
    eraseState zero (memoryStep bus latency s q) =
      scalarStep bus latency (eraseState zero s) q := by
  cases hw : q.write <;> cases bus <;> cases latency <;>
    simp [memoryStep, scalarStep, scalarOutput, memoryOutput, eraseState, sampleValue, hw]
  all_goals
    funext a
    split <;> rfl

theorem run_erasure (zero : α) (bus : Bus) (latency : Latency) (initial : List α)
    (h : List (Request α depth)) :
    eraseState zero (memoryRun zero bus latency initial h) =
      scalarRun zero bus latency initial h := by
  induction h with
  | nil => exact erase_initial zero initial
  | cons q h ih => simp only [memoryRun, scalarRun, erase_step, ih]

/-- A separate history representation, assigning chronological event identities. -/
def events : List (Request α depth) → List (Nat × Request α depth)
  | [] => []
  | q :: h => (h.length, q) :: events h

/-- Search the complete input prefix, newest first; no executable state is used. -/
def lastWrite (h : List (Request α depth)) (a : Fin depth) :
    Option (Nat × Request α depth) :=
  (events h).find? (fun e => e.2.write && a == e.2.address)

def cellSpec (zero : α) (initial : List α) (h : List (Request α depth))
    (a : Fin depth) : Cell α :=
  match lastWrite h a with
  | none => ⟨initial[a.val]?.getD zero, none⟩
  | some (t, q) => ⟨q.data, some t⟩

/-- The read-before-write bus excludes only the current request's write. -/
def readHistory (bus : Bus) (h : List (Request α depth)) : List (Request α depth) :=
  if bus = .wishbone then h.drop 1 else h

def readSpec (zero : α) (initial : List α) (bus : Bus) :
    List (Request α depth) → Option (Sample α depth)
  | [] => none
  | q :: h => some ⟨h.length, q.address, cellSpec zero initial (readHistory bus (q :: h)) q.address⟩

def lag (latency : Latency) : Nat := latency.cycles

def outputSpec (zero : α) (initial : List α) (bus : Bus) (latency : Latency)
    (h : List (Request α depth)) : Option (Sample α depth) :=
  readSpec zero initial bus (h.drop (lag latency))

def publicOutputSpec (zero : α) (initial : List α) (bus : Bus) (latency : Latency)
    (h : List (Request α depth)) : Option α :=
  match h with
  | [] => none
  | _ :: _ => some (sampleValue zero (outputSpec zero initial bus latency h))

theorem cellSpec_cons (zero : α) (initial : List α) (q : Request α depth)
    (h : List (Request α depth)) (a : Fin depth) :
    cellSpec zero initial (q :: h) a =
      if q.write && a == q.address then ⟨q.data, some h.length⟩
      else cellSpec zero initial h a := by
  cases hb : q.write && a == q.address <;>
    simp [cellSpec, lastWrite, events, hb]

theorem memory_history_contract (zero : α) (bus : Bus) (latency : Latency) (initial : List α)
    (h : List (Request α depth)) :
    (memoryRun zero bus latency initial h).ticks = h.length ∧
    (memoryRun zero bus latency initial h).memory = cellSpec zero initial h ∧
    (memoryRun zero bus latency initial h).newest = readSpec zero initial bus h ∧
    (memoryRun zero bus latency initial h).middle =
      (if latency = .three then readSpec zero initial bus (h.drop 1) else none) ∧
    (memoryRun zero bus latency initial h).oldest =
      (match latency with
       | .one => none
       | .two => readSpec zero initial bus (h.drop 1)
       | .three => readSpec zero initial bus (h.drop 2)) ∧
    (memoryRun zero bus latency initial h).output = outputSpec zero initial bus latency h := by
  induction h with
  | nil =>
    cases latency <;>
      simp [memoryRun, initialState, readSpec, outputSpec, lag, Latency.cycles]
    all_goals
      funext a
      rfl
  | cons q h ih =>
    rcases ih with ⟨ht, hm, hn, hmid, ho, hout⟩
    have mem : (fun a => if q.write && a == q.address
        then Cell.mk q.data (some (memoryRun zero bus latency initial h).ticks)
        else (memoryRun zero bus latency initial h).memory a) =
        cellSpec zero initial (q :: h) := by
      funext a
      rw [cellSpec_cons, ht, hm]
    cases bus <;> cases latency <;>
      simp_all [memoryRun, memoryStep, memoryOutput, outputSpec, lag,
        Latency.cycles, readSpec, readHistory, cellSpec_cons]

theorem scalar_complete_contract (zero : α) (bus : Bus) (latency : Latency) (initial : List α)
    (h : List (Request α depth)) :
    (scalarRun zero bus latency initial h).memory =
      (fun a => (cellSpec zero initial h a).value) ∧
    (scalarRun zero bus latency initial h).newest = sampleValue zero (readSpec zero initial bus h) ∧
    (scalarRun zero bus latency initial h).middle =
      sampleValue zero (if latency = .three then readSpec zero initial bus (h.drop 1) else none) ∧
    (scalarRun zero bus latency initial h).oldest =
      sampleValue zero (match latency with
       | .one => none
       | .two => readSpec zero initial bus (h.drop 1)
       | .three => readSpec zero initial bus (h.drop 2)) ∧
    (scalarRun zero bus latency initial h).output = publicOutputSpec zero initial bus latency h := by
  rw [← run_erasure]
  rcases memory_history_contract zero bus latency initial h with ⟨ht, hm, hn, hmid, ho, hout⟩
  simp only [eraseState, hm, hn, hmid, ho, ht, hout]
  cases h <;> simp [publicOutputSpec]

theorem initialization_padding (zero : α) (initial : List α) (a : Fin depth)
    (outside : initial.length ≤ a.val) :
    (scalarInitial zero initial).memory a = zero := by
  simp [scalarInitial, List.getElem?_eq_none outside]

theorem initialization_prefix (zero : α) (initial : List α) (a : Fin depth)
    (inside : a.val < initial.length) :
    (scalarInitial zero initial).memory a = initial[a.val] := by
  simp [scalarInitial, List.getElem?_eq_getElem inside]

theorem initialization_truncation (zero : α) (initial : List α) (a : Fin depth) :
    (scalarInitial zero (initial.take depth)).memory a =
      (scalarInitial zero initial).memory a := by
  simp [scalarInitial]

theorem write_first (bus : Bus) (latency : Latency) (s : ScalarState α depth)
    (q : Request α depth) (hw : q.write = true) :
    (scalarStep bus latency s q).memory q.address = q.data := by
  cases latency <;> simp [scalarStep, hw]

theorem read_only_is_not_stall (bus : Bus) (latency : Latency) (s : ScalarState α depth)
    (q : Request α depth) (hw : q.write = false) :
    (scalarStep bus latency s q).memory = s.memory ∧
    (scalarStep bus latency s q).newest = s.memory q.address ∧
    (scalarStep bus latency s q).output = some (scalarOutput latency s) := by
  cases latency <;> simp [scalarStep, hw]

theorem read_only_memory_preserved (bus : Bus) (latency : Latency) (s : ScalarState α depth)
    (q : Request α depth) (hw : q.write = false) :
    (scalarStep bus latency s q).memory = s.memory := by
  cases latency <;> simp [scalarStep, hw]

theorem untouched_address (bus : Bus) (latency : Latency) (s : ScalarState α depth)
    (q : Request α depth) (a : Fin depth) (hne : a ≠ q.address) :
    (scalarStep bus latency s q).memory a = s.memory a := by
  cases latency <;> simp [scalarStep, hne]

/-- Write-first buses enqueue the new word; Outputs still reads the old FIFO. -/
theorem write_sample_enqueued (bus : Bus) (latency : Latency) (s : ScalarState α depth)
    (q : Request α depth) (hw : q.write = true) (writeFirst : bus ≠ .wishbone) :
    (scalarStep bus latency s q).newest = q.data ∧
    (scalarStep bus latency s q).output = some (scalarOutput latency s) := by
  cases latency <;> simp [scalarStep, hw, writeFirst]

/-- Wishbone updates the written cell but enqueues its previous contents. -/
theorem wishbone_read_during_write_contract (latency : Latency) (s : ScalarState α depth)
    (q : Request α depth) (hw : q.write = true) :
    (scalarStep .wishbone latency s q).newest = s.memory q.address ∧
    (scalarStep .wishbone latency s q).memory q.address = q.data ∧
    (scalarStep .wishbone latency s q).output = some (scalarOutput latency s) := by
  cases latency <;> simp [scalarStep, hw]

theorem pipeline_startup (zero : α) (bus : Bus) (latency : Latency) (initial : List α)
    (h : List (Request α depth)) (nonempty : h ≠ []) (filling : h.length ≤ lag latency) :
    (scalarRun zero bus latency initial h).output = some zero := by
  rw [(scalar_complete_contract zero bus latency initial h).2.2.2.2]
  have hd : h.drop (lag latency) = [] := List.drop_eq_nil_of_le filling
  cases h with
  | nil => contradiction
  | cons q h => simp [publicOutputSpec, outputSpec, hd, readSpec, sampleValue]

def history (input : Nat → Request α depth) : Nat → List (Request α depth)
  | 0 => []
  | t + 1 => input t :: history input t

theorem history_length (input : Nat → Request α depth) (t : Nat) :
    (history input t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [history, ih]

theorem history_drop (input : Nat → Request α depth) (t k : Nat) (hk : k ≤ t) :
    (history input t).drop k = history input (t - k) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    cases t with
    | zero => omega
    | succ t =>
      simpa [history, Nat.succ_sub_succ_eq_sub] using ih t (by omega)

def observedSample (zero : α) (initial : List α) (bus : Bus) (input : Nat → Request α depth)
    (t : Nat) : Sample α depth :=
  ⟨t, (input t).address, cellSpec zero initial (readHistory bus (history input (t + 1))) (input t).address⟩

theorem event_delivery (zero : α) (bus : Bus) (latency : Latency) (initial : List α)
    (input : Nat → Request α depth) (t : Nat) :
    (memoryRun zero bus latency initial (history input (t + lag latency + 1))).output =
      some (observedSample zero initial bus input t) := by
  rw [(memory_history_contract zero bus latency initial _).2.2.2.2.2]
  unfold outputSpec
  rw [history_drop input _ _ (by omega)]
  have sub : t + lag latency + 1 - lag latency = t + 1 := by omega
  rw [sub]
  simp [history, readSpec, observedSample, history_length]

theorem scalar_event_delivery (zero : α) (bus : Bus) (latency : Latency) (initial : List α)
    (input : Nat → Request α depth) (t : Nat) :
    (scalarRun zero bus latency initial (history input (t + lag latency + 1))).output =
      some (observedSample zero initial bus input t).cell.value := by
  rw [← run_erasure]
  have ht := (memory_history_contract zero bus latency initial
    (history input (t + lag latency + 1))).1
  rw [history_length] at ht
  simp [eraseState, ht, event_delivery, sampleValue]

theorem no_event_loss (zero : α) (bus : Bus) (latency : Latency) (initial : List α)
    (input : Nat → Request α depth) (t : Nat) :
    ∃ k, (memoryRun zero bus latency initial (history input k)).output =
      some (observedSample zero initial bus input t) :=
  ⟨t + lag latency + 1, event_delivery zero bus latency initial input t⟩

/-- Every prefix, including fill, is covered; equality of payloads never hides
a lost, duplicated or reordered read event. -/
theorem all_output_events (zero : α) (bus : Bus) (latency : Latency) (initial : List α)
    (input : Nat → Request α depth) (k : Nat) :
    (memoryRun zero bus latency initial (history input k)).output =
      if k ≤ lag latency then none
      else some (observedSample zero initial bus input (k - lag latency - 1)) := by
  by_cases hk : k ≤ lag latency
  · rw [ite_eq_left hk, (memory_history_contract zero bus latency initial _).2.2.2.2.2]
    have hempty : (history input k).drop (lag latency) = [] := by
      apply List.drop_eq_nil_of_le
      simpa only [history_length] using hk
    simp [outputSpec, hempty, readSpec]
  · rw [ite_eq_right hk]
    have h := event_delivery zero bus latency initial input (k - lag latency - 1)
    have heq : k - lag latency - 1 + lag latency + 1 = k := by omega
    simpa only [heq] using h

theorem output_event_time (zero : α) (bus : Bus) (latency : Latency) (initial : List α)
    (input : Nat → Request α depth) (k : Nat) (s : Sample α depth)
    (hs : (memoryRun zero bus latency initial (history input k)).output = some s) :
    s.event + lag latency + 1 = k := by
  rw [all_output_events] at hs
  split at hs
  · contradiction
  · have heq := Option.some.inj hs
    have ht := congrArg Sample.event heq
    simp only [observedSample] at ht
    omega

theorem no_event_duplication (zero : α) (bus : Bus) (latency : Latency) (initial : List α)
    (input : Nat → Request α depth) (k l : Nat) (s r : Sample α depth)
    (hs : (memoryRun zero bus latency initial (history input k)).output = some s)
    (hr : (memoryRun zero bus latency initial (history input l)).output = some r)
    (sameEvent : s.event = r.event) : k = l := by
  have ht := output_event_time zero bus latency initial input k s hs
  have hu := output_event_time zero bus latency initial input l r hr
  omega

theorem output_event_order (zero : α) (bus : Bus) (latency : Latency) (initial : List α)
    (input : Nat → Request α depth) (k l : Nat) (s r : Sample α depth)
    (hs : (memoryRun zero bus latency initial (history input k)).output = some s)
    (hr : (memoryRun zero bus latency initial (history input l)).output = some r) :
    s.event < r.event ↔ k < l := by
  have ht := output_event_time zero bus latency initial input k s hs
  have hu := output_event_time zero bus latency initial input l r hr
  omega

theorem latest_writer_witness (zero first second : α) (initial : List α)
    (a : Fin depth) (bus : Bus) (latency : Latency) :
    let q : Request α depth := ⟨a, first, true⟩
    let r : Request α depth := ⟨a, second, true⟩
    (memoryRun zero bus latency initial [r, q]).memory a = ⟨second, some 1⟩ := by
  cases bus <;> cases latency <;> simp [memoryRun, memoryStep, initialState]

theorem equal_payload_distinct_writers (zero value : α) (initial : List α)
    (a : Fin depth) (bus : Bus) (latency : Latency) :
    let q : Request α depth := ⟨a, value, true⟩
    ((memoryRun zero bus latency initial [q]).memory a).writer = some 0 ∧
    ((memoryRun zero bus latency initial [q, q]).memory a).writer = some 1 := by
  cases bus <;> cases latency <;> simp [memoryRun, memoryStep, initialState]

theorem event_identity_injective (zero : α) (initial : List α) (bus : Bus)
    (input : Nat → Request α depth) (t u : Nat)
    (heq : observedSample zero initial bus input t = observedSample zero initial bus input u) :
    t = u := by
  exact congrArg Sample.event heq

theorem delivery_order (latency : Latency) (t u : Nat) :
    t + lag latency + 1 < u + lag latency + 1 ↔ t < u := by omega

theorem history_prefix (input other : Nat → Request α depth) (t : Nat)
    (same : ∀ k, k < t → input k = other k) : history input t = history other t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [history]
    rw [same t (by omega), ih (fun k hk => same k (by omega))]

theorem unbounded_prefix_consistency (zero : α) (bus : Bus) (latency : Latency) (initial : List α)
    (input other : Nat → Request α depth) (t : Nat)
    (same : ∀ k, k < t → input k = other k) :
    scalarRun zero bus latency initial (history input t) =
      scalarRun zero bus latency initial (history other t) := by
  rw [history_prefix input other t same]

/-- One initial write primes every bus, so productive reads exist for any
payload and initial contents even on the read-before-write bus. -/
theorem productive_all_depths (zero value : α) (depth : Nat) (hd : 0 < depth)
    (bus : Bus) (latency : Latency) (initial : List α) (t : Nat) :
    ∃ input : Nat → Request α depth,
      (scalarRun zero bus latency initial (history input (t + 1 + lag latency + 1))).output =
        some value := by
  let q : Request α depth := ⟨⟨0, hd⟩, value, true⟩
  refine ⟨fun _ => q, ?_⟩
  rw [scalar_event_delivery]
  cases bus <;> simp [observedSample, readHistory, history, cellSpec_cons, q]

inductive ResolvedAddress where
  | integer (value : Int)
  | fractional
  | nonfinite
  deriving DecidableEq, Repr

inductive IndexError where
  | negative | outOfRange | fractional | nonfinite
  deriving DecidableEq, Repr

/-- The simulation branch rejects invalid resolved MATLAB indices; it does not
apply the hardware address converter's modulo operation. Float conversion itself
precedes this boundary. -/
def resolveIndex (depth : Nat) : ResolvedAddress → Except IndexError (Fin depth)
  | .fractional => .error .fractional
  | .nonfinite => .error .nonfinite
  | .integer i =>
    if i < 0 then .error .negative
    else if h : i.toNat < depth then .ok ⟨i.toNat, h⟩
    else .error .outOfRange

theorem resolveIndex_negative (depth : Nat) (i : Int) (h : i < 0) :
    resolveIndex depth (.integer i) = .error .negative := by simp [resolveIndex, h]

theorem resolveIndex_large (depth : Nat) (i : Int) (h : (depth : Int) ≤ i) :
    resolveIndex depth (.integer i) = .error .outOfRange := by
  have hn : ¬ i < 0 := by omega
  have hb : ¬ i.toNat < depth := by omega
  simp [resolveIndex, hn, hb]

theorem resolveIndex_valid (depth : Nat) (i : Int) (hn : 0 ≤ i)
    (hb : i < (depth : Int)) :
    ∃ a : Fin depth, resolveIndex depth (.integer i) = .ok a ∧ (a.val : Int) = i := by
  have h : i.toNat < depth := by omega
  refine ⟨⟨i.toNat, h⟩, ?_, ?_⟩
  · simp [resolveIndex, show ¬i < 0 by omega, h]
  · change (i.toNat : Int) = i
    omega

theorem resolveIndex_partition (depth : Nat) (a : ResolvedAddress) :
    (∃ i, a = .integer i ∧ i < 0) ∨
    (∃ i, a = .integer i ∧ (depth : Int) ≤ i) ∨
    (∃ i, a = .integer i ∧ 0 ≤ i ∧ i < (depth : Int)) ∨
    a = .fractional ∨ a = .nonfinite := by
  cases a with
  | fractional => simp
  | nonfinite => simp
  | integer i =>
    by_cases hn : i < 0
    · exact Or.inl ⟨i, rfl, hn⟩
    · by_cases hb : (depth : Int) ≤ i
      · exact Or.inr (Or.inl ⟨i, rfl, hb⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨i, rfl, by omega, by omega⟩))



/-! The address adapter starts after the two foreign floating-point operations:
`double(raw_addr)` and `double(raw_addr) + 1`. Their resolved results are explicit
inputs below. This keeps the single input port's rounding and double-addition
precision boundary visible, including cases where adding one changes an index's
classification. No injectivity claim is made for pre-conversion integer inputs. -/

/-- The only source clamp is a single value rounded to depth at a large memory. -/
def oneBasedAddress (depth : Nat) (wasSingle : Bool)
    (rawDouble doublePlusOne : ResolvedAddress) : ResolvedAddress :=
  match rawDouble with
  | .integer raw =>
      if wasSingle ∧ raw = (depth : Int) ∧ 16777216 < depth then .integer (depth : Int)
      else doublePlusOne
  | _ => doublePlusOne

/-- MATLAB indexing is one-based; canonical request addresses are zero-based. -/
def resolveCallbackIndex (depth : Nat) (wasSingle : Bool)
    (rawDouble doublePlusOne : ResolvedAddress) : Except IndexError (Fin depth) :=
  match oneBasedAddress depth wasSingle rawDouble doublePlusOne with
  | .integer index => resolveIndex depth (.integer (index - 1))
  | .fractional => .error .fractional
  | .nonfinite => .error .nonfinite

theorem double_address_no_clamp (depth : Nat) (rawDouble doublePlusOne : ResolvedAddress) :
    oneBasedAddress depth false rawDouble doublePlusOne = doublePlusOne := by
  cases rawDouble <;> simp [oneBasedAddress]

theorem small_depth_no_clamp (depth : Nat) (wasSingle : Bool)
    (rawDouble doublePlusOne : ResolvedAddress) (small : depth ≤ 16777216) :
    oneBasedAddress depth wasSingle rawDouble doublePlusOne = doublePlusOne := by
  have hn : ¬ 16777216 < depth := by omega
  cases rawDouble <;> simp [oneBasedAddress, hn]

/-- Conditional exact-representation law. The premise supplies the actual result
    of the promoted double addition; it is not a theorem about IEEE conversion. -/
theorem callback_index_exact_represented (depth : Nat) (wasSingle : Bool)
    (raw : Int) (doublePlusOne : ResolvedAddress)
    (representedIncrement : doublePlusOne = .integer (raw + 1))
    (nonnegative : 0 ≤ raw) (bounded : raw < (depth : Int)) :
    ∃ address : Fin depth,
      resolveCallbackIndex depth wasSingle (.integer raw) doublePlusOne = .ok address ∧
      (address.val : Int) = raw := by
  have distinct : raw ≠ (depth : Int) := by omega
  obtain ⟨address, hv, hi⟩ := resolveIndex_valid depth raw nonnegative bounded
  refine ⟨address, ?_, hi⟩
  simpa [resolveCallbackIndex, oneBasedAddress, distinct, representedIncrement] using hv

/-- The repair maps a single raw value equal to depth to the last legal cell.
    It does not assert which original address produced that rounded raw value. -/
theorem callback_index_rounded_last (depth : Nat) (large : 16777216 < depth)
    (doublePlusOne : ResolvedAddress) :
    ∃ address : Fin depth,
      resolveCallbackIndex depth true (.integer (depth : Int)) doublePlusOne = .ok address ∧
      address.val = depth - 1 := by
  have hp : (0 : Int) ≤ (depth : Int) - 1 := by omega
  have hb : (depth : Int) - 1 < (depth : Int) := by omega
  obtain ⟨address, hv, hi⟩ := resolveIndex_valid depth ((depth : Int) - 1) hp hb
  refine ⟨address, ?_, ?_⟩
  · simpa [resolveCallbackIndex, oneBasedAddress, large] using hv
  · omega

/-- Promotion before adding one preserves this represented single integer even
    though the preceding single precision would not represent the odd successor. -/
theorem promoted_increment_boundary_example :
    ∃ address : Fin 33554432,
      resolveCallbackIndex 33554432 true (.integer 16777216) (.integer 16777217) =
        .ok address ∧ address.val = 16777216 := by
  obtain ⟨address, hv, hi⟩ := callback_index_exact_represented 33554432 true 16777216
    (.integer 16777217) rfl (by decide) (by decide)
  exact ⟨address, hv, by omega⟩

theorem callback_index_fractional_result (depth : Nat) (rawDouble : ResolvedAddress) :
    resolveCallbackIndex depth false rawDouble .fractional = .error .fractional := by
  simp [resolveCallbackIndex, double_address_no_clamp]

theorem callback_index_nonfinite_result (depth : Nat) (rawDouble : ResolvedAddress) :
    resolveCallbackIndex depth false rawDouble .nonfinite = .error .nonfinite := by
  simp [resolveCallbackIndex, double_address_no_clamp]

end Casper.SharedBram
