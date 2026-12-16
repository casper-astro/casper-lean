import CasperLean.Blocks.BusAccumulatorConfig
import CasperLean.Core.Ports

/-!
Executable bus-accumulator network and an independent event-list specification.

The resolved vendor interpretation is addition with unity feedback, zero initial
registers, a one-clock register, and reset-bypass priority over enable. These
choices are explicit model parameters fixed by this interpretation, not claims
that the MATLAB parent sets the corresponding vendor defaults. A flag overflow
is represented by an absorbing absent numerical result. It is not a hardware
valid pin. Every public lane, packed bus, control owner and misc clock is exposed.
-/

namespace Casper.BusAccumulator

/-- The integer is the stored fixed-point numerator, at `binaryPoint`. -/
def modulus (width : Nat) : Int := Int.ofNat (2 ^ width)

def lowerBound (kind : InputKind) (width : Nat) : Int :=
  if kind == .signed then -(modulus width / 2) else 0

def upperBound (kind : InputKind) (width : Nat) : Int :=
  lowerBound kind width + modulus width - 1

def representable (kind : InputKind) (width : Nat) (x : Int) : Prop :=
  lowerBound kind width ≤ x ∧ x ≤ upperBound kind width

/-- Arithmetic primitive of the executable circuit. No rounding is needed:
the accumulator preserves each input lane's binary point. -/
def normalize (lane : Lane) (x : Int) : Option Int :=
  let lo := lowerBound lane.kind lane.outputWidth
  let hi := upperBound lane.kind lane.outputWidth
  match lane.overflow with
  | .wrap => some ((x - lo) % modulus lane.outputWidth + lo)
  | .saturate => some (min hi (max lo x))
  | .flag => if lo ≤ x ∧ x ≤ hi then some x else none

/-- Public mathematical overflow clause, expressed independently of the
state-machine primitive and its control selection. -/
def arithmeticContract (lane : Lane) (x : Int) : Option Int :=
  match lane.overflow with
  | .wrap => some (lowerBound lane.kind lane.outputWidth +
      (x - lowerBound lane.kind lane.outputWidth) % modulus lane.outputWidth)
  | .saturate =>
      if x < lowerBound lane.kind lane.outputWidth then
        some (lowerBound lane.kind lane.outputWidth)
      else if upperBound lane.kind lane.outputWidth < x then
        some (upperBound lane.kind lane.outputWidth)
      else some x
  | .flag =>
      if x < lowerBound lane.kind lane.outputWidth ∨ upperBound lane.kind lane.outputWidth < x
      then none else some x

theorem modulus_positive (width : Nat) : 0 < modulus width := by
  exact Int.natCast_pos.mpr (Nat.pow_pos (by decide))

theorem bounds_contain_zero (kind : InputKind) (width : Nat) :
    representable kind width 0 := by
  have hp := modulus_positive width
  unfold representable upperBound lowerBound
  split <;> omega

theorem arithmetic_refinement (lane : Lane) (x : Int) :
    normalize lane x = arithmeticContract lane x := by
  have hz := bounds_contain_zero lane.kind lane.outputWidth
  cases h : lane.overflow with
  | wrap => simp [normalize, arithmeticContract, h, Int.add_comm]
  | flag =>
      simp only [normalize, arithmeticContract, h]
      split
      · have hout : ¬ (x < lowerBound lane.kind lane.outputWidth ∨
            upperBound lane.kind lane.outputWidth < x) := by omega
        simp [hout]
      · have hout : x < lowerBound lane.kind lane.outputWidth ∨
            upperBound lane.kind lane.outputWidth < x := by omega
        simp [hout]
  | saturate =>
      simp only [normalize, arithmeticContract, h]
      split
      · rename_i hx
        rw [Int.max_eq_left (by omega), Int.min_eq_right (by
          rcases hz with ⟨ha, hb⟩
          omega)]
      · rename_i hx
        split
        · rename_i hy
          rw [Int.max_eq_right (by omega), Int.min_eq_left (by omega)]
        · rename_i hy
          rw [Int.max_eq_right (by omega), Int.min_eq_right (by omega)]

theorem normalization_bounds (lane : Lane) (x y : Int)
    (h : normalize lane x = some y) :
    representable lane.kind lane.outputWidth y := by
  have hp := modulus_positive lane.outputWidth
  have hz := bounds_contain_zero lane.kind lane.outputWidth
  unfold normalize at h
  cases ho : lane.overflow <;> simp only [ho] at h
  · have hn := Int.emod_nonneg (x - lowerBound lane.kind lane.outputWidth) (by omega : modulus lane.outputWidth ≠ 0)
    have hl := Int.emod_lt_of_pos (x - lowerBound lane.kind lane.outputWidth) hp
    simp only [Option.some.injEq] at h
    unfold representable upperBound
    omega
  · simp only [Option.some.injEq] at h
    unfold representable upperBound at *
    omega
  · split at h
    · simp_all [representable]
    · contradiction

theorem normalization_exact (lane : Lane) (x : Int)
    (h : representable lane.kind lane.outputWidth x) :
    normalize lane x = some x := by
  have hp := modulus_positive lane.outputWidth
  rcases h with ⟨hlo, hhi⟩
  have hm : (x - lowerBound lane.kind lane.outputWidth) % modulus lane.outputWidth =
      x - lowerBound lane.kind lane.outputWidth :=
    Int.emod_eq_of_lt (by omega) (by unfold upperBound at hhi; omega)
  cases ho : lane.overflow <;>
    simp [normalize, ho, hm, hlo, hhi, Int.max_eq_right hlo, Int.min_eq_right hhi]

theorem normalization_zero (lane : Lane) : normalize lane 0 = some 0 :=
  normalization_exact lane 0 (bounds_contain_zero lane.kind lane.outputWidth)

theorem flag_exact_failure (lane : Lane) (h : lane.overflow = .flag) (x : Int) :
    normalize lane x = none ↔ ¬ representable lane.kind lane.outputWidth x := by
  simp [normalize, h, representable]

theorem nonflag_total (lane : Lane) (h : lane.overflow ≠ .flag) (x : Int) :
    ∃ y, normalize lane x = some y := by
  cases ho : lane.overflow <;> simp_all [normalize]

/-- Fixed-width words are interpreted from the most significant lane towards
the least significant lane. Nat is a residue representation; wider physical
input interfaces are handled by the separate routed-interface interpreter. -/
def sliceBits (word width offset : Nat) : Nat := word / 2 ^ offset % 2 ^ width

def decodeBits (kind : InputKind) (width bits : Nat) : Int :=
  (Int.ofNat bits - lowerBound kind width) % modulus width + lowerBound kind width

def encodeBits (width : Nat) (x : Int) : Nat := (x % modulus width).toNat

def inputOffset (c : Config) (i : Nat) : Nat :=
  ((c.lanes.drop (i + 1)).map Lane.inputWidth).sum

def laneInput (c : Config) (i : Fin c.lanes.length) (word : Nat) : Int :=
  let lane := c.lanes[i]
  decodeBits lane.kind lane.inputWidth
    (sliceBits word lane.inputWidth (inputOffset c i.val))

def controlBit (c : Config) (i word : Nat) : Bool :=
  sliceBits word 1 (c.logicalCount - 1 - controlOwner c i) == 1

structure Frame where
  data : Nat
  resets : Nat
  enables : Nat
  misc : Nat
  deriving DecidableEq, Repr, Inhabited

def resetAt (c : Config) (i : Nat) (a : Frame) : Bool :=
  c.reset && controlBit c i a.resets

def enableAt (c : Config) (i : Nat) (a : Frame) : Bool :=
  !c.enable || controlBit c i a.enables

inductive Action where
  | load | add
  deriving DecidableEq, Repr

/-- Clock identities are independent of payload equality. -/
structure Event where
  clock : Nat
  action : Action
  numerator : Int
  deriving DecidableEq, Repr

structure Cell where
  value : Option Int
  contributors : List Nat
  deriving DecidableEq, Repr

def initialCell : Cell := ⟨some 0, []⟩

/-- This is the executable vendor-register interpretation. A numerical flag
failure is absorbing; contributors stop at the failing serviced event. -/
def laneStep (lane : Lane) (reset enable : Bool) (clock : Nat) (input : Int)
    (cell : Cell) : Cell :=
  match cell.value with
  | none => cell
  | some old =>
      if reset then ⟨normalize lane input, [clock]⟩
      else if enable then ⟨normalize lane (old + input), cell.contributors ++ [clock]⟩
      else cell

structure State (c : Config) where
  cells : Fin c.lanes.length → Cell
  ticks : Nat
  miscRegister : Option Nat

def initial (c : Config) : State c := ⟨fun _ => initialCell, 0, none⟩

/-- A clock advances all physical lanes in parallel. The misc delay always
advances, even when every data accumulator is stalled. -/
def step (c : Config) (s : State c) (a : Frame) : State c where
  cells := fun i => laneStep c.lanes[i] (resetAt c i.val a) (enableAt c i.val a)
    s.ticks (laneInput c i a.data) (s.cells i)
  ticks := s.ticks + 1
  miscRegister := if c.misc && !c.lanes.isEmpty then some a.misc else none

def runFrom (c : Config) : State c → List Frame → State c
  | s, [] => s
  | s, a :: rest => runFrom c (step c s a) rest

def run (c : Config) (history : List Frame) : State c := runFrom c (initial c) history

/-- Specification selection happens before arithmetic: one event for each
reset clock, otherwise for each enabled clock, and no event for a hold clock. -/
def selectedEvents (c : Config) (i : Fin c.lanes.length) : Nat → List Frame → List Event
  | _, [] => []
  | clock, a :: rest =>
      let tail := selectedEvents c i (clock + 1) rest
      if resetAt c i.val a then
        ⟨clock, .load, laneInput c i a.data⟩ :: tail
      else if enableAt c i.val a then
        ⟨clock, .add, laneInput c i a.data⟩ :: tail
      else tail

/-- Independent scalar event semantics: the public arithmetic contract is
folded over already selected, ordered input identities. This never calls step,
laneStep, runFrom or run. -/
def eventContract (lane : Lane) (cell : Cell) (e : Event) : Cell :=
  match cell.value with
  | none => cell
  | some old =>
      match e.action with
      | .load => ⟨arithmeticContract lane e.numerator, [e.clock]⟩
      | .add => ⟨arithmeticContract lane (old + e.numerator), cell.contributors ++ [e.clock]⟩

def foldContract (lane : Lane) (seed : Cell) (events : List Event) : Cell :=
  events.foldl (eventContract lane) seed

def laneContract (c : Config) (i : Fin c.lanes.length) (history : List Frame) : Cell :=
  foldContract c.lanes[i] initialCell (selectedEvents c i 0 history)

theorem runFrom_ticks (c : Config) (s : State c) (history : List Frame) :
    (runFrom c s history).ticks = s.ticks + history.length := by
  induction history generalizing s with
  | nil => simp [runFrom]
  | cons a rest ih => simp [runFrom, ih, step, Nat.add_comm, Nat.add_left_comm]

theorem run_ticks (c : Config) (history : List Frame) :
    (run c history).ticks = history.length := by
  simpa [run, initial] using runFrom_ticks c (initial c) history

theorem runFrom_append (c : Config) (s : State c) (a b : List Frame) :
    runFrom c s (a ++ b) = runFrom c (runFrom c s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, runFrom, ih]

theorem prefix_consistency (c : Config) (a b : List Frame) :
    run c (a ++ b) = runFrom c (run c a) b :=
  runFrom_append c (initial c) a b

theorem next_clock (c : Config) (history : List Frame) (a : Frame) :
    run c (history ++ [a]) = step c (run c history) a := by
  rw [prefix_consistency]
  rfl

theorem lane_step_contract (c : Config) (s : State c) (i : Fin c.lanes.length)
    (history : List Frame) :
    (runFrom c s history).cells i =
      foldContract c.lanes[i] (s.cells i) (selectedEvents c i s.ticks history) := by
  induction history generalizing s with
  | nil => rfl
  | cons a rest ih =>
      rw [runFrom, ih]
      simp only [selectedEvents]
      cases hr : resetAt c i.val a <;> cases he : enableAt c i.val a <;>
        cases hv : (s.cells i).value <;>
        simp [hr, he, foldContract, eventContract, step, laneStep, hv,
          arithmetic_refinement]

/-- Main scalar refinement: arbitrary finite prefixes, every physical lane,
all reset/enable histories, all three overflow strategies and all payloads. -/
theorem all_histories_contract (c : Config) (history : List Frame) (i : Fin c.lanes.length) :
    (run c history).cells i = laneContract c i history := by
  simpa [run, laneContract, initial] using lane_step_contract c (initial c) i history

theorem reset_priority (lane : Lane) (cell : Cell) (old input : Int) (clock : Nat)
    (h : cell.value = some old) (enable : Bool) :
    laneStep lane true enable clock input cell = ⟨normalize lane input, [clock]⟩ := by
  simp [laneStep, h]

theorem hold_exact (lane : Lane) (cell : Cell) (input : Int) (clock : Nat) :
    laneStep lane false false clock input cell = cell := by
  cases h : cell.value <;> simp [laneStep, h]

theorem enabled_addition (lane : Lane) (cell : Cell) (old input : Int) (clock : Nat)
    (h : cell.value = some old) :
    laneStep lane false true clock input cell =
      ⟨normalize lane (old + input), cell.contributors ++ [clock]⟩ := by
  simp [laneStep, h]

theorem fault_absorbing (lane : Lane) (cell : Cell) (reset enable : Bool)
    (input : Int) (clock : Nat) (h : cell.value = none) :
    laneStep lane reset enable clock input cell = cell := by simp [laneStep, h]

theorem selected_event_clock_bounds (c : Config) (i : Fin c.lanes.length)
    (history : List Frame) (start : Nat) (e : Event)
    (h : e ∈ selectedEvents c i start history) :
    start ≤ e.clock ∧ e.clock < start + history.length := by
  induction history generalizing start with
  | nil => simp [selectedEvents] at h
  | cons a rest ih =>
      simp only [selectedEvents] at h
      split at h
      · simp only [List.mem_cons] at h
        rcases h with rfl | h
        · simp <;> omega
        · have hh := ih (start + 1) h; simp only [List.length_cons]; omega
      · split at h
        · simp only [List.mem_cons] at h
          rcases h with rfl | h
          · simp <;> omega
          · have hh := ih (start + 1) h; simp only [List.length_cons]; omega
        · have hh := ih (start + 1) h; simp only [List.length_cons]; omega

theorem selected_events_strict_order (c : Config) (i : Fin c.lanes.length)
    (history : List Frame) (start : Nat) :
    (selectedEvents c i start history).Pairwise (fun a b => a.clock < b.clock) := by
  induction history generalizing start with
  | nil => simp [selectedEvents]
  | cons a rest ih =>
      simp only [selectedEvents]
      split
      · apply List.pairwise_cons.mpr
        exact ⟨fun b hb => by change start < b.clock; have h := selected_event_clock_bounds c i rest (start + 1) b hb; omega,
          ih (start + 1)⟩
      · split
        · apply List.pairwise_cons.mpr
          exact ⟨fun b hb => by change start < b.clock; have h := selected_event_clock_bounds c i rest (start + 1) b hb; omega,
            ih (start + 1)⟩
        · exact ih (start + 1)

/-- The exact number of serviced input clocks. It is payload-independent. -/
def serviceCount (c : Config) (i : Nat) : List Frame → Nat
  | [] => 0
  | a :: rest => (if resetAt c i a || enableAt c i a then 1 else 0) + serviceCount c i rest

theorem no_lost_or_duplicate_service (c : Config) (i : Fin c.lanes.length)
    (history : List Frame) (start : Nat) :
    (selectedEvents c i start history).length = serviceCount c i.val history := by
  induction history generalizing start with
  | nil => rfl
  | cons a rest ih =>
      cases hr : resetAt c i.val a <;> cases he : enableAt c i.val a <;>
        simp [selectedEvents, serviceCount, hr, he, ih, Nat.add_comm]

def totalWidth (words : List (Nat × Nat)) : Nat := (words.map Prod.fst).sum

/-- Executable left-to-right bus_create concatenation. -/
def packMachine : Nat → List (Nat × Nat) → Nat
  | acc, [] => acc
  | acc, (width, bits) :: rest => packMachine (acc * 2 ^ width + bits) rest

/-- Independent positional polynomial, with the first lane most significant. -/
def packContract : List (Nat × Nat) → Nat
  | [] => 0
  | (_, bits) :: rest => bits * 2 ^ totalWidth rest + packContract rest

theorem concatenation_refinement (words : List (Nat × Nat)) (acc : Nat) :
    packMachine acc words = acc * 2 ^ totalWidth words + packContract words := by
  induction words generalizing acc with
  | nil => simp [packMachine, totalWidth, packContract]
  | cons word rest ih =>
      rcases word with ⟨width, bits⟩
      simp [packMachine, ih, totalWidth, packContract, Nat.pow_add,
        Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

def sequenceWords : List (Option (Nat × Nat)) → Option (List (Nat × Nat))
  | [] => some []
  | x :: xs => do
      let a ← x
      let rest ← sequenceWords xs
      pure (a :: rest)

def laneWords (c : Config) (cells : Fin c.lanes.length → Cell) : List (Option (Nat × Nat)) :=
  List.ofFn fun i => (cells i).value.map fun x =>
    (c.lanes[i].outputWidth, encodeBits c.lanes[i].outputWidth x)

structure Output where
  fields : List (Option Nat)
  packed : Option Nat
  misc : Option Nat
  clock : Nat
  deriving DecidableEq, Repr

def output (c : Config) (s : State c) : Output :=
  let words := laneWords c s.cells
  ⟨words.map (Option.map Prod.snd),
    if c.lanes.isEmpty then none else (sequenceWords words).map (packMachine 0),
    s.miscRegister, s.ticks⟩

def miscContract (c : Config) (history : List Frame) : Option Nat :=
  if c.misc && !c.lanes.isEmpty then history.getLast?.map Frame.misc else none

def publicContract (c : Config) (history : List Frame) : Output :=
  let words := laneWords c (fun i => laneContract c i history)
  ⟨words.map (Option.map Prod.snd),
    if c.lanes.isEmpty then none else (sequenceWords words).map packContract,
    miscContract c history, history.length⟩

theorem runFrom_misc (c : Config) (s : State c) (history : List Frame) :
    (runFrom c s history).miscRegister =
      match history.getLast? with
      | none => s.miscRegister
      | some a => if c.misc && !c.lanes.isEmpty then some a.misc else none := by
  induction history generalizing s with
  | nil => rfl
  | cons a rest ih =>
      cases rest with
      | nil => rfl
      | cons b bs => simpa [runFrom, List.getLast?_cons] using ih (step c s a)

theorem misc_exact_wallclock (c : Config) (history : List Frame) :
    (run c history).miscRegister = miscContract c history := by
  rw [run, runFrom_misc]
  cases h : history.getLast? <;> simp [miscContract, h, initial]

/-- Complete public interface contract of the represented network interpreter.
It includes lane words, positional packing, misc, and exact clock count. -/
theorem complete_contract (c : Config) (history : List Frame) :
    output c (run c history) = publicContract c history := by
  have hc : (run c history).cells = fun i => laneContract c i history :=
    funext (all_histories_contract c history)
  have hp : packMachine 0 = packContract := by
    funext ws
    simpa using concatenation_refinement ws 0
  simp [output, publicContract, hc, hp, misc_exact_wallclock, run_ticks]

theorem one_clock_delivery (c : Config) (history : List Frame) (a : Frame)
    (i : Fin c.lanes.length) :
    (run c (history ++ [a])).cells i =
      laneStep c.lanes[i] (resetAt c i.val a) (enableAt c i.val a)
        history.length (laneInput c i a.data) (laneContract c i history) := by
  rw [next_clock]
  simp only [step, run_ticks, all_histories_contract]

theorem misc_ignores_stalls (c : Config) (history : List Frame) (a : Frame)
    (h : c.misc = true) (hn : c.lanes.isEmpty = false) :
    (output c (run c (history ++ [a]))).misc = some a.misc := by
  rw [next_clock]
  simp [output, step, h, hn]

theorem public_shape (c : Config) (s : State c) :
    (output c s).fields.length = c.lanes.length := by
  simp [output, laneWords]

theorem disabled_reset_ignored (c : Config) (i : Nat) (a : Frame) (h : c.reset = false) :
    resetAt c i a = false := by simp [resetAt, h]

theorem disabled_enable_always_advances (c : Config) (i : Nat) (a : Frame)
    (h : c.enable = false) : enableAt c i a = true := by simp [enableAt, h]

theorem complex_pair_control (c : Config) (i : Nat) (word : Nat) (h : c.complex = true) :
    controlBit c (2 * i) word = controlBit c (2 * i + 1) word := by
  have h0 : 2 * i / 2 = i := by omega
  have h1 : (2 * i + 1) / 2 = i := by omega
  simp [controlBit, controlOwner, h, h0, h1]

def witnessLane (overflow : Overflow) : Lane := ⟨4, 4, 0, .signed, overflow⟩

theorem wrap_distinguishes_sign :
    normalize (witnessLane .wrap) 8 = some (-8) := by decide

theorem saturation_distinguishes_wrap :
    normalize (witnessLane .saturate) 8 = some 7 := by decide

theorem flag_distinguishes_saturation :
    normalize (witnessLane .flag) 8 = none := by decide

theorem reset_during_stall_loads :
    laneStep (witnessLane .wrap) true false 11 3 ⟨some 7, [2, 5]⟩ =
      ⟨some 3, [11]⟩ := by decide

theorem equal_payloads_keep_clock_identity :
    laneStep (witnessLane .wrap) false true 5 1
      (laneStep (witnessLane .wrap) false true 2 1 initialCell) =
        ⟨some 2, [2, 5]⟩ := by decide

theorem saturation_is_not_clamped_final_sum :
    (laneStep (witnessLane .saturate) false true 2 (-1)
      (laneStep (witnessLane .saturate) false true 1 3 ⟨some 6, []⟩)).value = some 6 ∧
    normalize (witnessLane .saturate) (6 + 3 - 1) = some 7 := by decide

theorem normalization_productive (lane : Lane) (x : Int)
    (h : representable lane.kind lane.outputWidth x) :
    (laneStep lane true false 0 x initialCell).value = some x := by
  simp [laneStep, initialCell, normalization_exact lane x h]

/-- Full initialization-to-public-contract composition. The resolver hypothesis
only selects the actual successful configuration; it assumes no behavior. -/
theorem resolved_complete_contract (raw : RawConfig) (c : Config)
    (_resolved : resolve raw = .ok c) (history : List Frame) :
    output c (run c history) = publicContract c history :=
  complete_contract c history

theorem decode_zero (kind : InputKind) (width : Nat) : decodeBits kind width 0 = 0 := by
  have h := normalization_zero (Lane.mk width width 0 kind .wrap)
  simpa [normalize, decodeBits] using h

theorem decode_bounds (kind : InputKind) (width bits : Nat) :
    representable kind width (decodeBits kind width bits) := by
  exact normalization_bounds (Lane.mk width width 0 kind .wrap) (Int.ofNat bits)
    (decodeBits kind width bits) rfl

theorem lane_input_zero (c : Config) (i : Fin c.lanes.length) : laneInput c i 0 = 0 := by
  simp [laneInput, sliceBits, decode_zero]

theorem encode_bits_bound (width : Nat) (x : Int) : encodeBits width x < 2 ^ width := by
  have hp := modulus_positive width
  have hn := Int.emod_nonneg x (by omega : modulus width ≠ 0)
  have hl := Int.emod_lt_of_pos x hp
  exact (Int.toNat_lt hn).mpr hl

/-- Independent event identity invariant of actual executed contributor lists,
including stalls, resets and absorbing arithmetic failures. -/
def OrderedBefore (clocks : List Nat) (now : Nat) : Prop :=
  clocks.Pairwise (fun a b => a < b) ∧ ∀ clock ∈ clocks, clock < now

theorem ordered_before_mono (clocks : List Nat) (now : Nat) (h : OrderedBefore clocks now) :
    OrderedBefore clocks (now + 1) := by
  refine ⟨h.1, ?_⟩
  intro clock hc
  have hh := h.2 clock hc
  omega

theorem ordered_before_append (clocks : List Nat) (now : Nat) (h : OrderedBefore clocks now) :
    OrderedBefore (clocks ++ [now]) (now + 1) := by
  constructor
  · apply List.pairwise_append.mpr
    refine ⟨h.1, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst b
    exact h.2 a ha
  · intro a ha
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · have hh := h.2 a ha; omega
    · omega

theorem lane_step_contributors (lane : Lane) (cell : Cell) (reset enable : Bool)
    (input : Int) (clock : Nat) (h : OrderedBefore cell.contributors clock) :
    OrderedBefore (laneStep lane reset enable clock input cell).contributors (clock + 1) := by
  cases hv : cell.value with
  | none => simpa [laneStep, hv] using ordered_before_mono _ _ h
  | some old =>
      cases reset <;> cases enable
      · simpa [laneStep, hv] using ordered_before_mono _ _ h
      · simpa [laneStep, hv] using ordered_before_append _ _ h
      · simp [laneStep, hv, OrderedBefore]
      · simp [laneStep, hv, OrderedBefore]

theorem runFrom_contributors (c : Config) (s : State c) (history : List Frame)
    (h : ∀ i, OrderedBefore (s.cells i).contributors s.ticks) :
    ∀ i, OrderedBefore ((runFrom c s history).cells i).contributors
      (runFrom c s history).ticks := by
  induction history generalizing s with
  | nil => exact h
  | cons a rest ih =>
      apply ih
      intro i
      exact lane_step_contributors _ _ _ _ _ _ (h i)

theorem contributor_identity_and_order (c : Config) (history : List Frame)
    (i : Fin c.lanes.length) :
    ((run c history).cells i).contributors.Pairwise (fun a b => a < b) ∧
    ∀ clock ∈ ((run c history).cells i).contributors, clock < history.length := by
  have h := runFrom_contributors c (initial c) history
    (by intro j; simp [initial, initialCell, OrderedBefore]) i
  simpa [run, OrderedBefore, runFrom_ticks, initial] using h

theorem lane_step_live (lane : Lane) (cell : Cell) (reset enable : Bool)
    (input : Int) (clock : Nat) (value : Int)
    (h : cell.value = some value) (hf : lane.overflow ≠ .flag) :
    ∃ y, (laneStep lane reset enable clock input cell).value = some y := by
  cases reset <;> cases enable <;> simp [laneStep, h, nonflag_total lane hf]

theorem runFrom_live (c : Config) (s : State c) (history : List Frame)
    (hf : ∀ i : Fin c.lanes.length, c.lanes[i].overflow ≠ .flag)
    (hs : ∀ i, ∃ y, (s.cells i).value = some y) :
    ∀ i, ∃ y, ((runFrom c s history).cells i).value = some y := by
  induction history generalizing s with
  | nil => exact hs
  | cons a rest ih =>
      apply ih
      intro i
      obtain ⟨old, ho⟩ := hs i
      exact lane_step_live _ _ _ _ _ _ old ho (hf i)

/-- Wrap and saturation never need an environmental fairness hypothesis: their
register value exists after every finite input prefix, even during stalls. -/
theorem nonflag_unbounded_progress (c : Config) (history : List Frame)
    (hf : ∀ i : Fin c.lanes.length, c.lanes[i].overflow ≠ .flag) :
    ∀ i, ∃ y, ((run c history).cells i).value = some y := by
  apply runFrom_live c (initial c) history hf
  intro i
  exact ⟨0, rfl⟩

theorem lane_step_zero (lane : Lane) (cell : Cell) (reset enable : Bool) (clock : Nat)
    (h : cell.value = some 0) :
    (laneStep lane reset enable clock 0 cell).value = some 0 := by
  cases reset <;> cases enable <;> simp [laneStep, h, normalization_zero]

theorem runFrom_zero (c : Config) (s : State c) (history : List Frame)
    (hs : ∀ i, (s.cells i).value = some 0)
    (hh : ∀ a ∈ history, a.data = 0) :
    ∀ i, ((runFrom c s history).cells i).value = some 0 := by
  induction history generalizing s with
  | nil => exact hs
  | cons a rest ih =>
      apply ih
      · intro i
        have ha := hh a (by simp)
        simpa [step, ha, lane_input_zero] using
          lane_step_zero c.lanes[i] (s.cells i) (resetAt c i.val a) (enableAt c i.val a) s.ticks (hs i)
      · intro b hb
        exact hh b (by simp [hb])

/-- Satisfiable fault-free histories for every lane count, all widths/types,
all overflow modes and every legal control history. -/
theorem all_modes_zero_history (c : Config) (history : List Frame)
    (hh : ∀ a ∈ history, a.data = 0) :
    ∀ i, ((run c history).cells i).value = some 0 :=
  runFrom_zero c (initial c) history (fun _ => rfl) hh

theorem sequence_words_total (words : List (Option (Nat × Nat)))
    (h : ∀ word ∈ words, ∃ w, word = some w) :
    ∃ ws, sequenceWords words = some ws := by
  induction words with
  | nil => exact ⟨[], rfl⟩
  | cons word rest ih =>
      obtain ⟨w, hw⟩ := h word (by simp)
      obtain ⟨ws, hws⟩ := ih (by intro x hx; exact h x (by simp [hx]))
      exact ⟨w :: ws, by simp [sequenceWords, hw, hws]⟩

theorem output_available (c : Config) (s : State c) (hne : c.lanes.isEmpty = false)
    (h : ∀ i, ∃ x, (s.cells i).value = some x) :
    ∃ bits, (output c s).packed = some bits := by
  have hw : ∀ word ∈ laneWords c s.cells, ∃ w, word = some w := by
    intro word hword
    simp only [laneWords, List.mem_ofFn] at hword
    obtain ⟨i, rfl⟩ := hword
    obtain ⟨x, hx⟩ := h i
    simp [hx]
  obtain ⟨ws, hs⟩ := sequence_words_total _ hw
  exact ⟨packMachine 0 ws, by simp [output, hne, hs]⟩

theorem nonflag_public_progress (c : Config) (history : List Frame)
    (hne : c.lanes.isEmpty = false)
    (hf : ∀ i : Fin c.lanes.length, c.lanes[i].overflow ≠ .flag) :
    ∃ bits, (output c (run c history)).packed = some bits :=
  output_available c (run c history) hne (nonflag_unbounded_progress c history hf)

theorem all_modes_productive_history (c : Config) (history : List Frame)
    (hne : c.lanes.isEmpty = false) (hh : ∀ a ∈ history, a.data = 0) :
    ∃ bits, (output c (run c history)).packed = some bits := by
  apply output_available c (run c history) hne
  intro i
  exact ⟨0, all_modes_zero_history c history hh i⟩

theorem packed_polynomial_bound (words : List (Nat × Nat))
    (h : ∀ word ∈ words, word.2 < 2 ^ word.1) :
    packContract words < 2 ^ totalWidth words := by
  induction words with
  | nil => simp [packContract, totalWidth]
  | cons word rest ih =>
      rcases word with ⟨width, bits⟩
      have hb := h (width, bits) (by simp)
      have hr := ih (by intro w hw; exact h w (by simp [hw]))
      have hp : 0 < 2 ^ totalWidth rest := Nat.pow_pos (by decide)
      have hm : (bits + 1) * 2 ^ totalWidth rest ≤ 2 ^ width * 2 ^ totalWidth rest :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hb)
      have hl : bits * 2 ^ totalWidth rest + packContract rest <
          (bits + 1) * 2 ^ totalWidth rest := by
        rw [Nat.add_mul]
        simp only [Nat.one_mul]
        omega
      simpa [packContract, totalWidth, Nat.pow_add] using Nat.lt_of_lt_of_le hl hm

theorem sequence_words_preserves (words : List (Option (Nat × Nat))) (ws : List (Nat × Nat))
    (h : sequenceWords words = some ws)
    (hw : ∀ word ∈ words, ∀ w, word = some w → w.2 < 2 ^ w.1) :
    ∀ w ∈ ws, w.2 < 2 ^ w.1 := by
  induction words generalizing ws with
  | nil => simp [sequenceWords] at h; subst ws; simp
  | cons word rest ih =>
      cases word with
      | none => simp [sequenceWords] at h
      | some w =>
          cases hr : sequenceWords rest with
          | none => simp [sequenceWords, hr] at h
          | some tail =>
              simp [sequenceWords, hr] at h
              subst ws
              intro v hv
              rcases List.mem_cons.mp hv with heq | hv
              · rw [heq]
                exact hw (some w) (by simp) w rfl
              · exact ih tail hr (by intro a ha; exact hw a (by simp [ha])) v hv

theorem every_present_bus_has_bounded_width (c : Config) (s : State c)
    (ws : List (Nat × Nat)) (h : sequenceWords (laneWords c s.cells) = some ws) :
    packMachine 0 ws < 2 ^ totalWidth ws := by
  have hh := sequence_words_preserves (laneWords c s.cells) ws h
  have hw : ∀ w ∈ ws, w.2 < 2 ^ w.1 := by
    apply hh
    intro word hword w hw
    simp only [laneWords, List.mem_ofFn] at hword
    obtain ⟨i, rfl⟩ := hword
    cases hv : (s.cells i).value with
    | none => simp [hv] at hw
    | some v =>
        simp [hv] at hw
        subst w
        exact encode_bits_bound _ _
  simpa [concatenation_refinement] using packed_polynomial_bound ws hw

/-- The public packed representation really decodes to the represented
numerator; this closes the shared encode/decode primitive boundary. -/
theorem decode_encode_roundtrip (kind : InputKind) (width : Nat) (x : Int)
    (h : representable kind width x) :
    decodeBits kind width (encodeBits width x) = x := by
  have hp := modulus_positive width
  have hn := Int.emod_nonneg x (by omega : modulus width ≠ 0)
  have he : Int.ofNat (encodeBits width x) = x % modulus width := by
    simpa [encodeBits] using Int.toNat_of_nonneg hn
  have hm : (x % modulus width - lowerBound kind width) % modulus width =
      (x - lowerBound kind width) % modulus width := by
    rw [Int.sub_emod, Int.sub_emod]
    simp
  have hx := normalization_exact (Lane.mk width width 0 kind .wrap) x h
  unfold decodeBits
  rw [he, hm]
  simpa [normalize] using hx

theorem encode_decode_residue (kind : InputKind) (width bits : Nat) :
    encodeBits width (decodeBits kind width bits) = bits % 2 ^ width := by
  unfold encodeBits decodeBits
  have hm : (((Int.ofNat bits - lowerBound kind width) % modulus width +
      lowerBound kind width) % modulus width) = Int.ofNat bits % modulus width := by
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
    rw [Int.sub_add_cancel]
  rw [hm]
  rw [Int.toNat_emod (by simp [Int.ofNat_eq_natCast]) (Int.le_of_lt (modulus_positive width))]
  rfl

def CellBounded (lane : Lane) (cell : Cell) : Prop :=
  ∀ x, cell.value = some x → representable lane.kind lane.outputWidth x

theorem lane_step_bounded (lane : Lane) (cell : Cell) (reset enable : Bool)
    (clock : Nat) (input : Int) (h : CellBounded lane cell) :
    CellBounded lane (laneStep lane reset enable clock input cell) := by
  intro x hx
  cases hv : cell.value with
  | none => simp [laneStep, hv] at hx
  | some old =>
      cases reset <;> cases enable <;> simp [laneStep, hv] at hx
      · exact h x (by simp [hv, hx])
      · exact normalization_bounds lane (old + input) x hx
      · exact normalization_bounds lane input x hx
      · exact normalization_bounds lane input x hx

theorem runFrom_bounded (c : Config) (s : State c) (history : List Frame)
    (h : ∀ i : Fin c.lanes.length, CellBounded c.lanes[i] (s.cells i)) :
    ∀ i : Fin c.lanes.length, CellBounded c.lanes[i] ((runFrom c s history).cells i) := by
  induction history generalizing s with
  | nil => exact h
  | cons a rest ih =>
      apply ih
      intro i
      exact lane_step_bounded _ _ _ _ _ _ (h i)

theorem run_numerical_bounds (c : Config) (history : List Frame) (i : Fin c.lanes.length)
    (x : Int) (h : ((run c history).cells i).value = some x) :
    representable c.lanes[i].kind c.lanes[i].outputWidth x := by
  apply runFrom_bounded c (initial c) history ?_ i x h
  intro j y hy
  simp [initial, initialCell] at hy
  subst y
  exact bounds_contain_zero _ _

theorem output_lane_decode (c : Config) (history : List Frame) (i : Fin c.lanes.length)
    (x : Int) (h : ((run c history).cells i).value = some x) :
    decodeBits c.lanes[i].kind c.lanes[i].outputWidth
      (encodeBits c.lanes[i].outputWidth x) = x :=
  decode_encode_roundtrip _ _ x (run_numerical_bounds c history i x h)

/-- Independent destructive unpacker, distinct from the concatenating machine.
Each step removes exactly the already observed most significant field. -/
def unpackWords : List Nat → Nat → List Nat
  | [], _ => []
  | width :: widths, word =>
      sliceBits word width widths.sum :: unpackWords widths (word % 2 ^ widths.sum)

theorem packed_head_decode (width bits : Nat) (rest : List (Nat × Nat))
    (hb : bits < 2 ^ width) (hr : ∀ w ∈ rest, w.2 < 2 ^ w.1) :
    sliceBits (packContract ((width, bits) :: rest)) width (totalWidth rest) = bits := by
  have ht := packed_polynomial_bound rest hr
  have hp : 0 < 2 ^ totalWidth rest := Nat.pow_pos (by decide)
  unfold sliceBits packContract
  rw [Nat.add_comm (bits * 2 ^ totalWidth rest), Nat.add_mul_div_right _ _ hp,
    Nat.div_eq_of_lt ht]
  simp [Nat.mod_eq_of_lt hb]

theorem packed_tail_decode (width bits : Nat) (rest : List (Nat × Nat))
    (hr : ∀ w ∈ rest, w.2 < 2 ^ w.1) :
    packContract ((width, bits) :: rest) % 2 ^ totalWidth rest = packContract rest := by
  have ht := packed_polynomial_bound rest hr
  simp [packContract, Nat.add_mod, Nat.mod_eq_of_lt ht]

/-- Every packed lane is recoverable in the original order, including equal
payloads and one-bit/one-lane fields. -/
theorem packed_bus_roundtrip (words : List (Nat × Nat))
    (h : ∀ w ∈ words, w.2 < 2 ^ w.1) :
    unpackWords (words.map Prod.fst) (packMachine 0 words) = words.map Prod.snd := by
  have hp : packMachine 0 words = packContract words := by
    simpa using concatenation_refinement words 0
  rw [hp]
  clear hp
  induction words with
  | nil => rfl
  | cons word rest ih =>
      rcases word with ⟨width, bits⟩
      have hb := h (width, bits) (by simp)
      have hr : ∀ w ∈ rest, w.2 < 2 ^ w.1 := by
        intro w hw
        exact h w (by simp [hw])
      simp only [List.map_cons, unpackWords]
      change sliceBits (packContract ((width, bits) :: rest)) width (totalWidth rest) ::
        unpackWords (rest.map Prod.fst)
          (packContract ((width, bits) :: rest) % 2 ^ totalWidth rest) =
        bits :: rest.map Prod.snd
      rw [packed_head_decode width bits rest hb hr, packed_tail_decode width bits rest hr,
        ih hr]

def exactEventValue (previous : Int) (event : Event) : Int :=
  match event.action with
  | .load => event.numerator
  | .add => previous + event.numerator

def exactAccumulator : Int → List Event → Int
  | previous, [] => previous
  | previous, event :: rest => exactAccumulator (exactEventValue previous event) rest

/-- Input-side headroom condition: every unquantized partial accumulation since
the latest reset is representable. It refers only to input events and arithmetic,
never to machine states, output presence or a desired refinement conclusion. -/
def InputHeadroom (lane : Lane) : Int → List Event → Prop
  | _, [] => True
  | previous, event :: rest =>
      representable lane.kind lane.outputWidth (exactEventValue previous event) ∧
      InputHeadroom lane (exactEventValue previous event) rest

theorem event_contract_exact (lane : Lane) (cell : Cell) (value : Int) (event : Event)
    (hc : cell.value = some value)
    (hh : representable lane.kind lane.outputWidth (exactEventValue value event)) :
    (eventContract lane cell event).value = some (exactEventValue value event) := by
  have hn := normalization_exact lane (exactEventValue value event) hh
  rw [arithmetic_refinement] at hn
  cases ha : event.action <;> simp_all [eventContract, exactEventValue]

theorem fold_contract_headroom (lane : Lane) (events : List Event) (cell : Cell) (value : Int)
    (hc : cell.value = some value) (hh : InputHeadroom lane value events) :
    (foldContract lane cell events).value = some (exactAccumulator value events) := by
  induction events generalizing cell value with
  | nil => exact hc
  | cons event rest ih =>
      obtain ⟨he, hr⟩ := hh
      have hv := event_contract_exact lane cell value event hc he
      simpa [foldContract, exactAccumulator] using
        ih (eventContract lane cell event) (exactEventValue value event) hv hr

/-- Exact arithmetic and continued production, including flag-as-error, under
an explicit satisfiable input-side headroom condition for arbitrary histories. -/
theorem headroom_exact_run (c : Config) (history : List Frame) (i : Fin c.lanes.length)
    (hh : InputHeadroom c.lanes[i] 0 (selectedEvents c i 0 history)) :
    ((run c history).cells i).value =
      some (exactAccumulator 0 (selectedEvents c i 0 history)) := by
  rw [all_histories_contract]
  exact fold_contract_headroom c.lanes[i] (selectedEvents c i 0 history) initialCell 0 rfl hh

theorem headroom_public_progress (c : Config) (history : List Frame)
    (hne : c.lanes.isEmpty = false)
    (hh : ∀ i : Fin c.lanes.length,
      InputHeadroom c.lanes[i] 0 (selectedEvents c i 0 history)) :
    ∃ bits, (output c (run c history)).packed = some bits := by
  apply output_available c (run c history) hne
  intro i
  exact ⟨_, headroom_exact_run c history i (hh i)⟩

theorem sequenced_width_metadata (n : Nat) (widths : Fin n → Nat)
    (values : Fin n → Option Int) (ws : List (Nat × Nat))
    (h : sequenceWords (List.ofFn fun i => (values i).map fun x =>
      (widths i, encodeBits (widths i) x)) = some ws) :
    ws.map Prod.fst = List.ofFn widths := by
  induction n generalizing ws with
  | zero => simp [sequenceWords] at h; subst ws; rfl
  | succ n ih =>
      simp only [List.ofFn_succ] at h
      cases hv : values 0 with
      | none => simp [sequenceWords, hv] at h
      | some x =>
          cases hs : sequenceWords (List.ofFn fun i : Fin n =>
              (values i.succ).map fun y => (widths i.succ, encodeBits (widths i.succ) y)) with
          | none => simp [sequenceWords, hv, hs] at h
          | some rest =>
              simp [sequenceWords, hv, hs] at h
              subst ws
              simp only [List.map_cons, List.ofFn_succ]
              congr 1
              exact ih (fun i => widths i.succ) (fun i => values i.succ) rest hs

def publicOutputWidth (c : Config) : Nat :=
  (List.ofFn fun i : Fin c.lanes.length => c.lanes[i].outputWidth).sum

theorem output_bus_width (c : Config) (s : State c) (bits : Nat)
    (h : (output c s).packed = some bits) : bits < 2 ^ publicOutputWidth c := by
  simp only [output] at h
  split at h
  · contradiction
  · cases hs : sequenceWords (laneWords c s.cells) with
    | none => simp [hs] at h
    | some ws =>
        simp [hs] at h
        subst bits
        have hw := sequenced_width_metadata c.lanes.length
          (fun i => c.lanes[i].outputWidth) (fun i => (s.cells i).value) ws hs
        have hb := every_present_bus_has_bounded_width c s ws hs
        simpa [totalWidth, publicOutputWidth, hw] using hb

end Casper.BusAccumulator

namespace Casper.BusAccumulator
namespace Simulink
open Casper.Simulink Casper.HW

variable (c : Config) (miscTy : Ty)

/-- Only free-running lanes have a common input delivery time. -/
def freeRunning : Bool := !c.lanes.isEmpty && !c.reset && !c.enable

def inputs : Ports :=
  ⟨{p // p ∈ inputPorts c}, fun p => match p.val with
    | .din => packed (c.lanes.map Lane.inputWidth).sum
    | .rst | .en => packed c.logicalCount
    | .misci => miscTy, freeRunning c⟩

def outputs : Ports :=
  ⟨{p // p ∈ outputPorts c}, fun p => match p.val with
    | .dout => packed (publicOutputWidth c)
    | .misco => miscTy, freeRunning c⟩

def frame (x : PortFrame (inputs c miscTy)) : Frame :=
  let read := fun p => if h : p ∈ inputPorts c then (x.data ⟨p, h⟩).toNat else 0
  ⟨read .din, read .rst, read .en, read .misci⟩

/-- Clock t observes the registers after exactly the first t input frames. -/
def history (x : Stream (inputs c miscTy)) (t : Nat) : List Frame :=
  (List.range t).map fun k => frame c miscTy (x k)

def decode (x : Stream (inputs c miscTy)) (t : Nat) (y : Output) :
    PortFrame (outputs c miscTy) :=
  ⟨fun i => BitVec.ofNat _ (match i.val with
    | .dout => y.packed.getD 0
    | .misco => y.misc.getD 0), shift 1 false (pulses x) t⟩

def block : SimulinkBlock (inputs c miscTy) (outputs c miscTy) :=
  ⟨fun x t => decode c miscTy x t (output c (run c (history c miscTy x t)))⟩

theorem spec :
    Spec (block c miscTy) (fun x t =>
      decode c miscTy x t (publicContract c (history c miscTy x t))) := by
  intro x
  funext t
  exact congrArg (decode c miscTy x t) (complete_contract c _)

theorem sync (h : freeRunning c = true) : SyncContract (block c miscTy) 1 := by
  refine ⟨h, h, fun x => ?_⟩
  funext t
  simp only [pulses, PortFrame.sync, block, decode, outputs, inputs, h, Bool.true_and]

end Simulink
end Casper.BusAccumulator
