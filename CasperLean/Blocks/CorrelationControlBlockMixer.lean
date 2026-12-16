import Std
import Lean.Elab.Tactic.Omega

/-!
The pinned `system_11.xml` mixer, with all eight lanes and arbitrary legal
selector histories. Primitive results are signed eight-bit codes with seven
fractional bits. External input codes are integers so that reinterpreting an
inherited input width does not silently restrict the input to eight bits.
`none` means a pipeline slot without an input event; it is not a physical valid
port or an assertion about vendor power-up register values.
-/
namespace CasperLean.CorrelationControlBlock.Mixer

abbrev Lane := Fin 8
abbrev Bank := Fin 4
abbrev Mode := Fin 6
abbrev Stream (α : Type) := Nat → Option α
abbrev Inputs := Nat → Lane → Int
abbrev Selectors := Nat → Mode
abbrev Noise := Nat → Bank → Option Int

/-- Classification of the represented mux domain, not a claimed vendor error. -/
def modelSelector (raw : Int) : Option Mode :=
  if h : 0 ≤ raw ∧ raw < 6 then some ⟨raw.toNat, by omega⟩ else none

theorem modelSelector_negative (raw : Int) (h : raw < 0) :
    modelSelector raw = none := by
  simp [modelSelector, show ¬ (0 ≤ raw ∧ raw < 6) by omega]

theorem modelSelector_too_large (raw : Int) (h : 6 ≤ raw) :
    modelSelector raw = none := by
  simp [modelSelector, show ¬ (0 ≤ raw ∧ raw < 6) by omega]

theorem modelSelector_six_modes :
    (List.range 6).map (fun n => (modelSelector (Int.ofNat n)).map Fin.val) =
      [some 0, some 1, some 2, some 3, some 4, some 5] := by decide

/-- Signed two's-complement wrapping; integer `%` has a positive divisor. -/
def wrap8 (n : Int) : Int := (n + 128) % 256 - 128

/-- Drop fractional bits toward minus infinity, then wrap to signed eight bits. -/
def mul8 (a b : Int) : Int := wrap8 (a * b / 128)
def add8 (a b : Int) : Int := wrap8 (a + b)

theorem wrap8_bounds (n : Int) : -128 ≤ wrap8 n ∧ wrap8 n < 128 := by
  unfold wrap8
  omega

theorem multiplication_exact (a b : Int) :
    mul8 a b = ((a * b / 128 + 128) % 256 - 128) := rfl

theorem negative_truncation_witness : mul8 (-1) 109 = -1 := by decide
theorem addition_wrap_witness : add8 100 100 = -56 := by decide

/-- Lane pairs (0,4), (1,5), (2,6), (3,7) share one internal noise bank. -/
def bank (lane : Lane) : Bank := ⟨lane.val % 4, Nat.mod_lt _ (by decide)⟩
def preGain (lane : Lane) : Int := if lane.val < 4 then 109 else 127

def mainGain (mode : Mode) : Int :=
  match mode.val with
  | 4 => 96
  | 5 => 0
  | _ => 127

def commonGain (mode : Mode) : Int :=
  match mode.val with
  | 0 => 127
  | 1 => 22
  | 2 => 38
  | 3 => 61
  | 4 => 104
  | _ => 117

def equalizer (lane : Lane) (mode : Mode) : Int :=
  match mode.val with
  | 0 => 127
  | 1 => 122
  | 2 => 119
  | 3 => 111
  | 4 => 107
  | _ => if lane.val < 4 then 127 else 117

/-- Source coefficient tables, separately stated from the executable branches. -/
def mainTable : List Int := [127, 127, 127, 127, 96, 0]
def commonTable : List Int := [127, 22, 38, 61, 104, 117]
def eqFirstTable : List Int := [127, 122, 119, 111, 107, 127]
def eqLastTable : List Int := [127, 122, 119, 111, 107, 117]

theorem coefficient_tables (lane : Lane) (mode : Mode) :
    mainGain mode = mainTable.getD mode.val 0 ∧
    commonGain mode = commonTable.getD mode.val 0 ∧
    equalizer lane mode =
      (if lane.val < 4 then eqFirstTable else eqLastTable).getD mode.val 0 := by
  exact (by decide : ∀ (lane : Lane) (mode : Mode),
    mainGain mode = mainTable.getD mode.val 0 ∧
    commonGain mode = commonTable.getD mode.val 0 ∧
    equalizer lane mode =
      (if lane.val < 4 then eqFirstTable else eqLastTable).getD mode.val 0) lane mode

/-- Each recursive layer is one always-clocked register, initially unfilled. -/
def delay {α : Type} : Nat → Stream α → Stream α
  | 0, x, t => x t
  | _ + 1, _, 0 => none
  | d + 1, x, t + 1 => delay d x t

theorem delay_shift {α : Type} (d : Nat) (x : Stream α) (t : Nat) :
    delay d x (t + d) = x t := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Nat.add_succ]
    exact ih

theorem delay_unfilled {α : Type} (d : Nat) (x : Stream α) (t : Nat)
    (h : t < d) : delay d x t = none := by
  induction d generalizing t with
  | zero => omega
  | succ d ih =>
    cases t with
    | zero => rfl
    | succ t => exact ih t (Nat.lt_of_succ_lt_succ h)

def both (f : Int → Int → Int) (a b : Option Int) : Option Int :=
  match a, b with
  | some a, some b => some (f a b)
  | _, _ => none

def preStage (input : Inputs) (t : Nat) (lane : Lane) : Option Int :=
  delay 3 (fun s => some (mul8 (input s lane) (preGain lane))) t

def mainStage (input : Inputs) (sel : Selectors) (t : Nat) (lane : Lane) : Option Int :=
  delay 3 (fun s => (preStage input s lane).map (fun a => mul8 a (mainGain (sel s)))) t

def commonStage (noise : Noise) (sel : Selectors) (t : Nat) (b : Bank) : Option Int :=
  delay 3 (fun s => (noise s b).map (fun a => mul8 a (commonGain (sel s)))) t

def gateStage (noise : Noise) (sel : Selectors) (t : Nat) (lane : Lane) : Option Int :=
  if (sel t).val = 0 then some 0 else commonStage noise sel t (bank lane)

def sumStage (input : Inputs) (sel : Selectors) (noise : Noise)
    (t : Nat) (lane : Lane) : Option Int :=
  delay 1 (fun s => both add8 (mainStage input sel s lane) (gateStage noise sel s lane)) t

def circuitOutput (input : Inputs) (sel : Selectors) (noise : Noise)
    (t : Nat) (lane : Lane) : Option Int :=
  delay 3 (fun s => (sumStage input sel noise s lane).map
    (fun a => mul8 a (equalizer lane (sel s)))) t

/-- Actual finite register state for one three-cycle multiplier pipeline. -/
structure Registers where
  first : Option Int
  second : Option Int
  third : Option Int

def Registers.empty : Registers := ⟨none, none, none⟩
def Registers.tick (r : Registers) (v : Option Int) : Registers := ⟨v, r.first, r.second⟩
def Registers.run (x : Stream Int) : Nat → Registers
  | 0 => Registers.empty
  | t + 1 => (Registers.run x t).tick (x t)

theorem registers_equiv (x : Stream Int) (t : Nat) :
    (Registers.run x t).third = delay 3 x t := by
  cases t with
  | zero => rfl
  | succ t =>
    cases t with
    | zero => rfl
    | succ t =>
      cases t with
      | zero => rfl
      | succ t => rfl

structure State where
  pre : Lane → Registers
  main : Lane → Registers
  common : Bank → Registers
  sum : Lane → Option Int
  final : Lane → Registers

def emptyState : State :=
  ⟨fun _ => Registers.empty, fun _ => Registers.empty, fun _ => Registers.empty,
    fun _ => none, fun _ => Registers.empty⟩

/-- All registers update simultaneously; the zero-latency muxes use this clock's selector. -/
def tick (s : State) (input : Lane → Int) (sel : Mode) (noise : Bank → Option Int) : State :=
  { pre := fun lane => (s.pre lane).tick (some (mul8 (input lane) (preGain lane)))
    main := fun lane => (s.main lane).tick
      ((s.pre lane).third.map (fun a => mul8 a (mainGain sel)))
    common := fun b => (s.common b).tick ((noise b).map (fun a => mul8 a (commonGain sel)))
    sum := fun lane => both add8 (s.main lane).third
      (if sel.val = 0 then some 0 else (s.common (bank lane)).third)
    final := fun lane => (s.final lane).tick
      ((s.sum lane).map (fun a => mul8 a (equalizer lane sel))) }

def run (input : Inputs) (sel : Selectors) (noise : Noise) : Nat → State
  | 0 => emptyState
  | t + 1 => tick (run input sel noise t) (input t) (sel t) (noise t)

def execute (input : Inputs) (sel : Selectors) (noise : Noise)
    (t : Nat) (lane : Lane) : Option Int := (run input sel noise t).final lane |>.third

/-- Compositional register-state interpretation of the source graph. -/
def stateAt (input : Inputs) (sel : Selectors) (noise : Noise) (t : Nat) : State :=
  { pre := fun lane => Registers.run (fun s => some (mul8 (input s lane) (preGain lane))) t
    main := fun lane => Registers.run
      (fun s => (preStage input s lane).map (fun a => mul8 a (mainGain (sel s)))) t
    common := fun b => Registers.run
      (fun s => (noise s b).map (fun a => mul8 a (commonGain (sel s)))) t
    sum := fun lane => sumStage input sel noise t lane
    final := fun lane => Registers.run (fun s => (sumStage input sel noise s lane).map
      (fun a => mul8 a (equalizer lane (sel s)))) t }

theorem stateAt_initial (input : Inputs) (sel : Selectors) (noise : Noise) :
    stateAt input sel noise 0 = emptyState := rfl

theorem stateAt_step (input : Inputs) (sel : Selectors) (noise : Noise) (t : Nat) :
    stateAt input sel noise (t + 1) =
      tick (stateAt input sel noise t) (input t) (sel t) (noise t) := by
  simp only [stateAt, tick, Registers.run, registers_equiv, preStage, mainStage,
    commonStage, gateStage, sumStage, delay]

theorem run_eq_stateAt (input : Inputs) (sel : Selectors) (noise : Noise) (t : Nat) :
    run input sel noise t = stateAt input sel noise t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run, ih, ← stateAt_step]

theorem execute_eq_circuit (input : Inputs) (sel : Selectors) (noise : Noise)
    (t : Nat) (lane : Lane) :
    execute input sel noise t lane = circuitOutput input sel noise t lane := by
  rw [execute, run_eq_stateAt]
  exact registers_equiv _ t

/-- Public arithmetic specification, independent of the register interpreter.
The input origin is `t`; main/common coefficients use `t+3`, the common-noise
bypass uses `t+6`, and the final equalizer uses `t+7`.
-/
def sampleValue (inputCode commonCode : Int) (lane : Lane) (scaleMode eqMode : Mode) : Int :=
  wrap8 (wrap8 (wrap8 ((wrap8 (inputCode * (if lane.val < 4 then 109 else 127) / 128)) *
      mainTable.getD scaleMode.val 0 / 128) +
      commonCode) * (if lane.val < 4 then eqFirstTable else eqLastTable).getD eqMode.val 0 / 128)

theorem sampleValue_bounds (inputCode commonCode : Int) (lane : Lane)
    (scaleMode eqMode : Mode) :
    -128 ≤ sampleValue inputCode commonCode lane scaleMode eqMode ∧
      sampleValue inputCode commonCode lane scaleMode eqMode < 128 := by
  exact wrap8_bounds _

def sampleContract (input : Inputs) (sel : Selectors) (noise : Noise)
    (t : Nat) (lane : Lane) : Option Int :=
  if (sel (t + 6)).val = 0 then
    some (sampleValue (input t lane) 0 lane (sel (t + 3)) (sel (t + 7)))
  else (noise (t + 3) (bank lane)).map (fun commonCode =>
    sampleValue (input t lane)
      (wrap8 (commonCode * commonTable.getD (sel (t + 3)).val 0 / 128))
      lane (sel (t + 3)) (sel (t + 7)))

def publicContract (input : Inputs) (sel : Selectors) (noise : Noise)
    (t : Nat) (lane : Lane) : Option Int :=
  if t < 10 then none else sampleContract input sel noise (t - 10) lane

theorem preStage_at (input : Inputs) (t : Nat) (lane : Lane) :
    preStage input (t + 3) lane = some (mul8 (input t lane) (preGain lane)) :=
  delay_shift 3 _ t

theorem mainStage_at (input : Inputs) (sel : Selectors) (t : Nat) (lane : Lane) :
    mainStage input sel (t + 6) lane =
      some (mul8 (mul8 (input t lane) (preGain lane)) (mainGain (sel (t + 3)))) := by
  change delay 3 _ ((t + 3) + 3) = _
  rw [delay_shift]
  simp only [preStage_at, Option.map_some]

theorem commonStage_at (noise : Noise) (sel : Selectors) (t : Nat) (b : Bank) :
    commonStage noise sel (t + 3) b =
      (noise t b).map (fun a => mul8 a (commonGain (sel t))) := delay_shift 3 _ t

theorem circuitOutput_at (input : Inputs) (sel : Selectors) (noise : Noise)
    (t : Nat) (lane : Lane) :
    circuitOutput input sel noise (t + 10) lane = sampleContract input sel noise t lane := by
  change delay 3 _ ((t + 7) + 3) = _
  rw [delay_shift]
  change Option.map _ (delay 1 _ ((t + 6) + 1)) = _
  rw [delay_shift]
  rw [mainStage_at]
  unfold gateStage
  have hn := commonStage_at noise sel (t + 3) (bank lane)
  change commonStage noise sel (t + 6) (bank lane) = _ at hn
  rw [hn]
  have hc := coefficient_tables lane (sel (t + 3))
  have he := (coefficient_tables lane (sel (t + 7))).2.2
  by_cases h : (sel (t + 6)).val = 0
  · simp [h, both, sampleContract, sampleValue, mul8, add8, preGain, hc.1, he]
  · cases hnval : noise (t + 3) (bank lane) with
    | none => simp [h, hnval, both, sampleContract]
    | some value =>
      simp [h, hnval, both, sampleContract, sampleValue, mul8, add8, preGain,
        hc.1, hc.2.1, he]

theorem mainStage_unfilled (input : Inputs) (sel : Selectors) (t : Nat) (lane : Lane)
    (h : t < 6) : mainStage input sel t lane = none := by
  by_cases h3 : t < 3
  · exact delay_unfilled 3 _ t h3
  · have ht : t = (t - 3) + 3 := by omega
    unfold mainStage
    rw [ht, delay_shift]
    have hp := delay_unfilled 3 (fun s => some (mul8 (input s lane) (preGain lane)))
      (t - 3) (by omega : t - 3 < 3)
    simp only [preStage, hp, Option.map_none]

theorem sumStage_unfilled (input : Inputs) (sel : Selectors) (noise : Noise)
    (t : Nat) (lane : Lane) (h : t < 7) : sumStage input sel noise t lane = none := by
  cases t with
  | zero => rfl
  | succ t =>
    change both add8 (mainStage input sel t lane) (gateStage noise sel t lane) = none
    rw [mainStage_unfilled input sel t lane (by omega)]
    rfl

theorem circuitOutput_unfilled (input : Inputs) (sel : Selectors) (noise : Noise)
    (t : Nat) (lane : Lane) (h : t < 10) : circuitOutput input sel noise t lane = none := by
  by_cases h3 : t < 3
  · exact delay_unfilled 3 _ t h3
  · have ht : t = (t - 3) + 3 := by omega
    unfold circuitOutput
    rw [ht, delay_shift]
    rw [sumStage_unfilled input sel noise (t - 3) lane (by omega)]
    rfl

/-- Complete all-clock equivalence of executable state transitions and public specification. -/
theorem contract (input : Inputs) (sel : Selectors) (noise : Noise)
    (t : Nat) (lane : Lane) :
    execute input sel noise t lane = publicContract input sel noise t lane := by
  rw [execute_eq_circuit]
  unfold publicContract
  by_cases h : t < 10
  · rw [if_pos h, circuitOutput_unfilled input sel noise t lane h]
  · rw [if_neg h]
    have ht : t = (t - 10) + 10 := by omega
    calc
      circuitOutput input sel noise t lane =
          circuitOutput input sel noise ((t - 10) + 10) lane := congrArg _ ht
      _ = sampleContract input sel noise (t - 10) lane := circuitOutput_at _ _ _ _ _

theorem exact_latency (input : Inputs) (sel : Selectors) (noise : Noise)
    (t : Nat) (lane : Lane) :
    execute input sel noise (t + 10) lane = sampleContract input sel noise t lane := by
  rw [execute_eq_circuit, circuitOutput_at]

theorem progress (input : Inputs) (sel : Selectors) (noise : Noise)
    (t : Nat) (lane : Lane) (value : Int) (h : noise (t + 3) (bank lane) = some value) :
    ∃ output, execute input sel noise (t + 10) lane = some output := by
  rw [exact_latency]
  unfold sampleContract
  split <;> simp [h]

/-- Arrival-time identity is injective even if different events have identical payloads. -/
theorem no_duplicate_event_time (a b : Nat) (h : a + 10 = b + 10) : a = b := by omega

theorem no_reordering (a b : Nat) (h : a < b) : a + 10 < b + 10 := by omega

theorem always_clocked_state (input : Inputs) (sel : Selectors) (noise : Noise) (t : Nat) :
    run input sel noise (t + 1) = tick (run input sel noise t) (input t) (sel t) (noise t) := rfl

/-- Any inherited raw input width is interpreted as signed bits at binary point seven. -/
def fromBits (width : Lane → Nat) (input : (t : Nat) → (lane : Lane) → BitVec (width lane)) :
    Inputs := fun t lane => (input t lane).toInt

theorem bit_input_contract (width : Lane → Nat)
    (input : (t : Nat) → (lane : Lane) → BitVec (width lane))
    (sel : Selectors) (noise : Noise) (t : Nat) (lane : Lane) :
    execute (fromBits width input) sel noise t lane =
      publicContract (fromBits width input) sel noise t lane := contract _ _ _ _ _

/-- Arbitrary finite histories extend consistently; future inputs cannot affect past state. -/
theorem prefix_consistency (input input' : Inputs) (sel sel' : Selectors)
    (noise noise' : Noise) (n : Nat) :
    (∀ t, t < n → input t = input' t) →
    (∀ t, t < n → sel t = sel' t) →
    (∀ t, t < n → noise t = noise' t) →
    run input sel noise n = run input' sel' noise' n := by
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    intro hi hs hn
    have hip : ∀ t, t < n → input t = input' t := fun t ht =>
      hi t (Nat.lt_trans ht (Nat.lt_succ_self n))
    have hsp : ∀ t, t < n → sel t = sel' t := fun t ht =>
      hs t (Nat.lt_trans ht (Nat.lt_succ_self n))
    have hnp : ∀ t, t < n → noise t = noise' t := fun t ht =>
      hn t (Nat.lt_trans ht (Nat.lt_succ_self n))
    rw [run, run, ih hip hsp hnp, hi n (Nat.lt_succ_self n),
      hs n (Nat.lt_succ_self n), hn n (Nat.lt_succ_self n)]

def constantInput (code : Int) : Inputs := fun _ _ => code
def constantSelector (mode : Mode) : Selectors := fun _ => mode
def constantNoise (code : Int) : Noise := fun _ _ => some code

/-- Mode zero is attenuated, not a transparent bypass. -/
theorem bypass_attenuates_first :
    sampleContract (constantInput 64) (constantSelector ⟨0, by decide⟩) (constantNoise 64)
      0 ⟨0, by decide⟩ = some 52 := by decide

theorem bypass_attenuates_last :
    sampleContract (constantInput 64) (constantSelector ⟨0, by decide⟩) (constantNoise 64)
      0 ⟨4, by decide⟩ = some 61 := by decide

/-- Source EQ2 mode five is 117, while EQ1 mode five is 127. -/
theorem final_mode_pair_asymmetry :
    sampleContract (constantInput 0) (constantSelector ⟨5, by decide⟩) (constantNoise 64)
      0 ⟨0, by decide⟩ = some 57 ∧
    sampleContract (constantInput 0) (constantSelector ⟨5, by decide⟩) (constantNoise 64)
      0 ⟨4, by decide⟩ = some 53 := by decide

/-- The zero-latency injection gate observes clock six, not the input's clock zero. -/
def gateChange : Selectors := fun t => if t = 6 then ⟨0, by decide⟩ else ⟨1, by decide⟩

theorem changing_selector_witness :
    sampleContract (constantInput 0) gateChange (constantNoise 64) 0 ⟨0, by decide⟩ = some 0 ∧
    sampleContract (constantInput 0) (constantSelector ⟨1, by decide⟩) (constantNoise 64)
      0 ⟨0, by decide⟩ = some 10 := by decide

end CasperLean.CorrelationControlBlock.Mixer
