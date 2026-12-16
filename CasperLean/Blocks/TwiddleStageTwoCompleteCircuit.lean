import CasperLean.Core.Ports
import CasperLean.Blocks.TwiddleStageTwoCompleteConfig
import CasperLean.Blocks.TwiddleStageTwoCompleteNumeric
import CasperLean.Blocks.TwiddleStageTwoCompleteCounter

/-! Executable source-shaped stream network. Each delay/mux pipeline executes
recursive registers, and the phase counter executes its transition function.
The independent public specification uses one input-event index and a count of
enabled events strictly after the latest reset. This is a represented circuit,
not a claim about the repository's distinct Netlist.run interpreter. -/
namespace Casper.TwiddleStage2

abbrev Signal (α : Type) := Nat → Option α

def delay {α : Type} (d : Nat) (s : Signal α) (t : Nat) : Option α :=
  if d ≤ t then s (t - d) else none

/-- Register zero is the newest sample. Every register is initially absent;
absence describes model fill, not a physical vendor X or validity bit. -/
def register {α : Type} (s : Signal α) : Nat → Nat → Option α
  | 0, _ => none
  | t + 1, 0 => s t
  | t + 1, r + 1 => register s t r

def pipeline {α : Type} (d : Nat) (s : Signal α) (t : Nat) : Option α :=
  match d with
  | 0 => s t
  | r + 1 => register s t r

theorem delay_succ_succ {α : Type} (d t : Nat) (s : Signal α) :
    delay (d + 1) s (t + 1) = delay d s t := by
  simp [delay]

theorem register_exact {α : Type} (s : Signal α) (t r : Nat) :
    register s t r = delay (r + 1) s t := by
  induction t generalizing r with
  | zero => simp [register, delay]
  | succ t ih =>
    cases r with
    | zero => simp [register, delay]
    | succ r => rw [register, ih, delay_succ_succ]

@[simp] theorem pipeline_exact {α : Type} (d : Nat) (s : Signal α) (t : Nat) :
    pipeline d s t = delay d s t := by
  cases d with
  | zero => simp [pipeline, delay]
  | succ r => exact register_exact s t r

@[simp] theorem pipeline_as_delay {α : Type} (d : Nat) (s : Signal α) :
    pipeline d s = delay d s := by
  funext t
  exact pipeline_exact d s t

theorem pipeline_state_transition {α : Type} (s : Signal α) (t r : Nat) :
    register s (t + 1) 0 = s t ∧
    register s (t + 1) (r + 1) = register s t r := ⟨rfl, rfl⟩

@[simp] theorem delay_at_delivery {α : Type} (d k : Nat) (s : Signal α) :
    delay d s (k + d) = s k := by simp [delay]

theorem delay_compose {α : Type} (a b : Nat) (s : Signal α) (t : Nat) :
    delay a (delay b s) t = delay (b + a) s t := by
  unfold delay
  by_cases ha : a ≤ t
  · by_cases hb : b ≤ t - a
    · have hab : b + a ≤ t := by omega
      have he : t - a - b = t - (b + a) := by omega
      simp [ha, hb, hab, he]
    · have hab : ¬b + a ≤ t := by omega
      simp [ha, hb, hab]
  · have hab : ¬b + a ≤ t := by omega
    simp [ha, hab]

structure Token (α : Type) where
  event : Nat
  payload : α
  deriving DecidableEq

def tagged {α : Type} (s : Nat → α) : Signal (Token α) :=
  fun t => some ⟨t, s t⟩

def mapSignal {α β : Type} (f : α → β) (s : Signal (Token α)) : Signal (Token β) :=
  fun t => (s t).map (fun x => ⟨x.event, f x.payload⟩)

def selectSignal {α : Type} (select : Signal Bool) (a b : Signal α) : Signal α :=
  fun t => (select t).bind (fun choice => if choice then b t else a t)

def registeredMux {α : Type} (latency : Nat) (select : Signal Bool)
    (a b : Signal α) : Signal α := pipeline latency (selectSignal select a b)

abbrev Lane (c : Config) := Fin c.lanes
abbrev Bus (c : Config) := Lane c × Bool → Word c.widthTail
abbrev HalfBus (c : Config) := Lane c → Word c.widthTail

/-- Field index false is real, true imaginary; smaller indices occupy the
more-significant part of the external packed bus. -/
def fieldIndex {n : Nat} (p : Fin n × Bool) : Nat :=
  2 * p.1.val + if p.2 then 1 else 0

theorem fieldIndex_bound {n : Nat} (p : Fin n × Bool) : fieldIndex p < 2 * n := by
  have h := p.1.isLt
  unfold fieldIndex
  split <;> omega

theorem fieldIndex_injective {n : Nat} (p q : Fin n × Bool)
    (h : fieldIndex p = fieldIndex q) : p = q := by
  rcases p with ⟨i, b⟩
  rcases q with ⟨j, d⟩
  cases b <;> cases d <;> simp [fieldIndex] at h
  all_goals try omega
  all_goals have hij : i = j := Fin.ext (by omega)
  all_goals simp [hij]

structure History (c : Config) where
  ai : Nat → Bus c
  bi : Nat → Bus c
  sync : Nat → Bool
  valid : Nat → Bool

def delayedControl (d : Nat) (s : Nat → Bool) (t : Nat) : Bool :=
  (pipeline d (fun k => some (s k)) t).getD false

def resetPin (c : Config) (h : History c) : Nat → Bool := delayedControl c.bram h.sync
def enablePin (c : Config) (h : History c) : Nat → Bool :=
  if c.raw.async then delayedControl c.bram h.valid else fun _ => true
def phase (c : Config) (h : History c) (t : Nat) : Bool :=
  selector c.counterWidth (counter c.counterWidth (resetPin c h) (enablePin c h) t)

def specificationPhase (c : Config) (h : History c) (k : Nat) : Bool :=
  selector c.counterWidth
    (counterSpec c.counterWidth (counterHistory (resetPin c h) (enablePin c h) (k + c.bram)))

theorem phase_contract (c : Config) (h : History c) (k : Nat) :
    phase c h (k + c.bram) = specificationPhase c h k := by
  unfold phase specificationPhase
  rw [counter_eq_spec]

def laneNegate (c : Config) (x : Word c.widthTail) : Word c.widthTail :=
  if c.raw.floating then floatNeg x else satNeg x

def specificationNegate (c : Config) (x : Word c.widthTail) : Word c.widthTail :=
  if c.raw.floating then floatSpecWord x else fixedSpecWord x

theorem floating_lane_refinement (c : Config) (hf : c.raw.floating = true) (x : Word c.widthTail) :
    (c.widthTail + 1 : Int) = effectiveExp c.raw + effectiveFrac c.raw ∧
    floatNeg x = floatSpecWord x ∧ (floatNeg x).low = x.low ∧
    (floatNeg x).negative = !x.negative := by
  refine ⟨?_, ?_, floatNeg_payload x, floatNeg_sign x⟩
  · simp [c.width_exact, componentWidth, hf]
  · apply pack_injective
    rw [sign_flip_code_refinement, floatSpecWord, pack_unpack]

theorem laneNegate_contract (c : Config) (x : Word c.widthTail) :
    laneNegate c x = specificationNegate c x := by
  cases hf : c.raw.floating
  · simp [laneNegate, specificationNegate, hf, satNeg_word_contract]
  · simpa [laneNegate, specificationNegate, hf] using (floating_lane_refinement c hf x).2.1

def realInput (c : Config) (h : History c) : Signal (Token (HalfBus c)) :=
  tagged (fun t i => h.bi t (i, false))
def imagInput (c : Config) (h : History c) : Signal (Token (HalfBus c)) :=
  tagged (fun t i => h.bi t (i, true))
def negativeInput (c : Config) (h : History c) : Signal (Token (HalfBus c)) :=
  mapSignal (fun b i => laneNegate c (b i)) (realInput c h)

/-- Source names, connections, and pipeline lengths appear directly here. -/
def realOutput (c : Config) (h : History c) : Signal (Token (HalfBus c)) :=
  registeredMux c.post (fun t => some (phase c h t))
    (pipeline c.bram (realInput c h)) (pipeline c.bram (imagInput c h))

def imagOutput (c : Config) (h : History c) : Signal (Token (HalfBus c)) :=
  registeredMux 1 (pipeline (c.post - 1) (fun t => some (phase c h t)))
    (pipeline (c.post - 1) (pipeline c.bram (imagInput c h)))
    (pipeline c.tail (pipeline c.neg (negativeInput c h)))

structure BOutput (c : Config) where
  realEvent : Nat
  imagEvent : Nat
  data : Bus c

/-- Ghost tags retain both contributing event identities. Joining unequal
events cannot hide a misalignment by merely keeping one branch's tag. -/
def joinHalves (c : Config) (r i : Option (Token (HalfBus c))) : Option (BOutput c) :=
  match r, i with
  | some r, some i => some ⟨r.event, i.event, interleave (fun lane => (r.payload lane, i.payload lane))⟩
  | _, _ => none

structure Cycle (c : Config) where
  ao : Option (Token (Bus c))
  bwo : Option (BOutput c)
  syncOut : Option (Token Bool)
  dvo : Option (Token Bool)

def execute (c : Config) (h : History c) (t : Nat) : Cycle c :=
  { ao := pipeline c.total (tagged h.ai) t
    bwo := joinHalves c (realOutput c h t) (imagOutput c h t)
    syncOut := pipeline c.post (pipeline c.bram (tagged h.sync)) t
    dvo := if c.raw.async then pipeline c.post (pipeline c.bram (tagged h.valid)) t else none }

/-- Independent public per-event value specification. -/
def rotateSpecification (c : Config) (choice : Bool) (b : Bus c) : Bus c :=
  fun p => if p.2 then
    (if choice then specificationNegate c (b (p.1, false)) else b (p.1, true))
  else (if choice then b (p.1, true) else b (p.1, false))

def deliveredCycle (c : Config) (h : History c) (k : Nat) : Cycle c :=
  { ao := some ⟨k, h.ai k⟩
    bwo := some ⟨k, k, rotateSpecification c (specificationPhase c h k) (h.bi k)⟩
    syncOut := some ⟨k, h.sync k⟩
    dvo := if c.raw.async then some ⟨k, h.valid k⟩ else none }

def publicSpecification (c : Config) (h : History c) (t : Nat) : Cycle c :=
  if c.total ≤ t then deliveredCycle c h (t - c.total)
  else ⟨none, none, none, none⟩

theorem realOutput_delivery (c : Config) (h : History c) (k : Nat) :
    realOutput c h (k + c.total) =
      some ⟨k, fun i => if phase c h (k + c.bram) then h.bi k (i, true) else h.bi k (i, false)⟩ := by
  have ht : k + c.total = (k + c.bram) + c.post := by simp [Config.total, Nat.add_assoc]
  rw [ht]
  simp only [realOutput, registeredMux, pipeline_exact, delay_at_delivery]
  unfold selectSignal
  cases hp : phase c h (k + c.bram) <;>
    simp [hp, imagInput, realInput, tagged, delay_at_delivery]

theorem imagOutput_delivery (c : Config) (h : History c) (k : Nat) :
    imagOutput c h (k + c.total) =
      some ⟨k, fun i => if phase c h (k + c.bram) then laneNegate c (h.bi k (i, false)) else h.bi k (i, true)⟩ := by
  have hp := c.post_pos
  have hb := c.latency_balance
  have ht : k + c.total = (k + c.bram + (c.post - 1)) + 1 := by
    unfold Config.total
    omega
  have hn : k + c.bram + (c.post - 1) = (k + c.neg) + c.tail := by
    unfold Config.total at hb
    omega
  rw [ht]
  simp only [imagOutput, registeredMux, pipeline_exact, delay_at_delivery]
  unfold selectSignal
  simp only [pipeline_exact, delay_at_delivery]
  cases hc : phase c h (k + c.bram)
  · simp [imagInput, tagged]
  · simp [hn, negativeInput, mapSignal, realInput, tagged, delay_at_delivery]

theorem realOutput_startup (c : Config) (h : History c) (t : Nat) (ht : t < c.total) :
    realOutput c h t = none := by
  unfold realOutput registeredMux
  simp only [pipeline_exact]
  by_cases hp : c.post ≤ t
  · have hb : ¬c.bram ≤ t - c.post := by unfold Config.total at ht; omega
    simp [delay, hp, selectSignal, hb]
  · simp [delay, hp]

theorem execute_startup (c : Config) (h : History c) (t : Nat) (ht : t < c.total) :
    execute c h t = ⟨none, none, none, none⟩ := by
  have hnt : ¬c.bram + c.post ≤ t := by unfold Config.total at ht; omega
  simp only [execute, pipeline_as_delay, delay_compose, realOutput_startup c h t ht]
  simp [joinHalves, Config.total, delay, hnt]

theorem execute_delivery (c : Config) (h : History c) (k : Nat) :
    execute c h (k + c.total) = deliveredCycle c h k := by
  unfold execute
  rw [realOutput_delivery, imagOutput_delivery]
  simp only [pipeline_as_delay, delay_compose, Config.total, delay_at_delivery]
  unfold deliveredCycle joinHalves tagged rotateSpecification
  simp only [phase_contract]
  congr 3
  funext p
  rcases p with ⟨i, component⟩
  cases component <;> cases specificationPhase c h k <;>
    simp [interleave, laneNegate_contract]

/-- Complete public contract for every resolved configuration and arbitrary
unbounded legal history: all ports, exact startup, values, event identities,
phase, and timing. No output/refinement hypothesis is assumed. -/
theorem complete_contract (c : Config) (h : History c) (t : Nat) :
    execute c h t = publicSpecification c h t := by
  by_cases ht : c.total ≤ t
  · have he : t = (t - c.total) + c.total := by omega
    calc
      execute c h t = execute c h ((t - c.total) + c.total) := congrArg (execute c h) he
      _ = deliveredCycle c h (t - c.total) := execute_delivery c h (t - c.total)
      _ = publicSpecification c h t := by simp [publicSpecification, ht]
  · rw [execute_startup c h t (by omega)]
    simp [publicSpecification, ht]

theorem delivery_identity (c : Config) (h : History c) (k : Nat) :
    ∃ b, (execute c h (k + c.total)).bwo = some b ∧
      b.realEvent = k ∧ b.imagEvent = k := by
  rw [execute_delivery]
  exact ⟨_, rfl, rfl, rfl⟩

theorem no_loss_duplication_reordering (c : Config) :
    (∀ k, c.total ≤ k + c.total) ∧
    (∀ j k, j + c.total = k + c.total ↔ j = k) ∧
    (∀ j k, j + c.total < k + c.total ↔ j < k) ∧
    (∀ t, c.total ≤ t → ∃ k, t = k + c.total ∧ ∀ j, t = j + c.total → j = k) := by
  constructor
  · intro k; omega
  constructor
  · intro j k; omega
  constructor
  · intro j k; omega
  · intro t ht
    refine ⟨t - c.total, by omega, ?_⟩
    intro y hy
    omega

/-- No fairness assumption is needed: the source has no ready/backpressure
port, and all data pipelines clock even when valid is false. -/
theorem unconditional_progress (c : Config) (h : History c) (k : Nat) :
    (execute c h (k + c.total)).ao.isSome = true ∧
    (execute c h (k + c.total)).bwo.isSome = true ∧
    (execute c h (k + c.total)).syncOut.isSome = true := by
  rw [execute_delivery]
  simp [deliveredCycle]

theorem valid_alignment (c : Config) (h : History c) (k : Nat) :
    (execute c h (k + c.total)).dvo =
      if c.raw.async then some ⟨k, h.valid k⟩ else none := by
  rw [execute_delivery]
  rfl

theorem sync_does_not_flush (c : Config) (h : History c) (k : Nat)
    (_hsync : h.sync k = true) :
    (execute c h (k + c.total)).ao = some ⟨k, h.ai k⟩ := by
  rw [execute_delivery]
  rfl

theorem invalid_does_not_stall (c : Config) (h : History c) (k : Nat)
    (_hvalid : h.valid k = false) :
    (execute c h (k + c.total)).ao = some ⟨k, h.ai k⟩ ∧
    (execute c h (k + c.total)).bwo.isSome = true := by
  rw [execute_delivery]
  simp [deliveredCycle]

end Casper.TwiddleStage2

namespace Casper.TwiddleStage2
namespace Simulink
open Casper.Simulink

/-- Each of A and B carries all complex lanes, most significant field first. -/
def inputs (c : Config) : Ports :=
  join (bus Bool (packed (2 * c.lanes * (c.widthTail + 1))))
    (bus (PLift (c.raw.async = true)) flagTy)

def outputs := inputs

variable (c : Config)

def offset (i : Lane c × Bool) : Nat :=
  (2 * c.lanes - 1 - fieldIndex i) * (c.widthTail + 1)

def fromBits (bits : Nat) : Bus c := fun i =>
  let v := BitVec.ofNat (c.widthTail + 1) (bits >>> offset c i)
  unpack ⟨v.toNat, by rw [word_modulus]; exact v.isLt⟩

def toBits (z : Bus c) : Nat :=
  (List.ofFn fun k : Lane c =>
    (pack (z (k, false)) <<< offset c (k, false)) +
    (pack (z (k, true)) <<< offset c (k, true))).sum

def encode (x : Casper.Simulink.Stream (inputs c)) : History c :=
  let readBus := fun (b : Bool) (t : Nat) => fromBits c ((x t).data (.inl b)).toNat
  ⟨readBus false, readBus true, pulses x,
    fun t => if h : c.raw.async then (x t).data (.inr ⟨h⟩) != 0 else true⟩

def decode (y : Cycle c) : PortFrame (outputs c) :=
  ⟨fun i => BitVec.ofNat _ (Sum.elim (fun b : Bool =>
      if b then (y.bwo.map fun z => toBits c z.data).getD 0
      else (y.ao.map fun z => toBits c z.payload).getD 0)
    (fun _ => ((y.dvo.map Token.payload).getD false).toNat) i),
    (y.syncOut.map Token.payload).getD false⟩

def block : SimulinkBlock (inputs c) (outputs c) :=
  ⟨fun x => decode c ∘ execute c (encode c x)⟩

theorem spec : Spec (block c) (fun x => decode c ∘ publicSpecification c (encode c x)) := by
  intro x
  funext t
  exact congrArg (decode c) (complete_contract c (encode c x) t)

theorem sync : SyncContract (block c) c.total := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  rw [spec c x]
  funext t
  by_cases h : c.total ≤ t <;>
    simp only [pulses, Function.comp_apply, publicSpecification, shift, h, ↓reduceIte] <;> rfl

end Simulink
end Casper.TwiddleStage2
