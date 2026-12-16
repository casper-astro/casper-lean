/- Exact bridge from the actual recursive netlist to the independent total
optional-word contract. No legal-input hypothesis or child oracle is used. -/
import CasperLean.Blocks.SampleAndHoldPrimitives
import CasperLean.Core.Ports
import CasperLean.Core.NetlistPorts

namespace Casper.SampleAndHold
open Casper.HW Casper.HW.Netlist

theorem eval_sync (c : Config) (inp : ℕ → ℕ → Option TV) (f t : ℕ) :
    (drawing c).eval inp (f+1) t .sync 1 = inp 1 t := by
  exact (drawing c).eval_inport inp (by rfl) f t 1

theorem eval_data (c : Config) (inp : ℕ → ℕ → Option TV) (f t : ℕ) :
    (drawing c).eval inp (f+1) t .data 1 = inp 2 t := by
  exact (drawing c).eval_inport inp (by rfl) f t 1

theorem eval_constant (c : Config) (inp : ℕ → ℕ → Option TV) (f t : ℕ) :
    (drawing c).eval inp (f+1) t .constant 1 = some (countTV c (limit c)) := by
  rw [(drawing c).eval_constant inp (by rfl)]
  exact constant_primitive c

theorem eval_compare (c : Config) (inp : ℕ → ℕ → Option TV) (f t : ℕ)
    (q : Option ℕ) (hq : (drawing c).eval inp (f+1) t .counter 1 = q.map (countTV c)) :
    (drawing c).eval inp (f+2) t .compare 1 =
      q.map (fun n => bit (decide (limit c ≤ n))) := by
  rw [(drawing c).eval_binary0 inp (p := .relational "a>=b" 0)
    (s₁ := .counter) (q₁ := 1) (s₂ := .constant) (q₂ := 1)
    (by rfl) (by rfl) (by rfl) rfl rfl rfl rfl (by intro n h; cases h),
    hq, eval_constant]
  cases q with
  | none => rfl
  | some n => exact compare_primitive c n

theorem eval_gate (c : Config) (inp : ℕ → ℕ → Option TV) (f t : ℕ)
    (q : Option ℕ) (hq : (drawing c).eval inp (f+1) t .counter 1 = q.map (countTV c)) :
    (drawing c).eval inp (f+3) t .gate 1 = (wordTriggerAt c q (inp 1 t)).map bit := by
  rw [(drawing c).eval_binary0 inp (p := .logical .or 2 0)
    (s₁ := .compare) (q₁ := 1) (s₂ := .sync) (q₂ := 1)
    (by rfl) (by rfl) (by rfl) rfl rfl rfl rfl (by intro n h; cases h),
    eval_compare c inp f t q hq, eval_sync]
  cases q with
  | none => rfl
  | some n =>
    simpa [wordTriggerAt] using or_primitive (decide (limit c ≤ n)) (inp 1 t)

theorem counter_initialization (c : Config) (inp : ℕ → ℕ → Option TV) (f : ℕ) :
    (drawing c).eval inp (f+1) 0 .counter 1 = some (countTV c 0) := by
  rw [(drawing c).eval_stateful inp (p := counterPrim c) (by rfl) rfl rfl]
  simp [counterPrim, Prim.initState, countTV]

theorem counter_transition (c : Config) (inp : ℕ → ℕ → Option TV) (f t : ℕ) :
    (drawing c).eval inp (f+1) (t+1) .counter 1 =
      (counterPrim c).stepState ((drawing c).eval inp f t .counter 1)
        [(drawing c).eval inp f t .gate 1] := by
  rw [(drawing c).eval_stateful inp (p := counterPrim c) (by rfl) rfl rfl]
  simp [Netlist.inputs, counterPrim, Prim.arity, drawing, Netlist.driver, List.range_succ]

theorem counter_contract (c : Config) (inp : ℕ → ℕ → Option TV) (t f : ℕ)
    (hf : 3*t+1 ≤ f) :
    (drawing c).eval inp f t .counter 1 = (wordCount c (inp 1) t).map (countTV c) := by
  induction t generalizing f with
  | zero =>
    obtain ⟨g,rfl⟩ : ∃ g, f=g+1 := ⟨f-1,by omega⟩
    simpa [wordCount] using counter_initialization c inp g
  | succ t ih =>
    obtain ⟨g,rfl⟩ : ∃ g, f=g+4 := ⟨f-4,by omega⟩
    rw [counter_transition, ih (g+3) (by omega)]
    rw [eval_gate c inp g t _ (ih (g+1) (by omega)), counter_primitive]
    rfl

theorem trigger_contract (c : Config) (inp : ℕ → ℕ → Option TV) (t f : ℕ)
    (hf : 3*t+3 ≤ f) :
    (drawing c).eval inp f t .gate 1 = (wordTrigger c (inp 1) t).map bit := by
  obtain ⟨g,rfl⟩ : ∃ g, f=g+3 := ⟨f-3,by omega⟩
  exact eval_gate c inp g t _ (counter_contract c inp t (g+1) (by omega))

theorem delay_contract (c : Config) (inp : ℕ → ℕ → Option TV) (t f : ℕ)
    (hf : 3*t+4 ≤ f) :
    (drawing c).eval inp f t .delay 1 = (wordEnable c (inp 1) t).map bit := by
  obtain ⟨g,rfl⟩ : ∃ g, f=g+1 := ⟨f-1,by omega⟩
  rw [(drawing c).eval_delay inp (L := 1) (r := true) (s := .gate) (q := 1)
    (by rfl) (by rfl), trigger_contract c inp t g (by omega)]
  by_cases ht : t=0
  · subst t
    cases h : wordTrigger c (inp 1) 0 with
    | none => simp [wordEnable,h]
    | some b => cases b <;> simp [wordEnable,h,bit]
  · simp only [show 1 ≤ t by omega, ↓reduceIte, trigger_contract c inp (t-1) g (by omega)]
    cases h : wordTrigger c (inp 1) t <;> simp [wordEnable,h,ht]

theorem register_initialization (c : Config) (inp : ℕ → ℕ → Option TV) (f : ℕ) :
    (drawing c).eval inp (f+2) 0 .register 1 = (inp 2 0).map zeroLike := by
  rw [(drawing c).eval_stateful inp (p := .regRE false true 0) (by rfl) rfl rfl]
  change ((drawing c).eval inp (f+1) 0 .data 1).map
    (fun d => (⟨d.ty, Casper.Fixed.toBits d.ty.w 0⟩ : TV)) = _
  rw [eval_data]
  simp [Casper.Fixed.toBits]
  rfl

theorem register_transition (c : Config) (inp : ℕ → ℕ → Option TV) (f t : ℕ) :
    (drawing c).eval inp (f+1) (t+1) .register 1 =
      (Prim.regRE false true 0).stepState ((drawing c).eval inp f t .register 1)
        [(drawing c).eval inp f t .data 1, (drawing c).eval inp f t .delay 1] := by
  rw [(drawing c).eval_stateful inp (p := .regRE false true 0) (by rfl) rfl rfl]
  simp [Netlist.inputs, Prim.arity, drawing, Netlist.driver, List.range_succ]

theorem state_contract (c : Config) (inp : ℕ → ℕ → Option TV) (t f : ℕ)
    (hf : 3*t+6 ≤ f) :
    (drawing c).eval inp f t .register 1 = wordHeld c (inp 1) (inp 2) t := by
  induction t generalizing f with
  | zero =>
    obtain ⟨g,rfl⟩ : ∃ g, f=g+2 := ⟨f-2,by omega⟩
    simpa [wordHeld] using register_initialization c inp g
  | succ t ih =>
    obtain ⟨g,rfl⟩ : ∃ g, f=g+2 := ⟨f-2,by omega⟩
    rw [register_transition, ih (g+1) (by omega), eval_data,
      delay_contract c inp t (g+1) (by omega), register_primitive]
    rfl

/-- Every resolved configuration, every optional typed history, every clock,
and every sufficient recursion budget. No internal correctness assumption. -/
theorem family_contract (c : Config) (inp : ℕ → ℕ → Option TV) (t f : ℕ)
    (hf : fuel t ≤ f) :
    (drawing c).eval inp f t .out 1 = WordContract c inp t := by
  obtain ⟨g,rfl⟩ : ∃ g, f=g+1 := ⟨f-1,by dsimp [fuel] at hf; omega⟩
  rw [(drawing c).eval_outport inp (n := 1) (s := .register) (q := 1)
    (by rfl) (by rfl)]
  exact state_contract c inp t g (by dsimp [fuel] at hf; omega)

theorem execute_contract (c : Config) (inp : ℕ → ℕ → Option TV) (t : ℕ) :
    execute c inp t = WordContract c inp t :=
  family_contract c inp t (fuel t) (Nat.le_refl _)

theorem run_shape (c : Config) (inp : ℕ → ℕ → Option TV) (T : ℕ) :
    (run c inp T).size = 1 ∧ ((run c inp T)[0]!).size = T+1 := by simp [run]

theorem run_contract (c : Config) (inp : ℕ → ℕ → Option TV) (T t : ℕ) (ht : t ≤ T) :
    (((run c inp T)[0]?.bind (·[t]?)).getD none) = WordContract c inp t := by
  simp [run, show t<T+1 by omega, execute_contract]

theorem fuel_independence (c : Config) (inp : ℕ → ℕ → Option TV) (t f g : ℕ)
    (hf : fuel t ≤ f) (hg : fuel t ≤ g) :
    (drawing c).eval inp f t .out 1 = (drawing c).eval inp g t .out 1 := by
  rw [family_contract c inp t f hf, family_contract c inp t g hg]

theorem next_present_iff (q d : Option TV) (e : Option Bool) :
    (wordNextHeld q d e).isSome = true ↔
      q.isSome = true ∧ d.isSome = true ∧ e.isSome = true := by
  cases q <;> cases d <;> cases e <;> simp [wordNextHeld]

theorem absent_state_sticky (c : Config) (sync data : ℕ → Option TV) (t : ℕ)
    (h : wordHeld c sync data t = none) : wordHeld c sync data (t+1) = none := by
  simp [wordHeld,wordNextHeld,h]

theorem missing_data_poison (c : Config) (inp : ℕ → ℕ → Option TV) (t : ℕ)
    (h : inp 2 t = none) : execute c inp (t+1) = none := by
  rw [execute_contract]
  simp only [WordContract,wordHeld,h]
  cases wordHeld c (inp 1) (inp 2) t <;> simp [wordNextHeld]

theorem missing_sync_trigger (c : Config) (q : Option ℕ) :
    wordTriggerAt c q none = none := by cases q <;> rfl

theorem wrong_sync_trigger (c : Config) (q : Option ℕ) (v : TV) (h : v.ty ≠ boolTy) :
    wordTriggerAt c q (some v) = none := by cases q <;> simp [wordTriggerAt,h]

theorem missing_sync_poison (c : Config) (inp : ℕ → ℕ → Option TV) (t : ℕ)
    (h : inp 1 t = none) : execute c inp (t+1) = none := by
  have he : wordEnable c (inp 1) t = none := by
    simp [wordEnable,wordTrigger,h,missing_sync_trigger]
  rw [execute_contract]
  simp only [WordContract,wordHeld,he]
  cases wordHeld c (inp 1) (inp 2) t <;> cases inp 2 t <;> simp [wordNextHeld]

theorem wrong_sync_type_poison (c : Config) (inp : ℕ → ℕ → Option TV) (t : ℕ)
    (v : TV) (hv : inp 1 t = some v) (ht : v.ty ≠ boolTy) :
    execute c inp (t+1) = none := by
  have he : wordEnable c (inp 1) t = none := by
    simp [wordEnable,wordTrigger,hv,wrong_sync_trigger c _ v ht]
  rw [execute_contract]
  simp only [WordContract,wordHeld,he]
  cases wordHeld c (inp 1) (inp 2) t <;> cases inp 2 t <;> simp [wordNextHeld]

theorem zero_fuel_absent (c : Config) (inp : ℕ → ℕ → Option TV) (t : ℕ) :
    (drawing c).eval inp 0 t .out 1 = none := rfl

theorem run_outside_horizon (c : Config) (inp : ℕ → ℕ → Option TV) (T t : ℕ)
    (ht : T < t) : (((run c inp T)[0]?.bind (·[t]?)).getD none) = none := by
  simp [run,show ¬ t < T+1 by omega]

end Casper.SampleAndHold

namespace Casper.SampleAndHold.Simulink
open Casper.Simulink Casper.HW

/-- The sync pin drives the sampling control. Only held data leaves the drawing. -/
def inputs (ty : Ty) : Ports := single ty
def outputs (ty : Ty) : Ports := noSync (single ty)

def encode (ty : Ty) (x : Stream (inputs ty)) : Nat → Nat → Option TV :=
  SampleAndHold.inputs (pulses x) (fun t => (x t).tv ())

def decode (ty : Ty) (y : Option TV) : PortFrame (outputs ty) :=
  ⟨fun _ => Bridge.unpack ty y, false⟩

def block (c : Config) (ty : Ty) : SimulinkBlock (inputs ty) (outputs ty) :=
  ⟨fun x t => decode ty (execute c (encode ty x) t)⟩

theorem spec (c : Config) (ty : Ty) :
    Spec (block c ty) (fun x t => decode ty (WordContract c (encode ty x) t)) := by
  intro x
  funext t
  exact congrArg (decode ty) (family_contract c (encode ty x) t (fuel t) le_rfl)

end Casper.SampleAndHold.Simulink
