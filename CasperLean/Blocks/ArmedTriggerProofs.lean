import CasperLean.Core.Ports
import CasperLean.Core.NetlistPorts
import CasperLean.Blocks.ArmedTrigger

namespace Casper.Blocks.ArmedTrigger
open Casper.HW Casper.HW.Netlist

@[simp] theorem bit_type (b : Bool) : (bit b).ty = boolTy := rfl
@[simp] theorem low_bit (b : Bool) : low (bit b) = b := by cases b <;> rfl
theorem bit_canonical (b : Bool) : (bit b).bits < 2 ^ (bit b).ty.w := by
  cases b <;> decide
theorem bit_value (b : Bool) : (bit b).val = if b then 1 else 0 := by
  cases b <;> rfl

theorem generated_structure (c : Config) : generate c = drawing ∧
    drawing.blocks.length = 9 ∧ drawing.wires.length = 10 ∧
    (drawing.blocks.map Prod.fst).Nodup := by
  refine ⟨rfl,rfl,rfl,?_⟩
  decide

theorem public_ports :
    (drawing.blocks.filterMap fun (n,p) => match p with
      | .inport k => some (n,k) | _ => none) = [(.arm,1),(.trigger,2)] ∧
    (drawing.blocks.filterMap fun (n,p) => match p with
      | .outport k => some (n,k) | _ => none) = [(.out,1)] := by decide

theorem control_wiring :
    drawing.prim .armed = some (.regRE true true 1) ∧
    drawing.driver .armed 1 = some (.zero,1) ∧
    drawing.driver .armed 2 = some (.edge,1) ∧
    drawing.driver .armed 3 = some (.gate,1) ∧
    drawing.driver .gate 1 = some (.armed,1) ∧
    drawing.driver .gate 2 = some (.trigger,1) ∧
    drawing.driver .out 1 = some (.gate,1) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem child_structure :
    drawing.prim .delay = some (.delay 1 false) ∧
    drawing.prim .invert = some (.inverter 0) ∧
    drawing.prim .edge = some (.logical .nor 2 0) ∧
    drawing.driver .delay 1 = some (.arm,1) ∧
    drawing.driver .invert 1 = some (.arm,1) ∧
    drawing.driver .edge 1 = some (.invert,1) ∧
    drawing.driver .edge 2 = some (.delay,1) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem eval_arm (inp : ℕ → ℕ → Option TV) (f t : ℕ) :
    drawing.eval inp (f+1) t .arm 1 = inp 1 t := by
  exact drawing.eval_inport inp (by rfl) f t 1

theorem eval_trigger (inp : ℕ → ℕ → Option TV) (f t : ℕ) :
    drawing.eval inp (f+1) t .trigger 1 = inp 2 t := by
  exact drawing.eval_inport inp (by rfl) f t 1

theorem eval_zero (inp : ℕ → ℕ → Option TV) (f t : ℕ) :
    drawing.eval inp (f+1) t .zero 1 = some (bit false) := by
  rw [drawing.eval_constant inp (by rfl)]
  rfl

theorem eval_invert (inp : ℕ → ℕ → Option TV) (f t : ℕ) :
    drawing.eval inp (f+2) t .invert 1 =
      (inp 1 t).map fun x => ⟨x.ty, 2^x.ty.w-1-x.bits⟩ := by
  rw [drawing.eval_unary0 inp (p := .inverter 0) (s := .arm) (q := 1)
    (by rfl) (by rfl) rfl rfl rfl rfl (by intro n h; cases h), eval_arm]
  cases inp 1 t <;> rfl

theorem eval_delay (inp : ℕ → ℕ → Option TV) (f t : ℕ) :
    drawing.eval inp (f+2) t .delay 1 = (do
      let now ← inp 1 t
      if t = 0 then some {now with bits := 0} else inp 1 (t-1)) := by
  rw [drawing.eval_delay inp (L := 1) (r := false) (s := .arm) (q := 1)
    (by rfl) (by rfl), eval_arm]
  by_cases h : t=0
  · simp [h]
  · simp [h, show 1 ≤ t by omega, eval_arm]

/-- Full optional-word correctness of the actual flattened child, including
zero widths, metadata changes, noncanonical bits, and current-value guards. -/
theorem child_contract (inp : ℕ → ℕ → Option TV) (f t : ℕ) :
    drawing.eval inp (f+3) t .edge 1 = EdgeWordContract .rising true (inp 1) t := by
  rw [drawing.eval_binary0 inp (p := .logical .nor 2 0)
    (s₁ := .invert) (q₁ := 1) (s₂ := .delay) (q₂ := 1)
    (by rfl) (by rfl) (by rfl) rfl rfl rfl rfl (by intro n h; cases h),
    eval_invert, eval_delay]
  cases hn : inp 1 t with
  | none => simp [hn, EdgeWordContract]
  | some now =>
    by_cases hz : t=0
    · subst t
      simp [hn,EdgeWordContract,Prim.evalComb,edgeWordValue,edgeWordPredicate]
    · cases hp : inp 1 (t-1) with
      | none => simp [hn,hz,hp,EdgeWordContract]
      | some past =>
        simp [hn,hz,hp,EdgeWordContract,Prim.evalComb,edgeWordValue,edgeWordPredicate]

theorem gate_primitive (q : Option Bool) (x : Option TV) :
    (do let q ← q.map bit; let x ← x; (Prim.logical .and 2 0).evalComb [q,x]) =
      wordOutput q x := by
  cases q with
  | none => rfl
  | some q =>
    cases x with
    | none => rfl
    | some x =>
      cases q <;> simp [wordOutput, Prim.evalComb, bit, edgeBit, boolTy, low]

theorem eval_gate (inp : ℕ → ℕ → Option TV) (f t : ℕ) (q : Option Bool)
    (hq : drawing.eval inp (f+1) t .armed 1 = q.map bit) :
    drawing.eval inp (f+2) t .gate 1 = wordOutput q (inp 2 t) := by
  rw [drawing.eval_binary0 inp (p := .logical .and 2 0)
    (s₁ := .armed) (q₁ := 1) (s₂ := .trigger) (q₂ := 1)
    (by rfl) (by rfl) (by rfl) rfl rfl rfl rfl (by intro n h; cases h),
    hq, eval_trigger]
  exact gate_primitive q (inp 2 t)

/-- The stateful child is discharged from Prim.stepState, without a child
correctness hypothesis or an assumed step contract. -/
theorem register_primitive (q : Option Bool) (e x : Option TV) :
    (Prim.regRE true true 1).stepState (q.map bit)
      [some (bit false), e, wordOutput q x] = (wordNext q e x).map bit := by
  cases q with
  | none => rfl
  | some q =>
    cases e with
    | none => simp [Prim.stepState,wordNext,wordOutput]
    | some e =>
      cases x with
      | none => simp [Prim.stepState,wordNext,wordOutput]
      | some x =>
        by_cases hx : x.ty = boolTy
        · cases q <;> by_cases he : e.bits % 2 = 1 <;>
            by_cases hb : x.bits % 2 = 1 <;>
            simp [Prim.stepState,wordNext,wordOutput,hx,bit,edgeBit,boolTy,low,
              he,hb,Casper.Fixed.toBits]
        · simp [Prim.stepState,wordNext,wordOutput,hx]

theorem register_initialization (inp : ℕ → ℕ → Option TV) (f : ℕ) :
    drawing.eval inp (f+2) 0 .armed 1 = some (bit true) := by
  rw [drawing.eval_stateful inp (p := .regRE true true 1) (by rfl) rfl rfl]
  change (drawing.eval inp (f+1) 0 .zero 1).map
    (fun d => (⟨d.ty, Casper.Fixed.toBits d.ty.w 1⟩ : TV)) = _
  rw [eval_zero]
  rfl

theorem register_transition (inp : ℕ → ℕ → Option TV) (f t : ℕ) :
    drawing.eval inp (f+1) (t+1) .armed 1 =
      (Prim.regRE true true 1).stepState (drawing.eval inp f t .armed 1)
        [drawing.eval inp f t .zero 1, drawing.eval inp f t .edge 1,
          drawing.eval inp f t .gate 1] := by
  rw [drawing.eval_stateful inp (p := .regRE true true 1) (by rfl) rfl rfl]
  simp [Netlist.inputs,Prim.arity,drawing,Netlist.driver,List.range_succ]

/-- Arbitrary elapsed time and sufficient fuel, without a legal-input hypothesis. -/
theorem state_contract (inp : ℕ → ℕ → Option TV) (t f : ℕ)
    (hf : 2*t+4 ≤ f) :
    drawing.eval inp f t .armed 1 = (wordState (inp 1) (inp 2) t).map bit := by
  induction t generalizing f with
  | zero =>
    obtain ⟨g,rfl⟩ : ∃ g, f=g+2 := ⟨f-2,by omega⟩
    simpa [wordState] using register_initialization inp g
  | succ t ih =>
    obtain ⟨g,rfl⟩ : ∃ g, f=g+4 := ⟨f-4,by omega⟩
    rw [register_transition, ih (g+3) (by omega)]
    have hz := eval_zero inp (g+2) t
    have he := child_contract inp g t
    have hg := eval_gate inp (g+1) t (wordState (inp 1) (inp 2) t)
      (ih (g+2) (by omega))
    rw [hz,he,hg,register_primitive]
    rfl

/-- Complete contract for the actual recursive interpreter at every clock,
for every optional typed input history and all sufficient recursion budgets. -/
theorem family_contract (c : Config) (inp : ℕ → ℕ → Option TV) (t f : ℕ)
    (hf : fuel t ≤ f) :
    (generate c).eval inp f t .out 1 = WordContract (inp 1) (inp 2) t := by
  dsimp [fuel] at hf
  change drawing.eval inp f t .out 1 = _
  obtain ⟨g,rfl⟩ : ∃ g, f=g+3 := ⟨f-3,by omega⟩
  rw [drawing.eval_outport inp (n := 1) (s := .gate) (q := 1) (by rfl) (by rfl)]
  exact eval_gate inp g t _ (state_contract inp t (g+1) (by omega))

theorem execute_contract (inp : ℕ → ℕ → Option TV) (t : ℕ) :
    execute inp t = WordContract (inp 1) (inp 2) t :=
  family_contract .fixed inp t (fuel t) (Nat.le_refl _)

theorem run_shape (inp : ℕ → ℕ → Option TV) (T : ℕ) :
    (run inp T).size = 1 ∧ ((run inp T)[0]!).size = T+1 := by simp [run]

theorem run_contract (inp : ℕ → ℕ → Option TV) (T t : ℕ) (ht : t ≤ T) :
    (((run inp T)[0]?.bind (·[t]?)).getD none) = WordContract (inp 1) (inp 2) t := by
  simp [run,show t<T+1 by omega,execute_contract]

end Casper.Blocks.ArmedTrigger

namespace Casper.Blocks.ArmedTrigger
namespace Simulink
open Casper.Simulink Casper.HW

/-- Arm and trigger are distinct level inputs. -/
inductive Pin | arm | trigger

def inputs : Ports := noSync (bus Pin flagTy)
def outputs : Ports := noSync (single flagTy)

def pins (x : Stream inputs) : Nat → Nat → Option TV :=
  booleanInputs (fun t => (x t).data .arm == 1) (fun t => (x t).data .trigger == 1)

def frame (y : Option TV) : PortFrame outputs :=
  ⟨fun _ => Bridge.unpack flagTy y, false⟩

def block : SimulinkBlock inputs outputs :=
  ⟨fun x t => frame (execute (pins x) t)⟩

theorem spec : Spec block (fun x t => frame (WordContract (pins x 1) (pins x 2) t)) := by
  intro x
  funext t
  exact congrArg frame (family_contract .fixed (pins x) t (fuel t) le_rfl)

end Simulink
end Casper.Blocks.ArmedTrigger
