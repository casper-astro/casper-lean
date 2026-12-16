/-
  Structural theorems, primitive discharges, and exact recursive `Netlist.eval`
  contract for `casper_library_misc/stopwatch` (SID 272).
  No child-correctness assumption or legal-input restriction is used.
-/
import CasperLean.Blocks.Stopwatch
import CasperLean.Core.Ports
import CasperLean.Core.NetlistPorts

namespace Casper.Blocks.Stopwatch
open Casper.HW Casper.HW.Netlist

/-! ## Word and metadata lemmas -/

@[simp] theorem bit_type (b : Bool) : (bit b).ty = boolTy := rfl

@[simp] theorem low_bit (b : Bool) : low (bit b) = b := by
  cases b <;> rfl

@[simp] theorem bit_eq_iff (a b : Bool) : bit a = bit b ↔ a = b := by
  cases a <;> cases b <;> decide

theorem bit_canonical (b : Bool) : (bit b).bits < 2 ^ (bit b).ty.w := by
  cases b <;> decide

theorem bit_value (b : Bool) : (bit b).val = if b then 1 else 0 := by
  cases b <;> rfl

@[simp] theorem countWord_type (n : ℕ) : (countWord n).ty = countTy := rfl

theorem countWord_canonical (n : ℕ) : (countWord n).bits < 2 ^ (countWord n).ty.w :=
  Nat.mod_lt n (Nat.two_pow_pos 32)

theorem countWord_mod (n : ℕ) : countWord (n % 2 ^ 32) = countWord n := by
  simp [countWord]

theorem countWord_val (n : ℕ) : (countWord n).val = ((n % 2 ^ 32 : ℕ) : ℤ) := by
  simp [TV.val, countWord, countTy, Casper.Fixed.ofBits]

theorem countWord_inj (a b : ℕ) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    countWord a = countWord b ↔ a = b := by
  simp only [countWord, TV.mk.injEq, true_and, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-! ## Exact structural theorems -/

theorem generated_structure (c : Config) :
    generate c = drawing ∧
    drawing.blocks.length = 11 ∧
    drawing.wires.length = 13 ∧
    (drawing.blocks.map Prod.fst).Nodup := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  decide

theorem public_ports :
    (drawing.blocks.filterMap fun (n, p) => match p with
      | .inport k => some (n, k) | _ => none) =
        [(.start, 1), (.stop, 2), (.reset, 3)] ∧
    (drawing.blocks.filterMap fun (n, p) => match p with
      | .outport k => some (n, k) | _ => none) = [(.out, 1)] := by
  decide

theorem source_primitives :
    drawing.prim .start = some (.inport 1) ∧
    drawing.prim .stop = some (.inport 2) ∧
    drawing.prim .reset = some (.inport 3) ∧
    drawing.prim .const1 = some (.constant boolTy 1 "1") ∧
    drawing.prim .const8 = some (.constant boolTy 1 "1") ∧
    drawing.prim .logical1 = some (.logical .or 2 0) ∧
    drawing.prim .reg1 = some (.regRE true true 0) ∧
    drawing.prim .reg3 = some (.regRE true true 0) ∧
    drawing.prim .logical = some (.logical .and 2 0) ∧
    drawing.prim .counter = some (.counter counterCfg) ∧
    drawing.prim .out = some (.outport 1) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem source_wiring :
    drawing.driver .reg3 1 = some (.const8, 1) ∧
    drawing.driver .out 1 = some (.counter, 1) ∧
    drawing.driver .reg1 1 = some (.const1, 1) ∧
    drawing.driver .reg1 3 = some (.start, 1) ∧
    drawing.driver .logical1 1 = some (.start, 1) ∧
    drawing.driver .counter 1 = some (.reset, 1) ∧
    drawing.driver .reg1 2 = some (.reset, 1) ∧
    drawing.driver .logical1 2 = some (.reset, 1) ∧
    drawing.driver .counter 2 = some (.logical, 1) ∧
    drawing.driver .logical 1 = some (.reg3, 1) ∧
    drawing.driver .logical 2 = some (.reg1, 1) ∧
    drawing.driver .reg3 2 = some (.stop, 1) ∧
    drawing.driver .reg3 3 = some (.logical1, 1) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Leaf evaluations -/

theorem eval_start (inp : ℕ → ℕ → Option TV) (f t : ℕ) :
    drawing.eval inp (f + 1) t .start 1 = inp 1 t :=
  drawing.eval_inport inp (by rfl) f t 1

theorem eval_stop (inp : ℕ → ℕ → Option TV) (f t : ℕ) :
    drawing.eval inp (f + 1) t .stop 1 = inp 2 t :=
  drawing.eval_inport inp (by rfl) f t 1

theorem eval_reset (inp : ℕ → ℕ → Option TV) (f t : ℕ) :
    drawing.eval inp (f + 1) t .reset 1 = inp 3 t :=
  drawing.eval_inport inp (by rfl) f t 1

theorem eval_const1 (inp : ℕ → ℕ → Option TV) (f t : ℕ) :
    drawing.eval inp (f + 1) t .const1 1 = some (bit true) := by
  rw [drawing.eval_constant inp (by rfl)]
  rfl

theorem eval_const8 (inp : ℕ → ℕ → Option TV) (f t : ℕ) :
    drawing.eval inp (f + 1) t .const8 1 = some (bit true) := by
  rw [drawing.eval_constant inp (by rfl)]
  rfl

/-! ## Primitive discharge lemmas -/

private theorem foldl_bit_mod2_aux (f : ℕ → Bool) (w acc : ℕ) :
    ((List.range w).foldl (fun a i => a + if f i then 2 ^ i else 0) acc) % 2 =
      if w = 0 then acc % 2 else (acc + if f 0 then 1 else 0) % 2 := by
  induction w generalizing acc with
  | zero => simp
  | succ w ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    cases w with
    | zero => simp
    | succ w' =>
      have heven : (2 ^ (w' + 1)) % 2 = 0 := by
        rw [Nat.pow_succ]
        omega
      have hmod :
          ((List.range (w' + 1)).foldl (fun a i => a + if f i then 2 ^ i else 0) acc +
            if f (w' + 1) then 2 ^ (w' + 1) else 0) % 2 =
          ((List.range (w' + 1)).foldl (fun a i => a + if f i then 2 ^ i else 0) acc) % 2 := by
        cases f (w' + 1) <;> simp [Nat.add_mod, heven]
      rw [hmod, ih acc]
      simp

theorem foldl_bit_mod2 (w : ℕ) (f : ℕ → Bool) :
    ((List.range w).foldl (fun a i => a + if f i then 2 ^ i else 0) 0) % 2 =
      if w = 0 then 0 else if f 0 then 1 else 0 := by
  have h := foldl_bit_mod2_aux f w 0
  cases w with
  | zero => simp
  | succ w' =>
    cases hf : f 0 <;> simpa [hf] using h

theorem or_gate_primitive (x y : TV) :
    ((Prim.logical .or 2 0).evalComb [x, y]).map low = orLow (some x) (some y) := by
  by_cases hty : y.ty = x.ty
  · simp only [Prim.evalComb, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq,
      hty, ite_true, Option.map_some, orLow, Option.bind_eq_bind, Option.bind_some, low]
    congr 1
    rw [foldl_bit_mod2 x.ty.w]
    cases hw : x.ty.w with
    | zero => rfl
    | succ w' =>
      simp only [Nat.add_one_ne_zero, ite_false, Nat.pow_zero, Nat.div_one,
        List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, id_eq]
      cases h1 : decide (x.bits % 2 = 1) <;> cases h2 : decide (y.bits % 2 = 1) <;> rfl
  · simp [Prim.evalComb, hty, orLow]

theorem eval_logical1_low (inp : ℕ → ℕ → Option TV) (f t : ℕ) :
    (drawing.eval inp (f + 2) t .logical1 1).map low = orLow (inp 1 t) (inp 3 t) := by
  rw [drawing.eval_binary0 inp (p := .logical .or 2 0)
    (s₁ := .start) (q₁ := 1) (s₂ := .reset) (q₂ := 1)
    (by rfl) (by rfl) (by rfl) rfl rfl rfl rfl (by intro n h; cases h),
    eval_start, eval_reset]
  cases h1 : inp 1 t with
  | none => rfl
  | some x =>
    cases h3 : inp 3 t with
    | none => rfl
    | some y =>
      simpa using or_gate_primitive x y

theorem and_gate_primitive (q3 q1 : Option Bool) :
    (do let a ← q3.map bit; let b ← q1.map bit; (Prim.logical .and 2 0).evalComb [a, b]) =
      (do let a ← q3; let b ← q1; some (bit (a && b))) := by
  cases q3 with
  | none => rfl
  | some a =>
    cases q1 with
    | none => rfl
    | some b =>
      cases a <;> cases b <;> rfl

theorem reg1_primitive (q : Option Bool) (r s : Option TV) :
    (Prim.regRE true true 0).stepState (q.map bit) [some (bit true), r, s] =
      (do
        let q ← q
        let r ← r
        let s ← s
        some (bit (if low r then false else if low s then true else q))) := by
  cases q with
  | none => rfl
  | some q =>
    cases r with
    | none => rfl
    | some r =>
      cases s with
      | none => rfl
      | some s =>
        cases q <;> by_cases hr : r.bits % 2 = 1 <;> by_cases hs : s.bits % 2 = 1 <;>
          simp [Prim.stepState, bit, boolTy, low, hr, hs, Casper.Fixed.toBits]

theorem reg3_primitive (q : Option Bool) (p e : Option TV) :
    (Prim.regRE true true 0).stepState (q.map bit) [some (bit true), p, e] =
      (do
        let q ← q
        let p ← p
        let eb ← e.map low
        some (bit (if low p then false else if eb then true else q))) := by
  cases q with
  | none => rfl
  | some q =>
    cases p with
    | none => rfl
    | some p =>
      cases e with
      | none => rfl
      | some e =>
        cases q <;> by_cases hp : p.bits % 2 = 1 <;> by_cases he : e.bits % 2 = 1 <;>
          simp [Prim.stepState, bit, boolTy, low, hp, he, Casper.Fixed.toBits]

theorem counter_primitive (c : Option ℕ) (r : Option TV) (en : Option Bool) :
    (Prim.counter counterCfg).stepState (c.map countWord) [r, en.map bit] =
      (do
        let c ← c
        let r ← r
        let en ← en
        some (countWord (if low r then 0 else if en then (c + 1) % 2 ^ 32 else c))) := by
  cases c with
  | none => rfl
  | some c =>
    cases r with
    | none => rfl
    | some r =>
      cases en with
      | none => rfl
      | some en =>
        by_cases hr : r.bits % 2 = 1
        · cases en <;> simp [Prim.stepState, counterCfg, countWord, countTy, bit, low, hr]
        · cases en with
          | false =>
            simp [Prim.stepState, counterCfg, countWord, countTy, bit, low, hr]
          | true =>
            simp [Prim.stepState, counterCfg, countWord, countTy, bit, low, hr, Nat.mod_add_mod]

/-! ## State and netlist evaluation contracts -/

theorem reg1_initialization (inp : ℕ → ℕ → Option TV) (f : ℕ) :
    drawing.eval inp (f + 2) 0 .reg1 1 = some (bit false) := by
  rw [drawing.eval_stateful inp (p := .regRE true true 0) (by rfl) rfl rfl]
  change (drawing.eval inp (f + 1) 0 .const1 1).map
    (fun d => (⟨d.ty, Casper.Fixed.toBits d.ty.w 0⟩ : TV)) = _
  rw [eval_const1]
  rfl

theorem reg1_transition (inp : ℕ → ℕ → Option TV) (f t : ℕ) :
    drawing.eval inp (f + 1) (t + 1) .reg1 1 =
      (Prim.regRE true true 0).stepState (drawing.eval inp f t .reg1 1)
        [drawing.eval inp f t .const1 1, drawing.eval inp f t .reset 1,
          drawing.eval inp f t .start 1] := by
  rw [drawing.eval_stateful inp (p := .regRE true true 0) (by rfl) rfl rfl]
  simp [Netlist.inputs, Prim.arity, drawing, Netlist.driver, List.range_succ]

theorem reg1_contract (inp : ℕ → ℕ → Option TV) (t f : ℕ) (hf : t + 2 ≤ f) :
    drawing.eval inp f t .reg1 1 = (wordReg1 (inp 1) (inp 3) t).map bit := by
  induction t generalizing f with
  | zero =>
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
    simpa [wordReg1] using reg1_initialization inp g
  | succ t ih =>
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
    rw [reg1_transition, ih (g + 1) (by omega), eval_const1, eval_reset, eval_start,
      reg1_primitive]
    conv_rhs => rw [wordReg1]
    cases wordReg1 (inp 1) (inp 3) t <;> cases inp 3 t <;> cases inp 1 t <;> rfl

theorem reg3_initialization (inp : ℕ → ℕ → Option TV) (f : ℕ) :
    drawing.eval inp (f + 2) 0 .reg3 1 = some (bit false) := by
  rw [drawing.eval_stateful inp (p := .regRE true true 0) (by rfl) rfl rfl]
  change (drawing.eval inp (f + 1) 0 .const8 1).map
    (fun d => (⟨d.ty, Casper.Fixed.toBits d.ty.w 0⟩ : TV)) = _
  rw [eval_const8]
  rfl

theorem reg3_transition (inp : ℕ → ℕ → Option TV) (f t : ℕ) :
    drawing.eval inp (f + 1) (t + 1) .reg3 1 =
      (Prim.regRE true true 0).stepState (drawing.eval inp f t .reg3 1)
        [drawing.eval inp f t .const8 1, drawing.eval inp f t .stop 1,
          drawing.eval inp f t .logical1 1] := by
  rw [drawing.eval_stateful inp (p := .regRE true true 0) (by rfl) rfl rfl]
  simp [Netlist.inputs, Prim.arity, drawing, Netlist.driver, List.range_succ]

theorem reg3_contract (inp : ℕ → ℕ → Option TV) (t f : ℕ) (hf : t + 3 ≤ f) :
    drawing.eval inp f t .reg3 1 = (wordReg3 (inp 1) (inp 2) (inp 3) t).map bit := by
  induction t generalizing f with
  | zero =>
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
    simpa [wordReg3] using reg3_initialization inp g
  | succ t ih =>
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 3 := ⟨f - 3, by omega⟩
    rw [reg3_transition, ih (g + 2) (by omega), eval_const8, eval_stop, reg3_primitive,
      eval_logical1_low]
    conv_rhs => rw [wordReg3]
    cases wordReg3 (inp 1) (inp 2) (inp 3) t <;> cases inp 2 t <;>
      cases orLow (inp 1 t) (inp 3 t) <;> rfl

theorem logical_contract (inp : ℕ → ℕ → Option TV) (t f : ℕ) (hf : t + 4 ≤ f) :
    drawing.eval inp f t .logical 1 = (wordEnable (inp 1) (inp 2) (inp 3) t).map bit := by
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [drawing.eval_binary0 inp (p := .logical .and 2 0)
    (s₁ := .reg3) (q₁ := 1) (s₂ := .reg1) (q₂ := 1)
    (by rfl) (by rfl) (by rfl) rfl rfl rfl rfl (by intro n h; cases h),
    reg3_contract inp t g (by omega), reg1_contract inp t g (by omega), and_gate_primitive]
  unfold wordEnable
  cases wordReg3 (inp 1) (inp 2) (inp 3) t <;> cases wordReg1 (inp 1) (inp 3) t <;> rfl

theorem counter_initialization (inp : ℕ → ℕ → Option TV) (f : ℕ) :
    drawing.eval inp (f + 1) 0 .counter 1 = some (countWord 0) := by
  rw [drawing.eval_stateful inp (p := .counter counterCfg) (by rfl) rfl rfl]
  rfl

theorem counter_transition (inp : ℕ → ℕ → Option TV) (f t : ℕ) :
    drawing.eval inp (f + 1) (t + 1) .counter 1 =
      (Prim.counter counterCfg).stepState (drawing.eval inp f t .counter 1)
        [drawing.eval inp f t .reset 1, drawing.eval inp f t .logical 1] := by
  rw [drawing.eval_stateful inp (p := .counter counterCfg) (by rfl) rfl rfl]
  simp [Netlist.inputs, Prim.arity, counterCfg, drawing, Netlist.driver, List.range_succ]

theorem counter_contract (inp : ℕ → ℕ → Option TV) (t f : ℕ) (hf : t + 5 ≤ f) :
    drawing.eval inp f t .counter 1 = WordContract (inp 1) (inp 2) (inp 3) t := by
  induction t generalizing f with
  | zero =>
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simpa [WordContract, wordCount] using counter_initialization inp g
  | succ t ih =>
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
    rw [counter_transition, ih (g + 1) (by omega), eval_reset,
      logical_contract inp t (g + 1) (by omega)]
    unfold WordContract
    rw [counter_primitive]
    conv_rhs => rw [wordCount]
    cases wordCount (inp 1) (inp 2) (inp 3) t <;> cases inp 3 t <;>
      cases wordEnable (inp 1) (inp 2) (inp 3) t <;> rfl

/-! ## Complete top-level `Netlist.eval` contract -/

theorem family_contract (c : Config) (inp : ℕ → ℕ → Option TV) (t f : ℕ)
    (hf : fuel t ≤ f) :
    (generate c).eval inp f t .out 1 = WordContract (inp 1) (inp 2) (inp 3) t := by
  dsimp [fuel] at hf
  change drawing.eval inp f t .out 1 = _
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [drawing.eval_outport inp (n := 1) (s := .counter) (q := 1) (by rfl) (by rfl)]
  exact counter_contract inp t g (by omega)

theorem execute_contract (inp : ℕ → ℕ → Option TV) (t : ℕ) :
    execute inp t = WordContract (inp 1) (inp 2) (inp 3) t :=
  family_contract .fixed inp t (fuel t) (Nat.le_refl _)

theorem run_shape (inp : ℕ → ℕ → Option TV) (T : ℕ) :
    (run inp T).size = 1 ∧ ((run inp T)[0]!).size = T + 1 := by
  simp [run]

theorem run_contract (inp : ℕ → ℕ → Option TV) (T t : ℕ) (ht : t ≤ T) :
    (((run inp T)[0]?.bind (·[t]?)).getD none) = WordContract (inp 1) (inp 2) (inp 3) t := by
  simp [run, show t < T + 1 by omega, execute_contract]

theorem fuel_independence (inp : ℕ → ℕ → Option TV) (t f g : ℕ)
    (hf : fuel t ≤ f) (hg : fuel t ≤ g) :
    drawing.eval inp f t .out 1 = drawing.eval inp g t .out 1 :=
  (family_contract .fixed inp t f hf).trans (family_contract .fixed inp t g hg).symm

theorem zero_fuel_absent (inp : ℕ → ℕ → Option TV) (t : ℕ) :
    drawing.eval inp 0 t .out 1 = none := rfl

theorem run_outside_horizon (inp : ℕ → ℕ → Option TV) (T t : ℕ) (ht : T < t) :
    (((run inp T)[0]?.bind (·[t]?)).getD none) = none := by
  simp [run, show ¬ t < T + 1 by omega]

end Casper.Blocks.Stopwatch

namespace Casper.Blocks.Stopwatch.Simulink
open Casper.Simulink Casper.HW

inductive Control | start | stop | reset

def inputs : Ports := noSync (bus Control flagTy)
def outputs : Ports := noSync (single countTy)

def encode (x : Stream inputs) (p t : Nat) : Option TV :=
  match p with
  | 1 => some ((x t).tv .start)
  | 2 => some ((x t).tv .stop)
  | 3 => some ((x t).tv .reset)
  | _ => none

def decode (y : Option TV) : PortFrame outputs :=
  ⟨fun _ => Bridge.unpack countTy y, false⟩

def block : SimulinkBlock inputs outputs :=
  ⟨fun x t => decode (execute (encode x) t)⟩

theorem spec : Spec block (fun x t =>
    decode (WordContract (encode x 1) (encode x 2) (encode x 3) t)) := by
  intro x
  funext t
  exact congrArg decode (family_contract .fixed (encode x) t (fuel t) le_rfl)

end Casper.Blocks.Stopwatch.Simulink
