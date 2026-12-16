/- Exact enabled-register and enabled-register-chain semantics used by bus_delay. -/
import CasperLean.Blocks.Delay
import CasperLean.Core.EvalLemmas

namespace Casper.Blocks
open Casper.HW

/-- One enabled register, initialized to zero. The enable at cycle `t` controls
the state visible at `t+1`; a low enable holds the current output. -/
def enabledRegister (x : ℕ → ℕ) (en : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t+1 => if en t then x t else enabledRegister x en t

/-- `L` registers with a common enable, as drawn by the enabled Delay primitive. -/
def enabledPipeline (L : ℕ) (x : ℕ → ℕ) (en : ℕ → Bool) : ℕ → ℕ :=
  match L with
  | 0 => x
  | L+1 => enabledRegister (enabledPipeline L x en) en

theorem enabledPipeline_succ_time (L : ℕ) (x : ℕ → ℕ) (en : ℕ → Bool) (t : ℕ) :
    enabledPipeline (L+1) x en (t+1) =
      if en t then enabledPipeline L x en t else enabledPipeline (L+1) x en t := rfl

theorem enabledPipeline_initial (L : ℕ) (x : ℕ → ℕ) (en : ℕ → Bool) (hL : 0 < L) :
    enabledPipeline L x en 0 = 0 := by
  cases L with
  | zero => omega
  | succ L => rfl

theorem enabledPipeline_hold (L : ℕ) (x : ℕ → ℕ) (en : ℕ → Bool)
    (hL : 0 < L) (t : ℕ) (he : en t = false) :
    enabledPipeline L x en (t+1) = enabledPipeline L x en t := by
  cases L with
  | zero => omega
  | succ L => simp [enabledPipeline_succ_time,he]

private theorem enabledRegister_lt (x : ℕ → ℕ) (en : ℕ → Bool) (bound : ℕ)
    (hb : 0 < bound) (hx : ∀ t, x t < bound) (t : ℕ) : enabledRegister x en t < bound := by
  induction t with
  | zero => exact hb
  | succ t ih =>
    cases he : en t <;> simp [enabledRegister,he,hx t,ih]

/-- Register stages preserve every strict positive bound on data words. -/
theorem enabledPipeline_lt (L : ℕ) (x : ℕ → ℕ) (en : ℕ → Bool) (bound : ℕ)
    (hb : 0 < bound) (hx : ∀ t, x t < bound) (t : ℕ) : enabledPipeline L x en t < bound := by
  induction L generalizing t with
  | zero => exact hx t
  | succ L ih => exact enabledRegister_lt _ en bound hb ih t

/-- With enable always asserted, the register chain is the ordinary cycle delay. -/
theorem enabledPipeline_always (L : ℕ) (x : ℕ → ℕ) (en : ℕ → Bool)
    (he : ∀ t, en t = true) (t : ℕ) : enabledPipeline L x en t = delayed L 0 x t := by
  induction L generalizing t with
  | zero => simp [enabledPipeline,delayed]
  | succ L ih =>
    cases t with
    | zero => simp [enabledPipeline,enabledRegister,delayed]
    | succ t => simp [enabledPipeline,enabledRegister,he,ih,delayed]

def delayEnInput (ins : Array (Array (Option TV))) (j t : ℕ) : Option TV :=
  (ins.getD j #[]).getD t none

theorem delayEnInput_eq_sample (ins : Array (Array (Option TV))) (j t : ℕ) :
    delayEnInput ins j t = (ins[j]?.bind (·[t]?)).getD none := by
  cases h : ins[j]? <;> simp [delayEnInput,Array.getD_eq_getD_getElem?,h]

def delayEnEnabled (ins : Array (Array (Option TV))) (t : ℕ) : Bool :=
  match delayEnInput ins 1 t with
  | some v => v.bits != 0
  | none => false

def delayEnInitialTy (ins : Array (Array (Option TV))) : Ty :=
  match delayEnInput ins 0 0 with
  | some v => v.ty
  | none => {w := 1}

/-- Full optional-value state, preserving the model's behavior for missing data. -/
def delayEnState (ins : Array (Array (Option TV))) : ℕ → Option TV
  | 0 => some ⟨delayEnInitialTy ins,0⟩
  | t+1 => if delayEnEnabled ins t then delayEnInput ins 0 t else delayEnState ins t

private theorem fold_states {α : Type} (s : ℕ → α) (step : ℕ → α → α)
    (hs : ∀ t, step t (s t) = s (t+1)) (n : ℕ) :
    (List.range n).foldl (fun acc t => (step t acc.1,acc.2.push acc.1)) (s 0,#[]) =
      (s n,(List.range n).toArray.map s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,ih]
    simp only [List.foldl_cons,List.foldl_nil,hs]
    congr 1
    apply Array.toList_inj.mp
    simp

/-- Exact full output array of the actual enabled-register function, for arbitrary
input arrays, including missing data and enables. -/
theorem delayEnSem_eq (ins : Array (Array (Option TV))) (T : ℕ) :
    delayEnSem ins T = #[(List.range (T+1)).toArray.map (delayEnState ins)] := by
  have h := fold_states (delayEnState ins)
    (fun t st => if delayEnEnabled ins t then delayEnInput ins 0 t else st)
    (fun _ => rfl) (T+1)
  have h' := congrArg (fun p : Option TV × Array (Option TV) => #[p.2]) h
  exact h'

/-- A disabled cycle holds the exact optional register state. -/
theorem delayEnState_hold (ins : Array (Array (Option TV))) (t : ℕ)
    (he : delayEnEnabled ins t = false) : delayEnState ins (t+1) = delayEnState ins t := by
  simp [delayEnState,he]

/-- An enabled cycle loads the data sample, including `none` if it is absent. -/
theorem delayEnState_load (ins : Array (Array (Option TV))) (t : ℕ)
    (he : delayEnEnabled ins t = true) : delayEnState ins (t+1) = delayEnInput ins 0 t := by
  simp [delayEnState,he]

private theorem delayEnState_value (ins : Array (Array (Option TV))) (T : ℕ)
    (ty : Ty) (x : ℕ → ℕ) (en : ℕ → Bool)
    (hx : ∀ t ≤ T, delayEnInput ins 0 t = some ⟨ty,x t⟩)
    (he : ∀ t ≤ T, delayEnEnabled ins t = en t) (t : ℕ) (ht : t ≤ T) :
    delayEnState ins t = some ⟨ty,enabledRegister x en t⟩ := by
  induction t with
  | zero => simp [delayEnState,delayEnInitialTy,hx 0 (by omega),enabledRegister]
  | succ t ih =>
    rw [delayEnState,he t (by omega)]
    cases hen : en t <;> simp [hen,hx t (by omega),ih (by omega),enabledRegister]

/-- Present fixed-type data yields the exact enabled-register recurrence. Only
the finite input prefix used by this call is assumed present. -/
theorem delayEnSem_value (ins : Array (Array (Option TV))) (T : ℕ)
    (ty : Ty) (x : ℕ → ℕ) (en : ℕ → Bool)
    (hx : ∀ t ≤ T, delayEnInput ins 0 t = some ⟨ty,x t⟩)
    (he : ∀ t ≤ T, delayEnEnabled ins t = en t) (t : ℕ) (ht : t ≤ T) :
    ((delayEnSem ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨ty,enabledRegister x en t⟩ := by
  rw [delayEnSem_eq]
  simpa [show t < T+1 by omega] using delayEnState_value ins T ty x en hx he t ht

/-- The actual fold adds one enabled register after the preceding chain. -/
theorem delayEnLSem_succ (L : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    delayEnLSem (L+1) ins T =
      delayEnSem #[(delayEnLSem L ins T).getD 0 #[],ins.getD 1 #[]] T := by
  simp [delayEnLSem,List.range_succ,List.foldl_append]

/-- The generated enabled Delay chain implements `L` simultaneous enabled
registers, with zero initial state in every register. -/
theorem delayEnLSem_value (L : ℕ) (ins : Array (Array (Option TV))) (T : ℕ)
    (ty : Ty) (x : ℕ → ℕ) (en : ℕ → Bool)
    (hx : ∀ t ≤ T, delayEnInput ins 0 t = some ⟨ty,x t⟩)
    (he : ∀ t ≤ T, delayEnEnabled ins t = en t) (t : ℕ) (ht : t ≤ T) :
    ((delayEnLSem L ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨ty,enabledPipeline L x en t⟩ := by
  induction L generalizing t with
  | zero => simpa [delayEnLSem,enabledPipeline,delayEnInput] using hx t ht
  | succ L ih =>
    rw [delayEnLSem_succ]
    apply delayEnSem_value _ T ty (enabledPipeline L x en) en _ _ t ht
    · intro s hs
      have h := (delayEnInput_eq_sample (delayEnLSem L ins T) 0 s).trans (ih s hs)
      simpa [delayEnInput] using h
    · intro s hs
      simpa [delayEnEnabled,delayEnInput] using he s hs

end Casper.Blocks
