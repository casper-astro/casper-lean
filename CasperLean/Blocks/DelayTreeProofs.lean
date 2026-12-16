import CasperLean.Blocks.DelayTreeStructure
import CasperLean.Blocks.DelayTreeHistory

namespace Casper.Blocks.DelayTree
open Casper.HW

def zeroTV (v : TV) : TV := { v with bits := 0 }
@[simp] theorem zeroTV_idempotent (v : TV) : zeroTV (zeroTV v) = zeroTV v := rfl

/-- Every actual register, including registers on terminated paths, executes
the composition of exactly column+1 existing Delay primitives. Fuel is only
structural depth: it does not grow with the observation clock. -/
theorem eval_reg (s : Shape) (rt : Bool) (inp : ℕ → ℕ → Option TV)
    (hb : 0 < s.bfac) (c r extra t : ℕ) (hc : c ≤ s.columns) (hr : r < s.bfac^c) :
    (drawing s rt).eval inp (extra+c+2) t (.reg c r) 1 =
      cascade zeroTV (c+1) (inp 1) t := by
  induction c generalizing r extra t with
  | zero =>
    have hr0 : r = 0 := by simpa using hr
    subst r
    rw [(drawing s rt).eval_delay inp (prim_reg s rt 0 0 hc (by simp))
      (driver_reg s rt 0 0 hc (by simp))]
    simp only [parent, ↓reduceIte]
    have hx : ∀ u, (drawing s rt).eval inp (extra+1) u .input 1 = inp 1 u :=
      fun u => (drawing s rt).eval_inport inp (prim_input s rt) extra u 1
    cases t <;> simp [hx, cascade, delaySample, zeroTV]
  | succ c ih =>
    have hp : r / s.bfac < s.bfac^c := parent_valid s hb c r hr
    have htime : extra+(c+1)+2 = (extra+c+2)+1 := by omega
    rw [htime, (drawing s rt).eval_delay inp (prim_reg s rt (c+1) r hc hr)
      (driver_reg s rt (c+1) r hc hr)]
    simp only [parent, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
      ↓reduceIte, Nat.add_sub_cancel]
    have hx : ∀ u, (drawing s rt).eval inp (extra+c+2) u (.reg c (r/s.bfac)) 1 =
        cascade zeroTV (c+1) (inp 1) u :=
      fun u => ih (r/s.bfac) extra u (by omega) hp
    cases t <;> simp [hx, cascade, delaySample, zeroTV]

/-- Exact recursive Netlist.eval output, for every public lane, every history,
every clock, and every additional amount of fuel. -/
theorem eval_output (s : Shape) (rt : Bool) (inp : ℕ → ℕ → Option TV)
    (hs : s.Valid) (r extra t : ℕ) (hr : r < s.fanout) :
    (drawing s rt).eval inp (extra+s.columns+3) t (.output r) 1 =
      cascade zeroTV s.latency (inp 1) t := by
  have htime : extra+s.columns+3 = (extra+s.columns+2)+1 := by omega
  rw [htime, (drawing s rt).eval_outport inp (prim_output s rt r hr hs.2.2.2)
    (driver_output s rt r hr hs.2.2.2)]
  exact eval_reg s rt inp (by have := hs.1; omega) s.columns r extra t le_rfl
    (Nat.lt_of_lt_of_le hr hs.2.2.2)

/-- Public execution entry point: finite prefixes of the actual recursive
Netlist.eval, at proved sufficient fuel. It does not call Netlist.run. -/
def execute (s : Shape) (rt : Bool) (x : ℕ → Option TV) (T : ℕ) : Array (Array (Option TV)) :=
  Array.ofFn fun r : Fin s.fanout => Array.ofFn fun t : Fin (T+1) =>
    (drawing s rt).eval (fun _ => x) (s.columns+3) t.val (.output r.val) 1

def sample (s : Shape) (rt : Bool) (x : ℕ → Option TV) (T r t : ℕ) : Option TV :=
  ((execute s rt x T)[r]?.bind fun ys => ys[t]?).getD none

/-- Array input adapter: missing port 1 or a short/absent sample becomes none.
Other input arrays have no connected public input in this family. -/
def fromArray (ins : Array (Array (Option TV))) (t : ℕ) : Option TV :=
  (ins[0]?.bind fun xs => xs[t]?).getD none

def executeArray (s : Shape) (rt : Bool) (ins : Array (Array (Option TV))) (T : ℕ) :
    Array (Array (Option TV)) := execute s rt (fromArray ins) T

/-- Independent whole-interface specification: lane count, prefix length, and
the closed-form input-history clause are all part of the equality. -/
noncomputable def contract (s : Shape) (x : ℕ → Option TV) (T : ℕ) : Array (Array (Option TV)) :=
  Array.ofFn fun _ : Fin s.fanout => Array.ofFn fun t : Fin (T+1) =>
    historySpec zeroTV s.latency x t.val

theorem execute_contract (s : Shape) (rt : Bool) (hs : s.Valid)
    (x : ℕ → Option TV) (T : ℕ) : execute s rt x T = contract s x T := by
  apply congrArg Array.ofFn
  funext r
  apply congrArg Array.ofFn
  funext t
  change (drawing s rt).eval (fun _ => x) (s.columns+3) t.val (.output r.val) 1 = _
  have he := eval_output s rt (fun _ => x) hs r.val 0 t.val r.isLt
  simp only [Nat.zero_add] at he
  rw [he, cascade_eq_historySpec zeroTV zeroTV_idempotent]

theorem execute_shape (s : Shape) (rt : Bool) (x : ℕ → Option TV) (T : ℕ) :
    (execute s rt x T).size = s.fanout ∧
      ∀ r (hr : r < s.fanout), ((execute s rt x T)[r]'(by simpa [execute] using hr)).size = T+1 := by
  simp [execute]

theorem sample_cascade (s : Shape) (rt : Bool) (hs : s.Valid)
    (x : ℕ → Option TV) (T r t : ℕ) (hr : r < s.fanout) (ht : t ≤ T) :
    sample s rt x T r t = cascade zeroTV s.latency x t := by
  simp only [sample, execute, Array.getElem?_ofFn, hr, dite_eq_left,
    Option.bind_some, show t < T+1 by omega, Option.getD_some]
  simpa only [Nat.zero_add] using eval_output s rt (fun _ => x) hs r 0 t hr

theorem sample_contract (s : Shape) (rt : Bool) (hs : s.Valid)
    (x : ℕ → Option TV) (T r t : ℕ) (hr : r < s.fanout) (ht : t ≤ T) :
    sample s rt x T r t = historySpec zeroTV s.latency x t := by
  rw [sample_cascade s rt hs x T r t hr ht,
    cascade_eq_historySpec zeroTV zeroTV_idempotent]

theorem outside_interface (s : Shape) (rt : Bool) (x : ℕ → Option TV)
    (T r t : ℕ) (h : s.fanout ≤ r ∨ T < t) : sample s rt x T r t = none := by
  rcases h with hr | ht
  · simp [sample, execute, show ¬ r < s.fanout by omega]
  · by_cases hr : r < s.fanout <;>
      simp [sample, execute, hr, show ¬ t < T+1 by omega]

/-- State observation for every generated delay register; this is an actual
node value of Netlist.eval, not a separately assumed reference state. -/
def state (s : Shape) (rt : Bool) (x : ℕ → Option TV) (c r t : ℕ) : Option TV :=
  (drawing s rt).eval (fun _ => x) (c+2) t (.reg c r) 1

theorem state_contract (s : Shape) (rt : Bool) (hs : s.Valid)
    (x : ℕ → Option TV) (c r t : ℕ) (hc : c ≤ s.columns) (hr : r < s.bfac^c) :
    state s rt x c r t = historySpec zeroTV (c+1) x t := by
  rw [state, show c+2 = 0+c+2 by omega,
    eval_reg s rt (fun _ => x) (by have := hs.1; omega) c r 0 t hc hr,
    cascade_eq_historySpec zeroTV zeroTV_idempotent]

theorem state_initial (s : Shape) (rt : Bool) (hs : s.Valid)
    (x : ℕ → Option TV) (c r : ℕ) (hc : c ≤ s.columns) (hr : r < s.bfac^c) :
    state s rt x c r 0 = (x 0).map zeroTV := by
  rw [state_contract s rt hs x c r 0 hc hr, historySpec_zero_time]

theorem state_root_step (s : Shape) (rt : Bool) (hs : s.Valid)
    (x : ℕ → Option TV) (t : ℕ) :
    state s rt x 0 0 (t+1) = (x (t+1)).bind (fun _ => x t) := by
  rw [state, eval_reg s rt (fun _ => x) (by have := hs.1; omega) 0 0 0 (t+1) (by omega) (by simp)]
  simp [cascade, delaySample]

theorem state_branch_step (s : Shape) (rt : Bool) (hs : s.Valid)
    (x : ℕ → Option TV) (c r t : ℕ) (hc : c < s.columns) (hr : r < s.bfac^(c+1)) :
    state s rt x (c+1) r (t+1) =
      (state s rt x c (r/s.bfac) (t+1)).bind
        (fun _ => state s rt x c (r/s.bfac) t) := by
  have hb : 0 < s.bfac := by have := hs.1; omega
  have hp := parent_valid s hb c r hr
  simp only [state]
  have houter := eval_reg s rt (fun _ => x) hb (c+1) r 0 (t+1) (by omega) hr
  have hnow := eval_reg s rt (fun _ => x) hb c (r/s.bfac) 0 (t+1) (by omega) hp
  have hpast := eval_reg s rt (fun _ => x) hb c (r/s.bfac) 0 t (by omega) hp
  simp only [Nat.zero_add] at houter hnow hpast
  rw [houter, hnow, hpast]
  simp [cascade, delaySample]

theorem prefix_consistent (s : Shape) (rt : Bool) (hs : s.Valid)
    (x y : ℕ → Option TV) (T U r t : ℕ) (hr : r < s.fanout)
    (ht : t ≤ T) (hu : t ≤ U) (hxy : ∀ k ≤ t, x k = y k) :
    sample s rt x T r t = sample s rt y U r t := by
  rw [sample_cascade s rt hs x T r t hr ht, sample_cascade s rt hs y U r t hr hu]
  exact cascade_prefix_congr zeroTV zeroTV_idempotent s.latency t x y hxy

theorem retiming_semantics (s : Shape) (hs : s.Valid) (x : ℕ → Option TV) (T : ℕ) :
    execute s true x T = execute s false x T := by
  rw [execute_contract s true hs, execute_contract s false hs]

/-- The generated graph discharges the validity, connectivity, and semantics
hypotheses of the public contract for every successful resolved parameter pair. -/
theorem generate_complete (p : Params) (s : Shape) (h : resolve p = .ok s) :
    s.Valid ∧ generate p = .ok (drawing s true) ∧
      (drawing s true).clean = drawing s true ∧
      ∀ x T, execute s true x T = contract s x T := by
  exact ⟨resolve_valid h, by simp [generate, h, Except.map], clean_drawing s true,
    fun x T => execute_contract s true (resolve_valid h) x T⟩

end Casper.Blocks.DelayTree
