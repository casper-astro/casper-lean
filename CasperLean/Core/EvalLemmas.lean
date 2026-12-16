/-
  Reasoning about `Netlist.eval`: what a block's output in cycle `t` is, in terms of its
  primitive's semantics and the output streams of the blocks that drive it.

  `Netlist.eval nl inp f t b sp` is the reference evaluator of `Core/Netlist.lean` (a structural
  recursion on the fuel `f`; `Netlist.run` is the separately implemented block-by-block
  runner used by validation). Every lemma here is of the shape

      nl.eval inp (f + 1) t b sp = ⟨the primitive's rule⟩ applied to `nl.eval inp f _ s q`

  for the drivers `(s, q)` of `b`: one level of the recursion, for one primitive. They need only
  local hypotheses on the drawing (`nl.prim b = some p`, `nl.driver b j = some (s, q)`), so a
  block proof is: name the blocks on the path, instantiate these lemmas along it, and reason
  about the resulting stream expressions (the fuel only has to exceed the length of the path,
  plus the cycle count for stateful primitives, whose state at `t` is the state at `t - 1` with
  one unit of fuel less).

  The stream combinator `delayed` is kept generic so other block proofs can reuse it;
  `delayed L 0 x` is `Reorder.HW.dly L 0 x`.

  Not covered here: `Prim.lib` blocks (their meaning is an arbitrary stream function `sem`; the
  lemma `eval_lib` only unfolds the call), and correspondence with `Netlist.run` (unproved for
  these block families; unrestricted equality is false, e.g. `romLoop` with missing inputs).
  Validation uses `run`; these proofs use `eval`.
-/
import CasperLean.Core.Netlist

namespace Casper.HW

/-- A stream delayed by `L` cycles with power-up value `d` (SysGen `Delay`, a registered
output): `delayed L d x t = x (t - L)` for `t ≥ L`, `d` before. -/
def delayed {β : Type} (L : ℕ) (d : β) (x : ℕ → β) (t : ℕ) : β := if L ≤ t then x (t - L) else d

theorem delayed_of_le {β : Type} {L t : ℕ} (d : β) (x : ℕ → β) (h : L ≤ t) :
    delayed L d x t = x (t - L) := by simp [delayed, h]

theorem delayed_of_lt {β : Type} {L t : ℕ} (d : β) (x : ℕ → β) (h : t < L) :
    delayed L d x t = d := by simp [delayed]; omega

@[simp] theorem delayed_add {β : Type} (L : ℕ) (d : β) (x : ℕ → β) (t : ℕ) :
    delayed L d x (t + L) = x t := by simp [delayed]

@[simp] theorem delayed_zero {β : Type} (d : β) (x : ℕ → β) : delayed 0 d x = x := by
  funext t; simp [delayed]

/-- Two delays in series are one delay of the summed latency (same power-up value). -/
theorem delayed_delayed {β : Type} (a b : ℕ) (d : β) (x : ℕ → β) :
    delayed a d (delayed b d x) = delayed (a + b) d x := by
  funext t; unfold delayed
  by_cases h1 : a ≤ t <;> by_cases h2 : b ≤ t - a <;> by_cases h3 : a + b ≤ t <;>
    simp only [h1, h2, h3, ↓reduceIte] <;> first | omega | (congr 1; omega)

/-- `delayed` only looks at the past. -/
theorem delayed_congr {β : Type} {L t : ℕ} (d : β) {x y : ℕ → β} (h : ∀ s ≤ t, x s = y s) :
    delayed L d x t = delayed L d y t := by
  unfold delayed; split_ifs
  · exact h _ (Nat.sub_le _ _)
  · rfl

namespace Netlist

variable {ι : Type} [DecidableEq ι] (nl : Netlist ι) (inp : ℕ → ℕ → Option TV)

/-- The values on the input ports `1 .. k` of block `b` in cycle `t`, at fuel `f` (what `eval`
calls `ins`/`at_`). -/
def inputs (f : ℕ) (b : ι) (k : ℕ) (t : ℕ) : List (Option TV) :=
  (List.range k).map fun j => do
    let (s, q) ← nl.driver b (j + 1)
    nl.eval inp f t s q

/-- The same, as one `Option` (`none` if any input is `none`). -/
def inputsAll (f : ℕ) (b : ι) (k : ℕ) (t : ℕ) : Option (List TV) :=
  (List.range k).mapM fun j => do
    let (s, q) ← nl.driver b (j + 1)
    nl.eval inp f t s q

theorem inputsAll_eq (f : ℕ) (b : ι) (k t : ℕ) :
    nl.inputsAll inp f b k t = (nl.inputs inp f b k t).mapM id := by
  simp [inputsAll, inputs, List.mapM_map]

/-- A primitive with its own arm in `eval` (everything else goes through the generic
stateful / registered-combinational arm). -/
def _root_.Casper.HW.Prim.special : Prim → Bool
  | .inport _ | .delay .. | .ext .. | .romLoop .. | .tap .. | .sink .. | .lib .. => true
  | _ => false

@[simp] theorem eval_fuel_zero (t : ℕ) (b : ι) (sp : ℕ) : nl.eval inp 0 t b sp = none := rfl

/-- No such block: no value. -/
theorem eval_none {b : ι} (h : nl.prim b = none) (f t sp : ℕ) :
    nl.eval inp (f + 1) t b sp = none := by
  simp [eval, h]

theorem eval_inport {b : ι} {n : ℕ} (h : nl.prim b = some (.inport n)) (f t sp : ℕ) :
    nl.eval inp (f + 1) t b sp = inp n t := by
  simp [eval, h]

theorem eval_ext {b : ι} {n : ℕ} {ty : Ty} {ref : String} {ps : List (String × String)}
    (h : nl.prim b = some (.ext n ty ref ps)) (f t sp : ℕ) :
    nl.eval inp (f + 1) t b sp = inp n t := by
  simp [eval, h]

/-- `Delay`: the driver's value `L` cycles ago (its current type with bits 0 while `t < L`). -/
theorem eval_delay {b s : ι} {L : ℕ} {r : Bool} {q : ℕ} (hp : nl.prim b = some (.delay L r))
    (hd : nl.driver b 1 = some (s, q)) (f t sp : ℕ) :
    nl.eval inp (f + 1) t b sp =
      (nl.eval inp f t s q).bind fun now =>
        if L ≤ t then nl.eval inp f (t - L) s q else some { now with bits := 0 } := by
  simp [eval, hp, hd]

/-- `Delay` on a stream of one type `ty` is `delayed L 0` on its bits. -/
theorem eval_delay_delayed {b s : ι} {L : ℕ} {r : Bool} {q : ℕ} {ty : Ty} {x : ℕ → ℕ}
    (hp : nl.prim b = some (.delay L r)) (hd : nl.driver b 1 = some (s, q)) (f : ℕ)
    (hx : ∀ t, nl.eval inp f t s q = some ⟨ty, x t⟩) (t sp : ℕ) :
    nl.eval inp (f + 1) t b sp = some ⟨ty, delayed L 0 x t⟩ := by
  rw [nl.eval_delay inp hp hd, hx, Option.bind_some]
  unfold delayed; split_ifs
  · exact hx _
  · rfl

/-- `ROM` in a loop (`romLoop`): the table word at the driver's address `L` cycles ago. -/
theorem eval_romLoop {b s : ι} {tbl : List ℕ} {ty : Ty} {L : ℕ} {ps : List (String × String)}
    {q : ℕ} (hp : nl.prim b = some (.romLoop tbl ty L ps)) (hd : nl.driver b 1 = some (s, q))
    (f t sp : ℕ) :
    nl.eval inp (f + 1) t b sp =
      if t < L then some ⟨ty, 0⟩
      else (nl.eval inp f (t - L) s q).map fun x => ⟨ty, tbl.getD (x.bits % tbl.length) 0⟩ := by
  simp only [eval, hp, hd]
  split_ifs <;> (try simp) <;> cases nl.eval inp f (t - L) s q <;> rfl

theorem eval_romLoop_delayed {b s : ι} {tbl : List ℕ} {ty : Ty} {L : ℕ}
    {ps : List (String × String)} {q : ℕ} {aty : Ty} {x : ℕ → ℕ}
    (hp : nl.prim b = some (.romLoop tbl ty L ps)) (hd : nl.driver b 1 = some (s, q)) (f : ℕ)
    (hx : ∀ t, nl.eval inp f t s q = some ⟨aty, x t⟩) (t sp : ℕ) :
    nl.eval inp (f + 1) t b sp =
      some ⟨ty, delayed L 0 (fun t => tbl.getD (x t % tbl.length) 0) t⟩ := by
  rw [nl.eval_romLoop inp hp hd]
  unfold delayed
  split_ifs with h1 h2 <;> first | omega | simp [hx]

/-- Sinks and taps carry no value. -/
theorem eval_sink {b : ι} {ref : String} {ps : List (String × String)}
    (h : nl.prim b = some (.sink ref ps)) (f t sp : ℕ) : nl.eval inp (f + 1) t b sp = none := by
  simp [eval, h]

theorem eval_tap {b : ι} {base : ℕ} {ref : String} {ps : List (String × String)} {nin nout : ℕ}
    (h : nl.prim b = some (.tap base ref ps nin nout)) (f t sp : ℕ) :
    nl.eval inp (f + 1) t b sp = none := by
  simp [eval, h]

/-- A library block: its stream function `sem` on the drivers' prefixes `0 .. t`. -/
theorem eval_lib {b : ι} {ref : String} {ps : List (String × String)} {nin nout : ℕ}
    {sem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV))}
    (h : nl.prim b = some (.lib ref ps nin nout sem)) (f t sp : ℕ) :
    nl.eval inp (f + 1) t b sp =
      ((sem ((List.range nin).toArray.map fun j => (List.range (t + 1)).toArray.map fun t' =>
          do let (s, q) ← nl.driver b (j + 1); nl.eval inp f t' s q) t)[sp - 1]?.bind
        (·[t]?)).getD none := by
  simp [eval, h]

/-- The generic arm of `eval` for a stateful primitive (`Counter`, `Register` with ports): the
output is the state, `initState` of the cycle-0 inputs at `t = 0`, else `stepState` of the
previous output (one unit of fuel less) and the previous cycle's inputs. -/
theorem eval_stateful {b : ι} {p : Prim} (hp : nl.prim b = some p) (hsp : p.special = false)
    (hst : p.stateful = true) (f t sp : ℕ) :
    nl.eval inp (f + 1) t b sp =
      if t = 0 then p.initState (nl.inputs inp f b p.arity 0)
      else p.stepState (nl.eval inp f (t - 1) b 1) (nl.inputs inp f b p.arity (t - 1)) := by
  cases p <;> simp [Prim.special] at hsp <;> simp [Prim.stateful] at hst <;>
    simp only [eval, hp, inputs, Prim.stateful, ↓reduceIte]

/-- The generic arm of `eval` for a combinational primitive of latency `λ = p.latency` (every
primitive but the stateful ones, `Outport`, and those with an arm of their own): `evalComb` of the
inputs `λ` cycles ago, with bits 0 (in the type of `evalComb` of this cycle's inputs) while
`t < λ`. -/
theorem eval_comb {b : ι} {p : Prim} (hp : nl.prim b = some p) (hsp : p.special = false)
    (hst : p.stateful = false) (hout : ∀ n, p ≠ .outport n) (f t sp : ℕ) :
    nl.eval inp (f + 1) t b sp =
      (nl.inputsAll inp f b p.arity t).bind fun ins => (p.evalComb ins).bind fun now =>
        if p.latency = 0 then some now
        else if p.latency ≤ t then (nl.inputsAll inp f b p.arity (t - p.latency)).bind p.evalComb
        else some { now with bits := 0 } := by
  cases p <;> simp [Prim.special] at hsp <;> simp [Prim.stateful] at hst <;>
    first
    | exact absurd rfl (hout _)
    | simp only [eval, hp, inputsAll, Prim.stateful, Bool.false_eq_true, ↓reduceIte,
        Option.pure_def, Option.bind_eq_bind]

/-- `Outport`: the value it is wired to. -/
theorem eval_outport {b s : ι} {n q : ℕ} (hp : nl.prim b = some (.outport n))
    (hd : nl.driver b 1 = some (s, q)) (f t sp : ℕ) :
    nl.eval inp (f + 1) t b sp = nl.eval inp f t s q := by
  cases h : nl.eval inp f t s q <;> simp [eval, hp, hd, Prim.stateful, Prim.arity, h]

/-- `Constant`: its (saturated) value in every cycle. -/
theorem eval_constant {b : ι} {ty : Ty} {raw : ℤ} {str : String} {atxt : Option String}
    (hp : nl.prim b = some (.constant ty raw str atxt)) (f t sp : ℕ) :
    nl.eval inp (f + 1) t b sp =
      some ⟨ty, Casper.Fixed.toBits ty.w (Casper.Fixed.fit .saturate (ty.arith = .signed ∧ ¬ ty.bool) ty.w raw)⟩ := by
  simp [eval, hp, Prim.stateful, Prim.arity, Prim.evalComb, Prim.latency]

/-- `Register` (no ports): the driver's value one cycle ago (bits 0 at power-up). -/
theorem eval_register {b s : ι} {q : ℕ} (hp : nl.prim b = some .register)
    (hd : nl.driver b 1 = some (s, q)) (f t sp : ℕ) :
    nl.eval inp (f + 1) t b sp =
      (nl.eval inp f t s q).bind fun now =>
        if 1 ≤ t then nl.eval inp f (t - 1) s q else some { now with bits := 0 } := by
  cases h : nl.eval inp f t s q <;> cases h2 : nl.eval inp f (t - 1) s q <;>
    simp [eval, hp, hd, Prim.stateful, Prim.arity, Prim.latency, Prim.evalComb, h, h2]

theorem eval_register_delayed {b s : ι} {q : ℕ} {ty : Ty} {x : ℕ → ℕ}
    (hp : nl.prim b = some .register) (hd : nl.driver b 1 = some (s, q)) (f : ℕ)
    (hx : ∀ t, nl.eval inp f t s q = some ⟨ty, x t⟩) (t sp : ℕ) :
    nl.eval inp (f + 1) t b sp = some ⟨ty, delayed 1 0 x t⟩ := by
  rw [nl.eval_register inp hp hd, hx, Option.bind_some]
  unfold delayed; split_ifs
  · exact hx _
  · rfl

/-- Latency-0 combinational primitives (`Slice`, `Concat`, `Reinterpret`, `Scale`, `Logical`
with latency 0, ...): `evalComb` of this cycle's inputs. -/
theorem eval_comb0 {b : ι} {p : Prim} (hp : nl.prim b = some p) (hsp : p.special = false)
    (hst : p.stateful = false) (hl : p.latency = 0) (hout : ∀ n, p ≠ .outport n) (f t sp : ℕ) :
    nl.eval inp (f + 1) t b sp = (nl.inputsAll inp f b p.arity t).bind p.evalComb := by
  rw [nl.eval_comb inp hp hsp hst hout]
  simp only [hl, ↓reduceIte]
  cases nl.inputsAll inp f b p.arity t with
  | none => rfl
  | some ins => simp only [Option.bind_some]; cases p.evalComb ins <;> rfl

/-- A combinational primitive with one driven input. -/
theorem eval_unary0 {b s : ι} {p : Prim} {q : ℕ}
    (hp : nl.prim b = some p) (hd : nl.driver b 1 = some (s, q))
    (ha : p.arity = 1) (hsp : p.special = false) (hst : p.stateful = false)
    (hl : p.latency = 0) (hout : ∀ n, p ≠ .outport n) (f t sp : ℕ) :
    nl.eval inp (f + 1) t b sp =
      (nl.eval inp f t s q).bind (fun x => p.evalComb [x]) := by
  rw [nl.eval_comb0 inp hp hsp hst hl hout]
  simp [inputsAll, ha, hd, List.range_succ, Option.bind_assoc]

/-- A combinational primitive with two driven inputs, in port order. -/
theorem eval_binary0 {b s₁ s₂ : ι} {p : Prim} {q₁ q₂ : ℕ}
    (hp : nl.prim b = some p)
    (hd₁ : nl.driver b 1 = some (s₁, q₁)) (hd₂ : nl.driver b 2 = some (s₂, q₂))
    (ha : p.arity = 2) (hsp : p.special = false) (hst : p.stateful = false)
    (hl : p.latency = 0) (hout : ∀ n, p ≠ .outport n) (f t sp : ℕ) :
    nl.eval inp (f + 1) t b sp = (do
      let x ← nl.eval inp f t s₁ q₁
      let y ← nl.eval inp f t s₂ q₂
      p.evalComb [x, y]) := by
  rw [nl.eval_comb0 inp hp hsp hst hl hout]
  simp [inputsAll, ha, hd₁, hd₂, List.range_succ, Option.bind_assoc]

/-- `Counter`: `start` at power-up, then `stepState` of the previous count and the previous
cycle's port values. The previous count is evaluated with one unit of fuel less. -/
theorem eval_counter_zero {b : ι} {c : CounterCfg} (hp : nl.prim b = some (.counter c)) (f sp : ℕ) :
    nl.eval inp (f + 1) 0 b sp = some ⟨{ w := c.w }, c.start % 2 ^ c.w⟩ := by
  simp [eval, hp, Prim.stateful, Prim.initState]

theorem eval_counter_succ {b : ι} {c : CounterCfg} (hp : nl.prim b = some (.counter c)) (f t sp : ℕ) :
    nl.eval inp (f + 1) (t + 1) b sp =
      (Prim.counter c).stepState (nl.eval inp f t b 1)
        (nl.inputs inp f b (Prim.counter c).arity t) := by
  simp [eval, hp, inputs, Prim.stateful]

/-- A free-running counter with no ports counts up by `step` every cycle (`t < f` so that the
fuel lasts). -/
theorem eval_counter_free {b : ι} {c : CounterCfg} (hp : nl.prim b = some (.counter c))
    (hup : c.up = true) (hrst : c.rst = false) (hld : c.load = false) (hen : c.en = false) :
    ∀ f t, t < f → ∀ sp, nl.eval inp f t b sp = some ⟨{ w := c.w }, (c.start + t * c.step) % 2 ^ c.w⟩ := by
  intro f
  induction f with
  | zero => intro t h; omega
  | succ f ih =>
    intro t ht sp
    cases t with
    | zero => rw [nl.eval_counter_zero inp hp]; simp
    | succ t =>
      rw [nl.eval_counter_succ inp hp, ih t (by omega)]
      simp [Prim.stepState, Prim.arity, hrst, hld, hen, hup, inputs, Nat.mod_add_mod, Nat.add_mul,
        Nat.add_assoc]

/-- `Register` with `rst`/`en` ports: `init` (in the data input's type) at power-up, then
`stepState` of the previous output and the previous cycle's ports. -/
theorem eval_regRE_zero {b : ι} {r e : Bool} {i : ℤ} (hp : nl.prim b = some (.regRE r e i))
    (f sp : ℕ) :
    nl.eval inp (f + 1) 0 b sp =
      (Prim.regRE r e i).initState (nl.inputs inp f b (Prim.regRE r e i).arity 0) := by
  simp [eval, hp, inputs, Prim.stateful]

theorem eval_regRE_succ {b : ι} {r e : Bool} {i : ℤ} (hp : nl.prim b = some (.regRE r e i))
    (f t sp : ℕ) :
    nl.eval inp (f + 1) (t + 1) b sp =
      (Prim.regRE r e i).stepState (nl.eval inp f t b 1)
        (nl.inputs inp f b (Prim.regRE r e i).arity t) := by
  simp [eval, hp, inputs, Prim.stateful]

/-! ### Pilot: a chain of delays

Inport → `Delay L₁` → `Delay L₂` → Outport, on an input stream of one type: the output is the
input delayed by `L₁ + L₂` (bits 0 before). `eval` needs fuel 4 (the path length). -/

/-- Blocks of the pilot drawing. -/
inductive ChainV | inp | d1 | d2 | out
  deriving DecidableEq, Repr

def chain (L₁ L₂ : ℕ) : Netlist ChainV where
  blocks := [(.inp, .inport 1), (.d1, .delay L₁ true), (.d2, .delay L₂ true), (.out, .outport 1)]
  wires := [⟨.inp, 1, .d1, 1⟩, ⟨.d1, 1, .d2, 1⟩, ⟨.d2, 1, .out, 1⟩]
  name := fun | .inp => "in" | .d1 => "d1" | .d2 => "d2" | .out => "out"

theorem chain_out (L₁ L₂ : ℕ) (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ t, inp 1 t = some ⟨ty, x t⟩) (f : ℕ) (hf : 4 ≤ f) (t : ℕ) :
    (chain L₁ L₂).eval inp f t .out 1 = some ⟨ty, delayed (L₁ + L₂) 0 x t⟩ := by
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 4 := ⟨f - 4, by omega⟩
  have p_in : (chain L₁ L₂).prim .inp = some (.inport 1) := by simp [chain, prim]
  have p_d1 : (chain L₁ L₂).prim .d1 = some (.delay L₁ true) := by simp [chain, prim]
  have p_d2 : (chain L₁ L₂).prim .d2 = some (.delay L₂ true) := by simp [chain, prim]
  have p_out : (chain L₁ L₂).prim .out = some (.outport 1) := by simp [chain, prim]
  have w_d1 : (chain L₁ L₂).driver .d1 1 = some (.inp, 1) := by simp [chain, driver]
  have w_d2 : (chain L₁ L₂).driver .d2 1 = some (.d1, 1) := by simp [chain, driver]
  have w_out : (chain L₁ L₂).driver .out 1 = some (.d2, 1) := by simp [chain, driver]
  have h_in : ∀ t, (chain L₁ L₂).eval inp (g + 1) t .inp 1 = some ⟨ty, x t⟩ := fun t => by
    rw [(chain L₁ L₂).eval_inport inp p_in]; exact hx t
  have h_d1 : ∀ t, (chain L₁ L₂).eval inp (g + 2) t .d1 1 = some ⟨ty, delayed L₁ 0 x t⟩ := fun t =>
    (chain L₁ L₂).eval_delay_delayed inp p_d1 w_d1 (g + 1) h_in t 1
  have h_d2 : ∀ t, (chain L₁ L₂).eval inp (g + 3) t .d2 1 =
      some ⟨ty, delayed L₂ 0 (delayed L₁ 0 x) t⟩ := fun t =>
    (chain L₁ L₂).eval_delay_delayed inp p_d2 w_d2 (g + 2) h_d1 t 1
  rw [show g + 4 = (g + 3) + 1 by rfl, (chain L₁ L₂).eval_outport inp p_out w_out,
    h_d2, delayed_delayed, Nat.add_comm L₂ L₁]

end Netlist
end Casper.HW
