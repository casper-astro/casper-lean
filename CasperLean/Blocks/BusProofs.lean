/-
  Universal correctness of the actual complex bus packing/unpacking drawings.
  These theorems use `Netlist.eval`, the recursive reference semantics. They do not
  assume or assert the unproved correspondence with the optimized `Netlist.run`.
-/
import CasperLean.Core.EvalLemmas
import CasperLean.Blocks.Bus
import CasperLean.Blocks.Cosin

namespace Casper.Blocks
open Casper.HW

private theorem reinterpret_eval {ι : Type} [DecidableEq ι] (nl : Netlist ι)
    (inp : ℕ → ℕ → Option TV) (b s : ι) (a : Arith) (bp : ℤ)
    (hp : nl.prim b = some (.reinterpret a bp)) (hd : nl.driver b 1 = some (s, 1))
    (f t : ℕ) : nl.eval inp (f + 1) t b 1 =
      (nl.eval inp f t s 1).map (fun x =>
        ⟨{ x.ty with arith := a, bp := bp, bool := false }, x.bits⟩) := by
  rw [nl.eval_unary0 inp hp hd rfl rfl rfl rfl (by intro n h; cases h)]
  cases nl.eval inp f t s 1 <;> rfl

/-- `ri_to_c` places the real input above the imaginary input, preserving their raw
bits regardless of signedness or binary point. There are no registers. -/
theorem riToC_eval (inp : ℕ → ℕ → Option TV) (re im : TV) (t f : ℕ)
    (hre : inp 1 t = some re) (him : inp 2 t = some im) (hf : 4 ≤ f) :
    riToC.eval inp f t .c 1 =
      some ⟨{ w := re.ty.w + im.ty.w }, re.bits * 2 ^ im.ty.w + im.bits⟩ := by
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 4 := ⟨f - 4, by omega⟩
  have hRe : riToC.eval inp (g + 2) t .forceRe 1 = some ⟨{ w := re.ty.w }, re.bits⟩ := by
    rw [reinterpret_eval riToC inp .forceRe .re .unsigned 0
      (by simp [riToC, Netlist.prim]) (by simp [riToC, Netlist.driver])]
    rw [riToC.eval_inport inp (sp := 1) (n := 1) (by simp [riToC, Netlist.prim]), hre]
    rfl
  have hIm : riToC.eval inp (g + 2) t .forceIm 1 = some ⟨{ w := im.ty.w }, im.bits⟩ := by
    rw [reinterpret_eval riToC inp .forceIm .im .unsigned 0
      (by simp [riToC, Netlist.prim]) (by simp [riToC, Netlist.driver])]
    rw [riToC.eval_inport inp (sp := 1) (n := 2) (by simp [riToC, Netlist.prim]), him]
    rfl
  rw [riToC.eval_outport inp (q := 1) (sp := 1) (n := 1) (s := .concat)
    (by simp [riToC, Netlist.prim]) (by simp [riToC, Netlist.driver])]
  rw [riToC.eval_binary0 inp (q₁ := 1) (q₂ := 1) (sp := 1) (p := .concat 2) (s₁ := .forceRe) (s₂ := .forceIm)
    (by simp [riToC, Netlist.prim]) (by simp [riToC, Netlist.driver])
    (by simp [riToC, Netlist.driver]) rfl rfl rfl rfl (by intro n h; cases h), hRe, hIm]
  simp [Prim.evalComb, Prim.concatOk]

/-- `c_to_ri` reads the most significant `n` bits as the signed real component. -/
theorem cToRi_eval_re (n bp : ℕ) (inp : ℕ → ℕ → Option TV) (x t f : ℕ)
    (hx : inp 1 t = some ⟨{ w := 2 * n }, x⟩) (hf : 4 ≤ f) :
    (cToRi n bp).eval inp f t .re 1 =
      some ⟨{ w := n, arith := .signed, bp := bp }, x / 2 ^ n % 2 ^ n⟩ := by
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 4 := ⟨f - 4, by omega⟩
  have hn : n ≤ 2 * n := by omega
  have ht : 2 * n - n = n := by omega
  rw [(cToRi n bp).eval_outport inp (q := 1) (sp := 1) (n := 1) (s := .forceRe)
    (by simp [cToRi, Netlist.prim]) (by simp [cToRi, Netlist.driver])]
  rw [reinterpret_eval (cToRi n bp) inp .forceRe .sliceRe .signed bp
    (by simp [cToRi, Netlist.prim]) (by simp [cToRi, Netlist.driver])]
  rw [(cToRi n bp).eval_unary0 inp (q := 1) (sp := 1) (p := .sliceU n 0 false) (s := .c)
    (by simp [cToRi, Netlist.prim]) (by simp [cToRi, Netlist.driver])
    rfl rfl rfl rfl (by intro k h; cases h)]
  rw [(cToRi n bp).eval_inport inp (sp := 1) (n := 1) (by simp [cToRi, Netlist.prim]), hx]
  simp [Prim.evalComb, Prim.sliceTy, hn, ht]

/-- `c_to_ri` reads the least significant `n` bits as the signed imaginary component. -/
theorem cToRi_eval_im (n bp : ℕ) (inp : ℕ → ℕ → Option TV) (x t f : ℕ)
    (hx : inp 1 t = some ⟨{ w := 2 * n }, x⟩) (hf : 4 ≤ f) :
    (cToRi n bp).eval inp f t .im 1 =
      some ⟨{ w := n, arith := .signed, bp := bp }, x % 2 ^ n⟩ := by
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 4 := ⟨f - 4, by omega⟩
  have hn : n ≤ 2 * n := by omega
  rw [(cToRi n bp).eval_outport inp (q := 1) (sp := 1) (n := 2) (s := .forceIm)
    (by simp [cToRi, Netlist.prim]) (by simp [cToRi, Netlist.driver])]
  rw [reinterpret_eval (cToRi n bp) inp .forceIm .sliceIm .signed bp
    (by simp [cToRi, Netlist.prim]) (by simp [cToRi, Netlist.driver])]
  rw [(cToRi n bp).eval_unary0 inp (q := 1) (sp := 1) (p := .sliceL n 0 false) (s := .c)
    (by simp [cToRi, Netlist.prim]) (by simp [cToRi, Netlist.driver])
    rfl rfl rfl rfl (by intro k h; cases h)]
  rw [(cToRi n bp).eval_inport inp (sp := 1) (n := 1) (by simp [cToRi, Netlist.prim]), hx]
  simp [Prim.evalComb, Prim.sliceTy, hn]

/-- Packing two signed components and unpacking the resulting stream recovers both
typed inputs in the same cycle. The width bounds rule out bits leaking between fields. -/
theorem complex_bus_roundTrip (n bp : ℕ) (inp : ℕ → ℕ → Option TV)
    (re im : ℕ → ℕ)
    (hre : ∀ t, inp 1 t = some ⟨{ w := n, arith := .signed, bp := bp }, re t⟩)
    (him : ∀ t, inp 2 t = some ⟨{ w := n, arith := .signed, bp := bp }, im t⟩)
    (hr : ∀ t, re t < 2 ^ n) (hi : ∀ t, im t < 2 ^ n)
    (f : ℕ) (hf : 4 ≤ f) (t : ℕ) :
    let packed := fun (_ : ℕ) t => riToC.eval inp f t .c 1
    (cToRi n bp).eval packed f t .re 1 = inp 1 t ∧
    (cToRi n bp).eval packed f t .im 1 = inp 2 t := by
  intro packed
  have hp : packed 1 t = some ⟨{ w := 2 * n }, re t * 2 ^ n + im t⟩ := by
    dsimp [packed]
    simpa [two_mul] using riToC_eval inp _ _ t f (hre t) (him t) hf
  constructor
  · rw [cToRi_eval_re n bp packed _ t f hp hf, hre t]
    congr 2
    rw [Nat.add_comm (re t * 2 ^ n), Nat.add_mul_div_right _ _ (by positivity),
      Nat.div_eq_of_lt (hi t), Nat.zero_add,
      Nat.mod_eq_of_lt (hr t)]
  · rw [cToRi_eval_im n bp packed _ t f hp hf, him t]
    congr 2
    simp [Nat.add_mod, Nat.mod_eq_of_lt (hi t)]

end Casper.Blocks
