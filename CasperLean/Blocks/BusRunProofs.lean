import CasperLean.Blocks.BusProofs

namespace Casper.Blocks
open Casper.HW

private def streamPrefix (T : ℕ) (f : ℕ → Option TV) : Array (Option TV) :=
  (List.range (T + 1)).toArray.map f

private def unaryPrefix (T : ℕ) (p : Prim) (xs : Array (Option TV)) : Array (Option TV) :=
  streamPrefix T fun t => do p.evalComb (← [xs[t]?.getD none].mapM id)

private def binaryPrefix (T : ℕ) (p : Prim) (xs ys : Array (Option TV)) : Array (Option TV) :=
  streamPrefix T fun t => do p.evalComb (← [xs[t]?.getD none, ys[t]?.getD none].mapM id)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem riToC_run_shape (T : ℕ) (ins : Array (Array (Option TV))) :
    riToC.run ins T =
      #[binaryPrefix T (.concat 2)
        (unaryPrefix T (.reinterpret .unsigned 0) (streamPrefix T fun t => (ins[0]?.bind (·[t]?)).getD none))
        (unaryPrefix T (.reinterpret .unsigned 0) (streamPrefix T fun t => (ins[1]?.bind (·[t]?)).getD none))] := by
  have hf : ∀ (i : ℕ) (h : i < 6), [false, false, false, false, false, false][i] = false := by
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  simp [hf, Netlist.run, riToC, Netlist.driver, Prim.arity, Prim.outPorts,
    Prim.stateful, Prim.latency, List.range_succ, List.findIdx?_cons,
    Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, streamPrefix, unaryPrefix, binaryPrefix]

/-- The optimized runner packs the actual `ri_to_c` drawing correctly for every
horizon and observed cycle. Only the two values at that cycle need to be present. -/
theorem riToC_run_value (T t : ℕ) (ins : Array (Array (Option TV))) (re im : TV)
    (ht : t ≤ T)
    (hre : (ins[0]?.bind (·[t]?)).getD none = some re)
    (him : (ins[1]?.bind (·[t]?)).getD none = some im) :
    ((riToC.run ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{ w := re.ty.w + im.ty.w }, re.bits * 2 ^ im.ty.w + im.bits⟩ := by
  rw [riToC_run_shape]
  simp [binaryPrefix, unaryPrefix, streamPrefix, show t < T + 1 by omega,
    hre, him, Prim.evalComb, Prim.concatOk]

/-- The existing optimized runner agrees with the recursive reference evaluator
on the real `ri_to_c` netlist, at every cycle with both inputs present. -/
theorem riToC_run_eq_eval (T t f : ℕ) (ins : Array (Array (Option TV))) (re im : TV)
    (ht : t ≤ T) (hf : 4 ≤ f)
    (hre : (ins[0]?.bind (·[t]?)).getD none = some re)
    (him : (ins[1]?.bind (·[t]?)).getD none = some im) :
    ((riToC.run ins T)[0]?.bind (·[t]?)).getD none =
      riToC.eval (fun port s => (ins[port - 1]?.bind (·[s]?)).getD none) f t .c 1 := by
  rw [riToC_run_value T t ins re im ht hre him]
  exact (riToC_eval _ re im t f hre him hf).symm

/-- Packing correctness through the public simulation interface `Netlist.out`. -/
theorem riToC_out_value (inp : ℕ → ℕ → Option TV) (re im : TV) (t fuel : ℕ)
    (hre : inp 1 t = some re) (him : inp 2 t = some im) :
    riToC.out inp fuel 1 t =
      some ⟨{ w := re.ty.w + im.ty.w }, re.bits * 2 ^ im.ty.w + im.bits⟩ := by
  unfold Netlist.out
  dsimp only
  apply riToC_run_value t t _ re im (Nat.le_refl t)
  · simpa [riToC] using hre
  · simpa [riToC] using him

/-- The public optimized output and reference evaluator agree for `ri_to_c`. -/
theorem riToC_out_eq_eval (inp : ℕ → ℕ → Option TV) (re im : TV) (t fuel f : ℕ)
    (hre : inp 1 t = some re) (him : inp 2 t = some im) (hf : 4 ≤ f) :
    riToC.out inp fuel 1 t = riToC.eval inp f t .c 1 := by
  rw [riToC_out_value inp re im t fuel hre him, riToC_eval inp re im t f hre him hf]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem cToRi_run_shape (n bp T : ℕ) (ins : Array (Array (Option TV))) :
    (cToRi n bp).run ins T =
      #[unaryPrefix T (.reinterpret .signed bp)
          (unaryPrefix T (.sliceU n 0 false)
            (streamPrefix T fun t => (ins[0]?.bind (·[t]?)).getD none)),
        unaryPrefix T (.reinterpret .signed bp)
          (unaryPrefix T (.sliceL n 0 false)
            (streamPrefix T fun t => (ins[0]?.bind (·[t]?)).getD none))] := by
  have hf : ∀ (i : ℕ) (h : i < 7), [false, false, false, false, false, false, false][i] = false := by
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  simp (maxSteps := 1000000) [hf, Netlist.run, cToRi, Netlist.driver, Prim.arity, Prim.outPorts,
    Prim.stateful, Prim.latency, List.range_succ, List.findIdx?_cons,
    Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, streamPrefix, unaryPrefix]

private theorem cToRi_eval_re_rule (n bp f t : ℕ) (inp : ℕ → ℕ → Option TV) :
    (cToRi n bp).eval inp (f + 4) t .re 1 =
      ((inp 1 t).bind fun x => ((Prim.sliceU n 0 false).evalComb [x]).bind fun y =>
        (Prim.reinterpret .signed bp).evalComb [y]) := by
  rw [(cToRi n bp).eval_outport inp (q := 1) (sp := 1) (n := 1) (s := .forceRe)
    (by simp [cToRi, Netlist.prim]) (by simp [cToRi, Netlist.driver])]
  rw [(cToRi n bp).eval_unary0 inp (q := 1) (sp := 1)
    (p := .reinterpret .signed bp) (s := .sliceRe)
    (by simp [cToRi, Netlist.prim]) (by simp [cToRi, Netlist.driver])
    rfl rfl rfl rfl (by intro k h; cases h)]
  rw [(cToRi n bp).eval_unary0 inp (q := 1) (sp := 1) (p := .sliceU n 0 false) (s := .c)
    (by simp [cToRi, Netlist.prim]) (by simp [cToRi, Netlist.driver])
    rfl rfl rfl rfl (by intro k h; cases h)]
  rw [(cToRi n bp).eval_inport inp (sp := 1) (n := 1) (by simp [cToRi, Netlist.prim])]
  exact Option.bind_assoc _ _ _

private theorem cToRi_eval_im_rule (n bp f t : ℕ) (inp : ℕ → ℕ → Option TV) :
    (cToRi n bp).eval inp (f + 4) t .im 1 =
      ((inp 1 t).bind fun x => ((Prim.sliceL n 0 false).evalComb [x]).bind fun y =>
        (Prim.reinterpret .signed bp).evalComb [y]) := by
  rw [(cToRi n bp).eval_outport inp (q := 1) (sp := 1) (n := 2) (s := .forceIm)
    (by simp [cToRi, Netlist.prim]) (by simp [cToRi, Netlist.driver])]
  rw [(cToRi n bp).eval_unary0 inp (q := 1) (sp := 1)
    (p := .reinterpret .signed bp) (s := .sliceIm)
    (by simp [cToRi, Netlist.prim]) (by simp [cToRi, Netlist.driver])
    rfl rfl rfl rfl (by intro k h; cases h)]
  rw [(cToRi n bp).eval_unary0 inp (q := 1) (sp := 1) (p := .sliceL n 0 false) (s := .c)
    (by simp [cToRi, Netlist.prim]) (by simp [cToRi, Netlist.driver])
    rfl rfl rfl rfl (by intro k h; cases h)]
  rw [(cToRi n bp).eval_inport inp (sp := 1) (n := 1) (by simp [cToRi, Netlist.prim])]
  exact Option.bind_assoc _ _ _

/-- Generic runner/reference correspondence for the real output of `c_to_ri`,
preserving missing inputs and primitive errors for arbitrary widths and types. -/
theorem cToRi_run_eq_eval_re (n bp T t f : ℕ) (ins : Array (Array (Option TV)))
    (ht : t ≤ T) :
    (((cToRi n bp).run ins T)[0]?.bind (·[t]?)).getD none =
      (cToRi n bp).eval (fun port s => (ins[port - 1]?.bind (·[s]?)).getD none)
        (f + 4) t .re 1 := by
  rw [cToRi_run_shape, cToRi_eval_re_rule]
  simp [unaryPrefix, streamPrefix, show t < T + 1 by omega, Option.bind_assoc]

/-- Generic runner/reference correspondence for the imaginary output of `c_to_ri`. -/
theorem cToRi_run_eq_eval_im (n bp T t f : ℕ) (ins : Array (Array (Option TV)))
    (ht : t ≤ T) :
    (((cToRi n bp).run ins T)[1]?.bind (·[t]?)).getD none =
      (cToRi n bp).eval (fun port s => (ins[port - 1]?.bind (·[s]?)).getD none)
        (f + 4) t .im 1 := by
  rw [cToRi_run_shape, cToRi_eval_im_rule]
  simp [unaryPrefix, streamPrefix, show t < T + 1 by omega, Option.bind_assoc]

/-- Public simulation output/reference equality for arbitrary input streams. -/
theorem cToRi_out_eq_eval_re (n bp fuel f t : ℕ) (inp : ℕ → ℕ → Option TV) :
    (cToRi n bp).out inp fuel 1 t = (cToRi n bp).eval inp (f + 4) t .re 1 := by
  unfold Netlist.out
  dsimp only
  rw [cToRi_run_shape, cToRi_eval_re_rule]
  simp [cToRi, unaryPrefix, streamPrefix, Option.bind_assoc]

/-- Public simulation output/reference equality for arbitrary input streams. -/
theorem cToRi_out_eq_eval_im (n bp fuel f t : ℕ) (inp : ℕ → ℕ → Option TV) :
    (cToRi n bp).out inp fuel 2 t = (cToRi n bp).eval inp (f + 4) t .im 1 := by
  unfold Netlist.out
  dsimp only
  rw [cToRi_run_shape, cToRi_eval_im_rule]
  simp [cToRi, unaryPrefix, streamPrefix, Option.bind_assoc]

/-- Packing and unpacking through the existing optimized public simulation
interfaces recovers both typed inputs in the same cycle. -/
theorem complex_bus_out_roundTrip (n bp : ℕ) (inp : ℕ → ℕ → Option TV)
    (re im : ℕ → ℕ)
    (hre : ∀ t, inp 1 t = some ⟨{ w := n, arith := .signed, bp := bp }, re t⟩)
    (him : ∀ t, inp 2 t = some ⟨{ w := n, arith := .signed, bp := bp }, im t⟩)
    (hr : ∀ t, re t < 2 ^ n) (hi : ∀ t, im t < 2 ^ n)
    (packFuel unpackFuel t : ℕ) :
    let packed := fun (_ : ℕ) t => riToC.out inp packFuel 1 t
    (cToRi n bp).out packed unpackFuel 1 t = inp 1 t ∧
    (cToRi n bp).out packed unpackFuel 2 t = inp 2 t := by
  dsimp only
  rw [cToRi_out_eq_eval_re n bp unpackFuel 0, cToRi_out_eq_eval_im n bp unpackFuel 0]
  have hp : (fun (_ : ℕ) s => riToC.out inp packFuel 1 s) =
      (fun (_ : ℕ) s => riToC.eval inp 4 s .c 1) := by
    funext p s
    exact riToC_out_eq_eval inp _ _ s packFuel 4 (hre s) (him s) (by omega)
  rw [hp]
  exact complex_bus_roundTrip n bp inp re im hre him hr hi 4 (by omega) t

end Casper.Blocks
