/- Each packed complex field shares one enable-controlled pipeline. -/
import CasperLean.Blocks.BusDelayEnabledProofs
import CasperLean.Blocks.BusDelayEnabledStartupProofs
import CasperLean.Blocks.BusDelayComplexProofs

namespace Casper.Blocks
open Casper.HW

def busDelayEnabledComplexParams (ws : List ℕ) (L : ℕ) (m r : Bool) : BusDelayP :=
  {busDelayEnabledParams ws L m r with cmplx := true}

/-- Complex mode doubles component widths and keeps one enable per complex pair. -/
theorem busDelayEnabledComplex_eq_real (ws : List ℕ) (L : ℕ) (m r : Bool) :
    busDelay (busDelayEnabledComplexParams ws L m r) =
      busDelay (busDelayEnabledParams (busDelayComplexWidths ws) L m r) := by
  simp [busDelay,busDelayEnabledComplexParams,busDelayEnabledParams,busDelayComplexWidths,
    ← List.map_eq_flatMap,List.map_map,Function.comp_def]

theorem busDelayEnabledComplex_generate (ws : List ℕ) (L : ℕ) (m r : Bool) (hL : 0 < L) :
    busDelay (busDelayEnabledComplexParams ws L m r) =
      .ok (busDelayEnabledDrawing (busDelayComplexWidths ws) L m r) := by
  rw [busDelayEnabledComplex_eq_real,busDelayEnabled_generate _ _ _ _ hL]

private theorem bdec_valid (ws : List ℕ) (hw : ∀ w ∈ ws, 0 < w) :
    ∀ w ∈ busDelayComplexWidths ws, 0 < w := by
  intro w h
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  have := hw v hv
  omega

private theorem bdec_enable (ws : List ℕ) (e : ℕ → TV) (q : ℕ) :
    busDelayEnabledEnable (busDelayComplexWidths ws) e q = busDelayEnabledEnable ws e q := by
  funext t
  simp [busDelayEnabledEnable,busDelayComplexWidths]

/-- All-cycle packed result for actual generated complex enabled bus delays. -/
theorem busDelayEnabledComplex_eval (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hn : 0 < ws.length) (hw : ∀ w ∈ ws, 0 < w) (hL : 0 < L)
    (inp : ℕ → ℕ → Option TV) (x e : ℕ → TV)
    (hxw : ∀ t, (x t).ty.w = (busDelayComplexWidths ws).sum)
    (hew : ∀ t, (e t).ty.w = ws.length)
    (hx : ∀ t, inp 1 t = some (x t)) (he : ∀ t, inp 2 t = some (e t))
    (f : ℕ) (hf : 5 ≤ f) (nl : Netlist BusDelayV)
    (hg : busDelay (busDelayEnabledComplexParams ws L m r) = .ok nl) (t : ℕ) :
    nl.eval inp f t .dout 1 =
      some (busDelayEnabledOutput (busDelayComplexWidths ws) L x e t) := by
  rw [busDelayEnabledComplex_eq_real] at hg
  exact busDelayEnabled_eval _ L m r (by simpa [busDelayComplexWidths] using hn)
    (bdec_valid ws hw) hL inp x e hxw (by simpa [busDelayComplexWidths] using hew)
    hx he f hf nl hg t

theorem busDelayEnabledComplex_correct (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hn : 0 < ws.length) (hw : ∀ w ∈ ws, 0 < w) (hL : 0 < L)
    (inp : ℕ → ℕ → Option TV) (x e : ℕ → TV)
    (hxw : ∀ t, (x t).ty.w = (busDelayComplexWidths ws).sum)
    (hew : ∀ t, (e t).ty.w = ws.length)
    (hx : ∀ t, inp 1 t = some (x t)) (he : ∀ t, inp 2 t = some (e t))
    (f : ℕ) (hf : 5 ≤ f) :
    ∃ nl, busDelay (busDelayEnabledComplexParams ws L m r) = .ok nl ∧ ∀ t,
      nl.eval inp f t .dout 1 =
        some (busDelayEnabledOutput (busDelayComplexWidths ws) L x e t) := by
  refine ⟨busDelayEnabledDrawing (busDelayComplexWidths ws) L m r,
    busDelayEnabledComplex_generate ws L m r hL,?_⟩
  exact fun t => busDelayEnabledComplex_eval ws L m r hn hw hL inp x e hxw hew hx he f hf _
    (busDelayEnabledComplex_generate ws L m r hL) t

/-- Real and imaginary components share the same enable history, as one field. -/
theorem busDelayEnabledComplex_eval_field (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hn : 0 < ws.length) (hw : ∀ w ∈ ws, 0 < w) (hL : 0 < L)
    (inp : ℕ → ℕ → Option TV) (x e : ℕ → TV)
    (hxw : ∀ t, (x t).ty.w = (busDelayComplexWidths ws).sum)
    (hew : ∀ t, (e t).ty.w = ws.length)
    (hx : ∀ t, inp 1 t = some (x t)) (he : ∀ t, inp 2 t = some (e t))
    (f : ℕ) (hf : 5 ≤ f) (nl : Netlist BusDelayV)
    (hg : busDelay (busDelayEnabledComplexParams ws L m r) = .ok nl)
    (t q : ℕ) (hq : q < ws.length) :
    (nl.eval inp f t .dout 1).map (fun v => field (busDelayComplexWidths ws) v.bits q) =
      some (enabledPipeline L (fun s => field (busDelayComplexWidths ws) (x s).bits q)
        (busDelayEnabledEnable ws e q) t) := by
  rw [busDelayEnabledComplex_eval ws L m r hn hw hL inp x e hxw hew hx he f hf nl hg t]
  simp only [Option.map_some,busDelayEnabledOutput_field (busDelayComplexWidths ws) L x e t q
    (by simpa [busDelayComplexWidths] using hq)]
  rw [bdec_enable]

/-- A disabled complex lane holds both components together. -/
theorem busDelayEnabledComplex_eval_hold (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hn : 0 < ws.length) (hw : ∀ w ∈ ws, 0 < w) (hL : 0 < L)
    (inp : ℕ → ℕ → Option TV) (x e : ℕ → TV)
    (hxw : ∀ t, (x t).ty.w = (busDelayComplexWidths ws).sum)
    (hew : ∀ t, (e t).ty.w = ws.length)
    (hx : ∀ t, inp 1 t = some (x t)) (he : ∀ t, inp 2 t = some (e t))
    (f : ℕ) (hf : 5 ≤ f) (nl : Netlist BusDelayV)
    (hg : busDelay (busDelayEnabledComplexParams ws L m r) = .ok nl)
    (t q : ℕ) (hq : q < ws.length) (heq : busDelayEnabledEnable ws e q t = false) :
    (nl.eval inp f (t+1) .dout 1).map (fun v => field (busDelayComplexWidths ws) v.bits q) =
      (nl.eval inp f t .dout 1).map (fun v => field (busDelayComplexWidths ws) v.bits q) := by
  rw [busDelayEnabledComplex_eval_field ws L m r hn hw hL inp x e hxw hew hx he f hf nl hg (t+1) q hq,
    busDelayEnabledComplex_eval_field ws L m r hn hw hL inp x e hxw hew hx he f hf nl hg t q hq,
    enabledPipeline_hold L _ _ hL t heq]

/-- The complex block's misc channel is a clock delay, independent of all enables. -/
theorem busDelayEnabledComplex_eval_misc (ws : List ℕ) (L : ℕ) (r : Bool) (hL : 0 < L)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ t, inp 3 t = some ⟨ty,x t⟩) (f : ℕ) (hf : 3 ≤ f)
    (nl : Netlist BusDelayV) (hg : busDelay (busDelayEnabledComplexParams ws L true r) = .ok nl) (t : ℕ) :
    nl.eval inp f t .misco 1 = some ⟨ty,delayed L 0 x t⟩ := by
  rw [busDelayEnabledComplex_eq_real] at hg
  exact busDelayEnabled_eval_misc _ L r hL inp ty x hx f hf nl hg t

/-- The packed output is zero while every complex lane has accepted fewer than
`L` enabled transitions. Each lane has its own enable count. -/
theorem busDelayEnabledComplex_eval_startup_count (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hn : 0 < ws.length) (hw : ∀ w ∈ ws, 0 < w) (hL : 0 < L)
    (inp : ℕ → ℕ → Option TV) (x e : ℕ → TV)
    (hxw : ∀ t, (x t).ty.w = (busDelayComplexWidths ws).sum)
    (hew : ∀ t, (e t).ty.w = ws.length)
    (hx : ∀ t, inp 1 t = some (x t)) (he : ∀ t, inp 2 t = some (e t))
    (f : ℕ) (hf : 5 ≤ f) (nl : Netlist BusDelayV)
    (hg : busDelay (busDelayEnabledComplexParams ws L m r) = .ok nl)
    (t : ℕ) (hcount : ∀ q < ws.length, enabledCount (busDelayEnabledEnable ws e q) t < L) :
    nl.eval inp f t .dout 1 = some ⟨{w := (busDelayComplexWidths ws).sum},0⟩ := by
  rw [busDelayEnabledComplex_eq_real] at hg
  apply busDelayEnabled_eval_startup_count _ L m r (by simpa [busDelayComplexWidths] using hn)
    (bdec_valid ws hw) hL inp x e hxw (by simpa [busDelayComplexWidths] using hew)
    hx he f hf nl hg t
  intro q hq
  rw [bdec_enable]
  exact hcount q (by simpa [busDelayComplexWidths] using hq)

end Casper.Blocks
