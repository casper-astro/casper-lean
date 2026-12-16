/- Complex synchronous bus_delay preserves each packed real/imaginary pair. -/
import CasperLean.Blocks.BusDelayProofs

namespace Casper.Blocks
open Casper.HW

def busDelayComplexParams (ws : List ℕ) (L : ℕ) (m r : Bool) : BusDelayP :=
  {busDelaySyncParams ws L m r with cmplx := true}

def busDelayComplexWidths (ws : List ℕ) : List ℕ := ws.map (2 * ·)

/-- A complex field is exactly one synchronous delay of twice its component width. -/
theorem busDelayComplex_eq_real (ws : List ℕ) (L : ℕ) (m r : Bool) :
    busDelay (busDelayComplexParams ws L m r) =
      busDelay (busDelaySyncParams (busDelayComplexWidths ws) L m r) := by
  simp [busDelay,busDelayComplexParams,busDelaySyncParams,busDelayComplexWidths,
    ← List.map_eq_flatMap,List.map_map,Function.comp_def]

theorem busDelayComplex_generate (ws : List ℕ) (L : ℕ) (m r : Bool) :
    busDelay (busDelayComplexParams ws L m r) =
      .ok (busDelaySyncDrawing (busDelayComplexWidths ws) L m r) := by
  rw [busDelayComplex_eq_real,busDelaySync_generate]

private theorem bdc_valid (ws : List ℕ) (hw : ∀ w ∈ ws, 0 < w) :
    ∀ w ∈ busDelayComplexWidths ws, 0 < w := by
  intro w h
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  have := hw v hv
  omega

/-- Actual generated complex synchronous data: zero startup and the exact
declared-width packed input delayed by `L` cycles. -/
theorem busDelayComplex_eval (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hn : 0 < ws.length) (hw : ∀ w ∈ ws, 0 < w)
    (inp : ℕ → ℕ → Option TV) (x : ℕ → TV)
    (hxw : ∀ t, (x t).ty.w = (busDelayComplexWidths ws).sum)
    (hx : ∀ t, inp 1 t = some (x t)) (f : ℕ) (hf : 5 ≤ f)
    (nl : Netlist BusDelayV) (hg : busDelay (busDelayComplexParams ws L m r) = .ok nl) (t : ℕ) :
    nl.eval inp f t .dout 1 = some ⟨{w := (busDelayComplexWidths ws).sum},
      delayed L 0 (fun s => (x s).bits % 2 ^ (busDelayComplexWidths ws).sum) t⟩ := by
  rw [busDelayComplex_eq_real] at hg
  exact busDelaySync_eval _ L m r (by simpa [busDelayComplexWidths] using hn)
    (bdc_valid ws hw) inp x hxw hx f hf nl hg t

theorem busDelayComplex_correct (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hn : 0 < ws.length) (hw : ∀ w ∈ ws, 0 < w)
    (inp : ℕ → ℕ → Option TV) (x : ℕ → TV)
    (hxw : ∀ t, (x t).ty.w = (busDelayComplexWidths ws).sum)
    (hx : ∀ t, inp 1 t = some (x t)) (f : ℕ) (hf : 5 ≤ f) :
    ∃ nl, busDelay (busDelayComplexParams ws L m r) = .ok nl ∧ ∀ t,
      nl.eval inp f t .dout 1 = some ⟨{w := (busDelayComplexWidths ws).sum},
        delayed L 0 (fun s => (x s).bits % 2 ^ (busDelayComplexWidths ws).sum) t⟩ := by
  refine ⟨busDelaySyncDrawing (busDelayComplexWidths ws) L m r,
    busDelayComplex_generate ws L m r,?_⟩
  exact fun t => busDelayComplex_eval ws L m r hn hw inp x hxw hx f hf _
    (busDelayComplex_generate ws L m r) t

theorem busDelayComplex_eval_misc (ws : List ℕ) (L : ℕ) (r : Bool)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ t, inp 2 t = some ⟨ty,x t⟩) (f : ℕ) (hf : 3 ≤ f)
    (nl : Netlist BusDelayV) (hg : busDelay (busDelayComplexParams ws L true r) = .ok nl) (t : ℕ) :
    nl.eval inp f t .misco 1 = some ⟨ty,delayed L 0 x t⟩ := by
  rw [busDelayComplex_eq_real] at hg
  exact busDelaySync_eval_misc _ L r inp ty x hx f hf nl hg t

end Casper.Blocks
