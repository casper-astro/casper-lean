/- Complex bus_mux selects each packed real/imaginary pair as one field. -/
import CasperLean.Blocks.BusMuxProofs

namespace Casper.Blocks
open Casper.HW

def busMuxComplexParams (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool) : BusMuxP :=
  {busMuxParams n ws L m with cmplx := true}

def busMuxComplexWidths (ws : List ℕ) : List ℕ := ws.map (2 * ·)

/-- Complex mode doubles each field width while preserving the selector layout. -/
theorem busMux_complex_eq_real (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool) :
    busMux (busMuxComplexParams n ws L m) =
      busMux (busMuxParams n (busMuxComplexWidths ws) L m) := by
  simp [busMux,busMuxComplexParams,busMuxParams,busMuxComplexWidths,
    ← List.map_eq_flatMap,List.map_map,Function.comp_def]

theorem busMux_complex_generate (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool) (hn : 2 ≤ n) :
    busMux (busMuxComplexParams n ws L m) =
      .ok (busMuxDrawing n (busMuxComplexWidths ws) L m) := by
  rw [busMux_complex_eq_real,busMux_multi_eq n _ L m hn]

private theorem bmc_valid (ws : List ℕ) (hw : ∀ w ∈ ws, 0 < w) :
    ∀ w ∈ busMuxComplexWidths ws, 0 < w := by
  intro w h
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  have := hw v hv
  omega

/-- Select a whole packed complex sample independently in every lane. Both
components share a selector and the same requested delay. -/
theorem busMux_complex_eval (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool)
    (hn : 2 ≤ n) (hN : 0 < ws.length) (hw : ∀ w ∈ ws, 0 < w)
    (inp : ℕ → ℕ → Option TV) (sel : ℕ → TV) (xs : ℕ → ℕ → TV)
    (hsw : ∀ t, (sel t).ty.w = ws.length * clog2 n)
    (hs : ∀ t, inp 1 t = some (sel t))
    (hxw : ∀ k < n, ∀ t, (xs k t).ty.w = (busMuxComplexWidths ws).sum)
    (hx : ∀ k < n, ∀ t, inp (k+2) t = some (xs k t))
    (hselect : ∀ t q, q < ws.length → busMuxSelection n ws (sel t) q < n)
    (f : ℕ) (hf : 5 ≤ f) (nl : Netlist BM)
    (hg : busMux (busMuxComplexParams n ws L m) = .ok nl) (t : ℕ) :
    nl.eval inp f t .out 1 = some (busMuxOutput n (busMuxComplexWidths ws) L sel xs t) := by
  rw [busMux_complex_eq_real] at hg
  apply busMux_multi_eval n _ L m hn (by simpa [busMuxComplexWidths] using hN)
    (bmc_valid ws hw) inp sel xs ?_ hs hxw hx ?_ f hf nl hg t
  · simpa [busMuxComplexWidths] using hsw
  · simpa [busMuxSelection,busMuxComplexWidths] using hselect

theorem busMux_complex_correct (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool)
    (hn : 2 ≤ n) (hN : 0 < ws.length) (hw : ∀ w ∈ ws, 0 < w)
    (inp : ℕ → ℕ → Option TV) (sel : ℕ → TV) (xs : ℕ → ℕ → TV)
    (hsw : ∀ t, (sel t).ty.w = ws.length * clog2 n)
    (hs : ∀ t, inp 1 t = some (sel t))
    (hxw : ∀ k < n, ∀ t, (xs k t).ty.w = (busMuxComplexWidths ws).sum)
    (hx : ∀ k < n, ∀ t, inp (k+2) t = some (xs k t))
    (hselect : ∀ t q, q < ws.length → busMuxSelection n ws (sel t) q < n)
    (f : ℕ) (hf : 5 ≤ f) :
    ∃ nl, busMux (busMuxComplexParams n ws L m) = .ok nl ∧ ∀ t,
      nl.eval inp f t .out 1 = some (busMuxOutput n (busMuxComplexWidths ws) L sel xs t) := by
  refine ⟨busMuxDrawing n (busMuxComplexWidths ws) L m,busMux_complex_generate n ws L m hn,?_⟩
  exact fun t => busMux_complex_eval n ws L m hn hN hw inp sel xs hsw hs hxw hx hselect f hf
    _ (busMux_complex_generate n ws L m hn) t

theorem busMux_complex_eval_misc (n : ℕ) (ws : List ℕ) (L : ℕ) (hn : 2 ≤ n)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ t, inp (n+2) t = some ⟨ty,x t⟩) (f : ℕ) (hf : 3 ≤ f)
    (nl : Netlist BM) (hg : busMux (busMuxComplexParams n ws L true) = .ok nl) (t : ℕ) :
    nl.eval inp f t .misco 1 = some ⟨ty,delayed L 0 x t⟩ := by
  rw [busMux_complex_eq_real] at hg
  exact busMux_multi_eval_misc n _ L hn inp ty x hx f hf nl hg t

end Casper.Blocks
