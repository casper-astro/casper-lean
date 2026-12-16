/- Physical output and complex-parameter transport for the actual multiple-input mux. -/
import CasperLean.Blocks.BusMuxMultiRunValue

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

theorem busMuxMultiOutInputs_sample (n : ℕ) (m : Bool) (inp : ℕ → ℕ → Option TV)
    (T k t : ℕ) (hk : k<n+1+bmmExtra m) (ht : t≤T) :
    ((busMuxMultiOutInputs n m inp T)[k]?.bind (·[t]?)).getD none = inp (k+1) t := by
  simp [busMuxMultiOutInputs,hk,show t<T+1 by omega]

/-- Physical generated output with only a finite prefix of selector/data hypotheses. -/
theorem busMux_multi_out_value (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool)
    (hn : 2≤n) (hN : 0<ws.length) (hw : ∀ w ∈ ws, 0<w)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) (sel : ℕ → TV) (xs : ℕ → ℕ → TV)
    (hsw : ∀ s ≤ t, (sel s).ty.w = ws.length * clog2 n)
    (hs : ∀ s ≤ t, inp 1 s = some (sel s))
    (hxw : ∀ k<n, ∀ s ≤ t, (xs k s).ty.w = ws.sum)
    (hx : ∀ k<n, ∀ s ≤ t, inp (k+2) s = some (xs k s))
    (hselect : ∀ s ≤ t, ∀ q<ws.length, busMuxSelection n ws (sel s) q < n)
    (nl : Netlist BM) (hg : busMux (busMuxParams n ws L m) = .ok nl) :
    nl.out inp fuel 1 t = some (busMuxOutput n ws L sel xs t) := by
  rw [busMux_multi_eq n ws L m hn] at hg
  cases Except.ok.inj hg
  rw [busMuxDrawing_out]
  have hp := busMuxMultiRunPack_value n ws L hn hN hw (busMuxMultiOutInputs n m inp t)
    t sel xs hsw (by
      intro s hsT
      rw [busMuxMultiOutInputs_sample n m inp t 0 s (by omega) hsT]
      exact hs s hsT) hxw (by
      intro k hk s hsT
      rw [busMuxMultiOutInputs_sample n m inp t (k+1) s (by omega) hsT]
      exact hx k hk s hsT) hselect t (Nat.le_refl t)
  cases m <;> simpa [busMuxMultiRunStreams] using hp

/-- Physical misc output is independent of all data/selector assumptions. -/
theorem busMux_multi_out_misc (n : ℕ) (ws : List ℕ) (L : ℕ) (hn : 2≤n)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s ≤ t, inp (n+2) s = some ⟨ty,x s⟩)
    (nl : Netlist BM) (hg : busMux (busMuxParams n ws L true) = .ok nl) :
    nl.out inp fuel 2 t = some ⟨ty,delayed L 0 x t⟩ := by
  rw [busMux_multi_eq n ws L true hn] at hg
  cases Except.ok.inj hg
  rw [busMuxDrawing_out]
  have hp := busMux_multi_sem_misc n ws L hn (busMuxMultiOutInputs n true inp t)
    fuel t t ty x (by
      intro s hsT
      rw [busMuxMultiOutInputs_sample n true inp t (n+1) s (by simp [bmmExtra]) hsT]
      exact hx s hsT) (Nat.le_refl t)
  rw [busMux_multi_sem n ws L true hn] at hp
  exact hp

private theorem bmm_complex_valid (ws : List ℕ) (hw : ∀ w ∈ ws, 0<w) :
    ∀ w ∈ busMuxComplexWidths ws, 0<w := by
  intro w hw'
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw'
  have := hw a ha
  omega

/-- The source complex flag selects whole real/imaginary pairs, with the same
selector count and exact registered timing as the actual doubled-width runner. -/
theorem busMux_complex_sem_value (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool)
    (hn : 2≤n) (hN : 0<ws.length) (hw : ∀ w ∈ ws, 0<w)
    (ins : Array (Array (Option TV))) (fuel T : ℕ) (sel : ℕ → TV) (xs : ℕ → ℕ → TV)
    (hsw : ∀ s ≤ T, (sel s).ty.w = ws.length * clog2 n)
    (hs : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some (sel s))
    (hxw : ∀ k<n, ∀ s ≤ T, (xs k s).ty.w = (busMuxComplexWidths ws).sum)
    (hx : ∀ k<n, ∀ s ≤ T, (ins[k+1]?.bind (·[s]?)).getD none = some (xs k s))
    (hselect : ∀ s ≤ T, ∀ q<ws.length, busMuxSelection n ws (sel s) q < n)
    (t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (busMux (busMuxComplexParams n ws L m)) ins T)[0]?.bind (·[t]?)).getD none =
      some (busMuxOutput n (busMuxComplexWidths ws) L sel xs t) := by
  rw [busMux_complex_eq_real]
  apply busMux_multi_sem_value n _ L m hn (by simpa [busMuxComplexWidths] using hN)
    (bmm_complex_valid ws hw) ins fuel T sel xs _ hs hxw hx _ t ht
  · simpa [busMuxComplexWidths] using hsw
  · simpa [busMuxSelection,busMuxComplexWidths] using hselect

/-- Complex misc is the unchanged physical delay path. -/
theorem busMux_complex_sem_misc (n : ℕ) (ws : List ℕ) (L : ℕ) (hn : 2≤n)
    (ins : Array (Array (Option TV))) (fuel T t : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s ≤ T, (ins[n+1]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) (ht : t≤T) :
    ((Netlist.sem fuel (busMux (busMuxComplexParams n ws L true)) ins T)[1]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed L 0 x t⟩ := by
  rw [busMux_complex_eq_real]
  exact busMux_multi_sem_misc n _ L hn ins fuel T t ty x hx ht


/-- Each selected complex pair occupies its original physical field. -/
theorem busMux_complex_sem_field (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool)
    (hn : 2≤n) (hN : 0<ws.length) (hw : ∀ w ∈ ws, 0<w)
    (ins : Array (Array (Option TV))) (fuel T : ℕ) (sel : ℕ → TV) (xs : ℕ → ℕ → TV)
    (hsw : ∀ s ≤ T, (sel s).ty.w = ws.length * clog2 n)
    (hs : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some (sel s))
    (hxw : ∀ k<n, ∀ s ≤ T, (xs k s).ty.w = (busMuxComplexWidths ws).sum)
    (hx : ∀ k<n, ∀ s ≤ T, (ins[k+1]?.bind (·[s]?)).getD none = some (xs k s))
    (hselect : ∀ s ≤ T, ∀ q<ws.length, busMuxSelection n ws (sel s) q < n)
    (t q : ℕ) (ht : t≤T) (hq : q<ws.length) :
    (((Netlist.sem fuel (busMux (busMuxComplexParams n ws L m)) ins T)[0]?.bind (·[t]?)).getD none).map
      (fun v => field (busMuxComplexWidths ws) v.bits q) =
      some (delayed L 0 (fun s => busMuxLaneBits n (busMuxComplexWidths ws) (sel s) (fun k => xs k s) q) t) := by
  rw [busMux_complex_sem_value n ws L m hn hN hw ins fuel T sel xs hsw hs hxw hx hselect t ht]
  simp only [Option.map_some,busMuxOutput_field n (busMuxComplexWidths ws) L sel xs t q
    (by simpa [busMuxComplexWidths] using hq)]

/-- Complex mode shares the same zero startup interval. -/
theorem busMux_complex_sem_startup (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool)
    (hn : 2≤n) (hN : 0<ws.length) (hw : ∀ w ∈ ws, 0<w)
    (ins : Array (Array (Option TV))) (fuel T : ℕ) (sel : ℕ → TV) (xs : ℕ → ℕ → TV)
    (hsw : ∀ s ≤ T, (sel s).ty.w = ws.length * clog2 n)
    (hs : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some (sel s))
    (hxw : ∀ k<n, ∀ s ≤ T, (xs k s).ty.w = (busMuxComplexWidths ws).sum)
    (hx : ∀ k<n, ∀ s ≤ T, (ins[k+1]?.bind (·[s]?)).getD none = some (xs k s))
    (hselect : ∀ s ≤ T, ∀ q<ws.length, busMuxSelection n ws (sel s) q < n)
    (t : ℕ) (ht : t≤T) (hstart : t<L) :
    ((Netlist.sem fuel (busMux (busMuxComplexParams n ws L m)) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=(busMuxComplexWidths ws).sum},0⟩ := by
  rw [busMux_complex_sem_value n ws L m hn hN hw ins fuel T sel xs hsw hs hxw hx hselect t ht,
    busMuxOutput_startup n (busMuxComplexWidths ws) L sel xs t hstart]

/-- Physical complex generated output, selecting whole pairs through actual children. -/
theorem busMux_complex_out_value (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool)
    (hn : 2≤n) (hN : 0<ws.length) (hw : ∀ w ∈ ws, 0<w)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) (sel : ℕ → TV) (xs : ℕ → ℕ → TV)
    (hsw : ∀ s ≤ t, (sel s).ty.w = ws.length * clog2 n)
    (hs : ∀ s ≤ t, inp 1 s = some (sel s))
    (hxw : ∀ k<n, ∀ s ≤ t, (xs k s).ty.w = (busMuxComplexWidths ws).sum)
    (hx : ∀ k<n, ∀ s ≤ t, inp (k+2) s = some (xs k s))
    (hselect : ∀ s ≤ t, ∀ q<ws.length, busMuxSelection n ws (sel s) q < n)
    (nl : Netlist BM) (hg : busMux (busMuxComplexParams n ws L m) = .ok nl) :
    nl.out inp fuel 1 t = some (busMuxOutput n (busMuxComplexWidths ws) L sel xs t) := by
  rw [busMux_complex_eq_real] at hg
  apply busMux_multi_out_value n _ L m hn (by simpa [busMuxComplexWidths] using hN)
    (bmm_complex_valid ws hw) inp fuel t sel xs _ hs hxw hx _ nl hg
  · simpa [busMuxComplexWidths] using hsw
  · simpa [busMuxSelection,busMuxComplexWidths] using hselect

end Casper.Blocks
