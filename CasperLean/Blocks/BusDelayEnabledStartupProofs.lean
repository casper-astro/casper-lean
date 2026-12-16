/- Count-sensitive startup corollaries for the generated enabled bus delay. -/
import CasperLean.Blocks.BusDelayEnabledProofs
import CasperLean.Blocks.DelayEnableLemmas

namespace Casper.Blocks
open Casper.HW

private theorem bdes_concat_zero (vs : List TV) (h : ∀ v ∈ vs, v.bits = 0) :
    Casper.concat (vs.map fun v => (v.bits,v.ty.w)) = 0 := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have hv : v.bits = 0 := h v (by simp)
    have ht : ∀ x ∈ vs, x.bits = 0 := by intro x hx; exact h x (by simp [hx])
    simp [Casper.concat,hv,ih ht]

/-- If no lane has seen L enabled transitions yet, the complete packed output is zero. -/
theorem busDelayEnabledOutput_startup_count (ws : List ℕ) (L : ℕ) (x e : ℕ → TV) (t : ℕ)
    (hc : ∀ q < ws.length, enabledCount (busDelayEnabledEnable ws e q) t < L) :
    busDelayEnabledOutput ws L x e t = ⟨{w := ws.sum},0⟩ := by
  have hz : (busDelayEnabledOutput ws L x e t).bits = 0 := by
    change Casper.concat (((List.range ws.length).map (fun q => busDelayEnabledLaneValue ws L x e t q)).map
      fun v => (v.bits,v.ty.w)) = 0
    apply bdes_concat_zero
    intro v hv
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hv
    have hq' : q < ws.length := List.mem_range.mp hq
    simp [busDelayEnabledLaneValue,enabledPipeline_startup_count _ _ _ _ (hc q hq')]
  have hw := busDelayEnabledOutput_width ws L x e t
  cases h : busDelayEnabledOutput ws L x e t with
  | mk ty bits =>
    cases ht' : ty with
    | mk w a bp b =>
      simp [h,ht'] at hw hz
      simp [busDelayEnabledOutput] at h
      simp_all

/-- The actual packed result is zero while every lane has fewer than L enables. -/
theorem busDelayEnabled_eval_startup_count (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hn : 0 < ws.length) (hw : ∀ w ∈ ws, 0 < w) (hL : 0 < L)
    (inp : ℕ → ℕ → Option TV) (x e : ℕ → TV)
    (hxw : ∀ t, (x t).ty.w = ws.sum) (hew : ∀ t, (e t).ty.w = ws.length)
    (hx : ∀ t, inp 1 t = some (x t)) (he : ∀ t, inp 2 t = some (e t))
    (f : ℕ) (hf : 5 ≤ f) (nl : Netlist BusDelayV)
    (hg : busDelay (busDelayEnabledParams ws L m r) = .ok nl) (t : ℕ)
    (hc : ∀ q < ws.length, enabledCount (busDelayEnabledEnable ws e q) t < L) :
    nl.eval inp f t .dout 1 = some ⟨{w := ws.sum},0⟩ := by
  rw [busDelayEnabled_eval ws L m r hn hw hL inp x e hxw hew hx he f hf nl hg t,
    busDelayEnabledOutput_startup_count ws L x e t hc]

/-- An individual lane remains zero before its own Lth enabled transition. -/
theorem busDelayEnabled_eval_field_startup_count (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hn : 0 < ws.length) (hw : ∀ w ∈ ws, 0 < w) (hL : 0 < L)
    (inp : ℕ → ℕ → Option TV) (x e : ℕ → TV)
    (hxw : ∀ t, (x t).ty.w = ws.sum) (hew : ∀ t, (e t).ty.w = ws.length)
    (hx : ∀ t, inp 1 t = some (x t)) (he : ∀ t, inp 2 t = some (e t))
    (f : ℕ) (hf : 5 ≤ f) (nl : Netlist BusDelayV)
    (hg : busDelay (busDelayEnabledParams ws L m r) = .ok nl) (t q : ℕ) (hq : q < ws.length)
    (hc : enabledCount (busDelayEnabledEnable ws e q) t < L) :
    (nl.eval inp f t .dout 1).map (fun v => field ws v.bits q) = some 0 := by
  rw [busDelayEnabled_eval_field ws L m r hn hw hL inp x e hxw hew hx he f hf nl hg t q hq,
    enabledPipeline_startup_count _ _ _ t hc]

/-- In particular, the first L clock cycles have zero output; disabled cycles can
extend this startup beyond L wall-clock cycles. -/
theorem busDelayEnabled_eval_startup (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hn : 0 < ws.length) (hw : ∀ w ∈ ws, 0 < w) (hL : 0 < L)
    (inp : ℕ → ℕ → Option TV) (x e : ℕ → TV)
    (hxw : ∀ t, (x t).ty.w = ws.sum) (hew : ∀ t, (e t).ty.w = ws.length)
    (hx : ∀ t, inp 1 t = some (x t)) (he : ∀ t, inp 2 t = some (e t))
    (f : ℕ) (hf : 5 ≤ f) (nl : Netlist BusDelayV)
    (hg : busDelay (busDelayEnabledParams ws L m r) = .ok nl) (t : ℕ) (ht : t < L) :
    nl.eval inp f t .dout 1 = some ⟨{w := ws.sum},0⟩ := by
  apply busDelayEnabled_eval_startup_count ws L m r hn hw hL inp x e hxw hew hx he f hf nl hg t
  intro q hq
  exact lt_of_le_of_lt (enabledCount_le_time (busDelayEnabledEnable ws e q) t) ht

end Casper.Blocks
