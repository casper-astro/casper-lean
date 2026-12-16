/- Field, enabled-startup, complex and physical-output refinements. -/
import CasperLean.Blocks.BusDelayEnabledRunValue

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

variable (ws : List ℕ) (L : ℕ) (m r : Bool) (hL : 0<L)
  (hn : 0<ws.length) (hw : ∀ w∈ws, 0<w)
  (fuel T t : ℕ) (ins : Array BdeStream) (ht : t≤T) (x e : ℕ → TV)
  (hxw : ∀ s≤T, (x s).ty.w=ws.sum) (hew : ∀ s≤T, (e s).ty.w=ws.length)
  (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some (x s))
  (he : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some (e s))

include hL hn hw ht hxw hew hx he in
/-- Every actual output lane follows its own enable-controlled recurrence. -/
theorem busDelayEnabled_sem_field (i : ℕ) (hi : i<ws.length) :
    (((Netlist.sem fuel (busDelay (busDelayEnabledParams ws L m r)) ins T)[0]?.bind (·[t]?)).getD none).map
      (fun v => Casper.field ws v.bits i)=
      some (enabledPipeline L (fun s => Casper.field ws (x s).bits i) (busDelayEnabledEnable ws e i) t) := by
  rw [busDelayEnabled_sem_value ws L m r hL hn hw fuel T t ins ht x e hxw hew hx he]
  simp only [Option.map_some,busDelayEnabledOutput_field ws L x e t i hi]

include hL hn hw ht hxw hew hx he in
/-- Startup is measured in each lane's enables, rather than elapsed clock cycles. -/
theorem busDelayEnabled_sem_startup_count
    (hc : ∀ i<ws.length, enabledCount (busDelayEnabledEnable ws e i) t<L) :
    ((Netlist.sem fuel (busDelay (busDelayEnabledParams ws L m r)) ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=ws.sum},0⟩ := by
  rw [busDelayEnabled_sem_value ws L m r hL hn hw fuel T t ins ht x e hxw hew hx he,
    busDelayEnabledOutput_startup_count ws L x e t hc]

include hL hn hw ht hew hx he in
/-- The original complex generator doubles each field and shares its enable
between the real and imaginary components. -/
theorem busDelayEnabledComplex_sem_value
    (hxw : ∀ s≤T, (x s).ty.w=(busDelayComplexWidths ws).sum) :
    ((Netlist.sem fuel (busDelay (busDelayEnabledComplexParams ws L m r)) ins T)[0]?.bind (·[t]?)).getD none=
      some (busDelayEnabledOutput (busDelayComplexWidths ws) L x e t) := by
  rw [busDelayEnabledComplex_eq_real]
  apply busDelayEnabled_sem_value _ L m r hL (by simpa [busDelayComplexWidths] using hn)
    _ fuel T t ins ht x e hxw (by simpa [busDelayComplexWidths] using hew) hx he
  intro w h
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  have := hw v hv
  omega

end Casper.Blocks

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Physical data output, using only the finite normalized input prefix. -/
theorem busDelayEnabled_out_value (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hL : 0<L) (hn : 0<ws.length) (hw : ∀ w∈ws, 0<w)
    (nl : Netlist BusDelayV) (hg : busDelay (busDelayEnabledParams ws L m r)=.ok nl)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) (x e : ℕ → TV)
    (hxw : ∀ s≤t, (x s).ty.w=ws.sum) (hew : ∀ s≤t, (e s).ty.w=ws.length)
    (hx : ∀ s≤t, inp 1 s=some (x s)) (he : ∀ s≤t, inp 2 s=some (e s)) :
    nl.out inp fuel 1 t=some (busDelayEnabledOutput ws L x e t) := by
  have h := busDelayEnabled_sem_value ws L m r hL hn hw fuel t t (bdeOutInputs m inp t)
    (Nat.le_refl t) x e hxw hew
    (by intro s hs; cases m <;> simpa [bdeOutInputs,show s<t+1 by omega] using hx s hs)
    (by intro s hs; cases m <;> simpa [bdeOutInputs,show s<t+1 by omega] using he s hs)
  rw [busDelayEnabled_sem ws L m r hL fuel t] at h
  rw [busDelayEnabled_out ws L m r hL nl hg inp fuel 1 t]
  exact h

theorem busDelayEnabled_out_misc_value (ws : List ℕ) (L : ℕ) (r : Bool) (hL : 0<L)
    (nl : Netlist BusDelayV) (hg : busDelay (busDelayEnabledParams ws L true r)=.ok nl)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤t, inp 3 s=some ⟨ty,x s⟩) :
    nl.out inp fuel 2 t=some ⟨ty,delayed L 0 x t⟩ := by
  have h := busDelayEnabled_sem_misc_value ws L r hL fuel t t (bdeOutInputs true inp t)
    (Nat.le_refl t) ty x
    (by intro s hs; simpa [bdeOutInputs,show s<t+1 by omega] using hx s hs)
  rw [busDelayEnabled_sem ws L true r hL fuel t] at h
  rw [busDelayEnabled_out ws L true r hL nl hg inp fuel 2 t]
  exact h

theorem busDelayEnabledComplex_out_value (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hL : 0<L) (hn : 0<ws.length) (hw : ∀ w∈ws, 0<w)
    (nl : Netlist BusDelayV) (hg : busDelay (busDelayEnabledComplexParams ws L m r)=.ok nl)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) (x e : ℕ → TV)
    (hxw : ∀ s≤t, (x s).ty.w=(busDelayComplexWidths ws).sum)
    (hew : ∀ s≤t, (e s).ty.w=ws.length)
    (hx : ∀ s≤t, inp 1 s=some (x s)) (he : ∀ s≤t, inp 2 s=some (e s)) :
    nl.out inp fuel 1 t=some (busDelayEnabledOutput (busDelayComplexWidths ws) L x e t) := by
  rw [busDelayEnabledComplex_eq_real] at hg
  apply busDelayEnabled_out_value _ L m r hL (by simpa [busDelayComplexWidths] using hn)
    _ nl hg inp fuel t x e hxw (by simpa [busDelayComplexWidths] using hew) hx he
  intro w h
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  have := hw v hv
  omega

end Casper.Blocks
