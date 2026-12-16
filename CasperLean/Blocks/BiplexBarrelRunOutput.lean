/- Actual generated barrel data, sync, valid and physical output contracts. -/
import CasperLean.Blocks.BiplexBarrelRunValues

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Each generated data output is its registered selection of the two source inputs. -/
theorem biplexBarrel_sem_data (async : Bool) (fuel : ℕ) (ins : Array BcbStream)
    (T t : ℕ) (q : Bool) (ty : Ty) (sel : ℕ → TV) (x y : ℕ → ℕ)
    (ht : t≤T) (hw : ∀ s≤T, 0<(sel s).ty.w)
    (hs : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some (sel s))
    (hx : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
    (hy : ∀ s≤T, (ins[3]?.bind (·[s]?)).getD none=some ⟨ty,y s⟩) :
    ((Netlist.sem fuel (biplexBarrel async) ins T)[if q then 2 else 1]?.bind (·[t]?)).getD none=
      some ⟨ty,biplexBarrelDataBits sel x y q t⟩ := by
  have h := bcbMux_value ins T t q ty sel x y ht hw hs hx hy
  rw [biplexBarrel_sem]
  cases async <;> cases q <;> simpa [bcbOutputs,bcbOut,runBlockStreams,bcbAt] using h

/-- Sync is an ungated one-cycle register, preserving its declared type. -/
theorem biplexBarrel_sem_sync (async : Bool) (fuel : ℕ) (ins : Array BcbStream)
    (T t : ℕ) (ty : Ty) (x : ℕ → ℕ) (ht : t≤T)
    (hx : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (biplexBarrel async) ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨ty,delayed 1 0 x t⟩ := by
  have h := bcbSyncDelay_value ins T t ty x ht hx
  rw [biplexBarrel_sem]
  cases async <;> simpa [bcbOutputs,bcbOut,runBlockStreams,bcbAt] using h

/-- In the enabled source branch, valid is delayed by one clock independently of data. -/
theorem biplexBarrel_sem_valid (fuel : ℕ) (ins : Array BcbStream)
    (T t : ℕ) (ty : Ty) (x : ℕ → ℕ) (ht : t≤T)
    (hx : ∀ s≤T, (ins[4]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (biplexBarrel true) ins T)[3]?.bind (·[t]?)).getD none=
      some ⟨ty,delayed 1 0 x t⟩ := by
  have h := bcbValidDelay_value ins T t ty x ht hx
  rw [biplexBarrel_sem]
  simpa [bcbOutputs,bcbOut,runBlockStreams,bcbAt] using h

/-- The source data registers power up to zero under a present, well-typed prefix. -/
theorem biplexBarrel_sem_data_startup (async : Bool) (fuel : ℕ) (ins : Array BcbStream)
    (T : ℕ) (q : Bool) (ty : Ty) (sel : ℕ → TV) (x y : ℕ → ℕ)
    (hw : ∀ s≤T, 0<(sel s).ty.w)
    (hs : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some (sel s))
    (hx : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
    (hy : ∀ s≤T, (ins[3]?.bind (·[s]?)).getD none=some ⟨ty,y s⟩) :
    ((Netlist.sem fuel (biplexBarrel async) ins T)[if q then 2 else 1]?.bind (·[0]?)).getD none=
      some ⟨ty,0⟩ := by
  simpa [biplexBarrelDataBits,delayed] using
    biplexBarrel_sem_data async fuel ins T 0 q ty sel x y (Nat.zero_le _) hw hs hx hy

/-- Original physical data ports, with finite presence assumptions on source inputs. -/
theorem biplexBarrel_out_data (async : Bool) (inp : ℕ → ℕ → Option TV)
    (fuel t : ℕ) (q : Bool) (ty : Ty) (sel : ℕ → TV) (x y : ℕ → ℕ)
    (hw : ∀ s≤t, 0<(sel s).ty.w)
    (hs : ∀ s≤t, inp 1 s=some (sel s))
    (hx : ∀ s≤t, inp 3 s=some ⟨ty,x s⟩)
    (hy : ∀ s≤t, inp 4 s=some ⟨ty,y s⟩) :
    (biplexBarrelRaw async).out inp fuel (if q then 3 else 2) t=
      some ⟨ty,biplexBarrelDataBits sel x y q t⟩ := by
  rw [biplexBarrel_out_eq_sem]
  have hport : (if q then 3 else 2)-1=(if q then 2 else 1) := by cases q <;> rfl
  rw [hport]
  apply biplexBarrel_sem_data async fuel _ t t q ty sel x y (Nat.le_refl _) hw
  · intro s h
    simpa only [biplexBarrelOutInputs_sample async inp t 0 s (by cases async <;> decide) h]
      using hs s h
  · intro s h
    simpa only [biplexBarrelOutInputs_sample async inp t 2 s (by cases async <;> decide) h]
      using hx s h
  · intro s h
    simpa only [biplexBarrelOutInputs_sample async inp t 3 s (by cases async <;> decide) h]
      using hy s h

theorem biplexBarrel_out_sync (async : Bool) (inp : ℕ → ℕ → Option TV)
    (fuel t : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤t, inp 2 s=some ⟨ty,x s⟩) :
    (biplexBarrelRaw async).out inp fuel 1 t=some ⟨ty,delayed 1 0 x t⟩ := by
  rw [biplexBarrel_out_eq_sem]
  apply biplexBarrel_sem_sync async fuel _ t t ty x (Nat.le_refl _)
  intro s h
  simpa only [biplexBarrelOutInputs_sample async inp t 1 s (by cases async <;> decide) h]
    using hx s h

theorem biplexBarrel_out_valid (inp : ℕ → ℕ → Option TV)
    (fuel t : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤t, inp 5 s=some ⟨ty,x s⟩) :
    (biplexBarrelRaw true).out inp fuel 4 t=some ⟨ty,delayed 1 0 x t⟩ := by
  rw [biplexBarrel_out_eq_sem]
  apply biplexBarrel_sem_valid fuel _ t t ty x (Nat.le_refl _)
  intro s h
  simpa only [biplexBarrelOutInputs_sample true inp t 4 s (by decide) h] using hx s h

end Casper.Blocks
