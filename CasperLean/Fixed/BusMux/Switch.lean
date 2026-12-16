import CasperLean.Fixed.BusMux.Delegation

namespace Casper.Fixed.BusMux
open Casper.HW Casper.Blocks Casper.HW.Netlist
open BusDelay (Signal traceOf)

def muxRun (n l : Nat) (sel : Signal) (xs : List Signal) (t : Nat) :=
  BusCreate.sample (runBlockStreams #[] t (.mux n l) ((sel::xs).map fun x => traceOf x t)) 0 t

theorem primitive (n l : Nat) (sel : Signal) (xs : List Signal) (t : Nat)
    (hn : 0 < n) (hh : xs.length = n)
    (hc : ∀ x ∈ xs, ∀ u ≤ t, ∀ y, x u = some y → y.ty = {w:=y.ty.w} ∧ y.bits < 2^y.ty.w) :
    muxRun n l sel xs t =
      muxRegisteredSample l (fun u => muxSelectUnsigned (sel u) (xs.map fun x => x u)) t := by
  unfold muxRun BusCreate.sample
  rw [busMux_run_registered_optional _ _ _ _ _ _ (Nat.le_refl t)]
  apply muxRegisteredSample_congr
  intro u hu
  have read (x : Signal) : (traceOf x t)[u]?.getD none = x u := by
    simp [traceOf,show u<t+1 by omega]
  simp only [List.map_map,Function.comp_def,read,List.map_cons]
  apply muxSelectUnsigned_actual n l hn _ _ (by simpa using hh)
  · intro x hx y hy
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hx
    exact (hc s hs u hu y hy).1
  · intro x hx y hy
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hx
    exact (hc s hs u hu y hy).2

def slice (ws : List Nat) (q : Nat) (x : Signal) : Signal :=
  fun t => busDelaySourceField ws q (x t)

theorem canonical (ws : List Nat) (q : Nat) (x : Signal) (u : Nat) (y : TV)
    (hy : slice ws q x u = some y) : y.ty = {w:=y.ty.w} ∧ y.bits < 2^y.ty.w := by
  refine ⟨busMux_field_canonical _ _ _ _ hy,?_⟩
  have h := busDelaySourceField_fits ws q (x u)
  unfold slice at hy
  rw [hy] at h
  exact h

theorem switch (ws : List Nat) (n l t : Nat) (s : Signal) (ix : Nat → Nat × Nat)
    (x : Nat → Signal) (hn : 0 < n) :
    muxRun n l s ((List.range n).map fun k => slice ws (ix k).2 (x (ix k).1)) t =
      muxRegisteredSample l (fun u => muxSelectUnsigned (s u)
        ((List.range n).map fun k => busDelaySourceField ws (ix k).2 (x (ix k).1 u))) t := by
  rw [primitive _ _ _ _ _ hn (by simp)]
  · simp only [List.map_map,Function.comp_def,slice]
  · intro y hy u _ z hz
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hy
    exact canonical _ _ _ _ _ hz

end Casper.Fixed.BusMux
