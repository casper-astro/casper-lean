/- Finite-prefix values of the real two-input barrel child used by the unscrambler. -/
import CasperLean.Blocks.BiplexBarrelRunProofs
import CasperLean.Core.RunRegisteredCombLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- The source slice reads the input's most significant bit, with raw-word masking. -/
def bcbSelection (v : TV) : ℕ := v.bits/2^(v.ty.w-1)%2

theorem bcbSelection_lt (v : TV) : bcbSelection v<2 := Nat.mod_lt _ (by omega)

private theorem bcb_slice_comb (v : TV) (hw : 0<v.ty.w) :
    (Prim.sliceU 1 0 false).evalComb [v]=some ⟨{w:=1},bcbSelection v⟩ := by
  simp [Prim.evalComb,Prim.sliceTy,bcbSelection,Nat.ne_of_gt hw]

theorem bcbInput_sample (ins : Array BcbStream) (T k t : ℕ) (ht : t≤T) :
    (bcbAt (bcbInput ins T k) T 0)[t]?.getD none=(ins[k]?.bind (·[t]?)).getD none := by
  simp [bcbAt,bcbInput,runBlockStreams,show t<T+1 by omega]

theorem bcbSlice_value (ins : Array BcbStream) (T t : ℕ) (sel : ℕ → TV)
    (ht : t≤T) (hw : ∀ s≤T, 0<(sel s).ty.w)
    (hs : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some (sel s)) :
    (bcbAt (bcbSlice ins T) T 0)[t]?.getD none=some ⟨{w:=1},bcbSelection (sel t)⟩ := by
  rw [bcbAt,run_sample_default]
  unfold bcbSlice
  have h := run_unary_delayed ins T (.sliceU 1 0 false)
    (bcbAt (bcbInput ins T 0) T 0) rfl rfl (by intro n hn; cases hn)
    sel {w:=1} (fun s => bcbSelection (sel s))
    (fun s h => (bcbInput_sample ins T 0 s h).trans (hs s h))
    (fun s h => bcb_slice_comb (sel s) (hw s h)) t ht
  simpa [Prim.latency,delayed] using h

private theorem bcb_mux_comb (q : Bool) (ty : Ty) (x y s : ℕ) (hs : s<2) :
    (Prim.mux 2 1).evalComb
      [⟨{w:=1},s⟩,⟨ty,if q then y else x⟩,⟨ty,if q then x else y⟩]=
      some ⟨ty,if s=0 then (if q then y else x) else (if q then x else y)⟩ := by
  interval_cases s <;> cases q <;> simp [Prim.evalComb]

/-- Both physical data muxes have one real register. They exchange their inputs
when the source selector's MSB is one; raw data words pass without a new fit. -/
def biplexBarrelDataBits (sel : ℕ → TV) (x y : ℕ → ℕ) (q : Bool) (t : ℕ) : ℕ :=
  delayed 1 0 (fun s => if bcbSelection (sel s)=0 then (if q then y s else x s)
    else (if q then x s else y s)) t

theorem bcbMux_value (ins : Array BcbStream) (T t : ℕ) (q : Bool) (ty : Ty)
    (sel : ℕ → TV) (x y : ℕ → ℕ) (ht : t≤T)
    (hw : ∀ s≤T, 0<(sel s).ty.w)
    (hs : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some (sel s))
    (hx : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
    (hy : ∀ s≤T, (ins[3]?.bind (·[s]?)).getD none=some ⟨ty,y s⟩) :
    (bcbAt (bcbMux ins T q) T 0)[t]?.getD none=
      some ⟨ty,biplexBarrelDataBits sel x y q t⟩ := by
  rw [bcbAt,run_sample_default]
  unfold bcbMux
  apply run_comb_delayed ins T (.mux 2 1) _ rfl rfl (by intro n hn; cases hn)
    (fun s => [⟨{w:=1},bcbSelection (sel s)⟩,
      ⟨ty,if q then y s else x s⟩,⟨ty,if q then x s else y s⟩]) ty
    (fun s => if bcbSelection (sel s)=0 then (if q then y s else x s)
      else (if q then x s else y s)) _ _ t ht
  · intro s h
    have hsel := bcbSlice_value ins T s sel h hw hs
    have hxs := (bcbInput_sample ins T 2 s h).trans (hx s h)
    have hys := (bcbInput_sample ins T 3 s h).trans (hy s h)
    cases q <;> simp [hsel,hxs,hys]
  · intro s _
    exact bcb_mux_comb q ty (x s) (y s) (bcbSelection (sel s)) (bcbSelection_lt _)

private theorem bcbDelay_value (ins : Array BcbStream) (T t k : ℕ) (ty : Ty)
    (x : ℕ → ℕ) (ht : t≤T)
    (hx : ∀ s≤T, (ins[k]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩) :
    (bcbAt (runBlockStreams ins T (.delay 1 true) [bcbAt (bcbInput ins T k) T 0]) T 0)[t]?.getD none=
      some ⟨ty,delayed 1 0 x t⟩ := by
  have hp (s : ℕ) (hs : s≤T) := (bcbInput_sample ins T k s hs).trans (hx s hs)
  dsimp only [bcbAt] at hp
  by_cases hl : 1≤t <;>
    simp [bcbAt,runBlockStreams,show t<T+1 by omega,hp t ht,
      hp (t-1) (by omega),delayed,hl]

theorem bcbSyncDelay_value (ins : Array BcbStream) (T t : ℕ) (ty : Ty)
    (x : ℕ → ℕ) (ht : t≤T)
    (hx : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩) :
    (bcbAt (bcbSyncDelay ins T) T 0)[t]?.getD none=some ⟨ty,delayed 1 0 x t⟩ :=
  bcbDelay_value ins T t 1 ty x ht hx

theorem bcbValidDelay_value (ins : Array BcbStream) (T t : ℕ) (ty : Ty)
    (x : ℕ → ℕ) (ht : t≤T)
    (hx : ∀ s≤T, (ins[4]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩) :
    (bcbAt (bcbValidDelay ins T) T 0)[t]?.getD none=some ⟨ty,delayed 1 0 x t⟩ :=
  bcbDelay_value ins T t 4 ty x ht hx

end Casper.Blocks
