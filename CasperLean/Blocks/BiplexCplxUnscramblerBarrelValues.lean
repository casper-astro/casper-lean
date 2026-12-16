/- Value contracts for the actual nested barrel call in the complex unscrambler. -/
import CasperLean.Blocks.BiplexCplxUnscramblerPhase

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Registered two-stream switch, with selection from the actual source counter. -/
def bcuBarrelBits (p : BiplexCplxUnscramblerP) (rst en : ℕ → Bool)
    (x y : ℕ → ℕ) (q : Bool) : ℕ → ℕ :=
  delayed 1 0 (fun s => if bcuSelect p rst en s=0 then (if q then y s else x s)
    else (if q then x s else y s))

/-- The library wrapper preserves each real barrel data sample. -/
theorem bcuBarrel_run_data (p : BiplexCplxUnscramblerP) (ins : Array BcuStream)
    (T : ℕ) (s r a b e : BcuStream) (ty : Ty) (sel : ℕ → TV) (x y : ℕ → ℕ)
    (hw : ∀ u ≤ T, 0 < (sel u).ty.w)
    (hs : ∀ u ≤ T, s[u]?.getD none=some (sel u))
    (hx : ∀ u ≤ T, a[u]?.getD none=some ⟨ty,x u⟩)
    (hy : ∀ u ≤ T, b[u]?.getD none=some ⟨ty,y u⟩)
    (q : Bool) (t : ℕ) (ht : t ≤ T) :
    (bcurAt (runBlockStreams ins T (bcuBarrelPrim p)
      ([s,r,a,b] ++ if p.async then [e] else [])) T (if q then 2 else 1))[t]?.getD none=
      some ⟨ty,biplexBarrelDataBits sel x y q t⟩ := by
  rw [bcurAt_sample,bcuBarrelPrim,run_lib_sample _ _ _ _ _ _ _ _ _ _
    (by cases p.async <;> cases q <;> decide)]
  apply biplexBarrel_sem_data p.async 64 _ T t q ty sel x y ht hw
  · intro u hu
    cases p.async <;> simpa using hs u hu
  · intro u hu
    cases p.async <;> simpa using hx u hu
  · intro u hu
    cases p.async <;> simpa using hy u hu

/-- The nested source sync register is ungated and preserves its input type. -/
theorem bcuBarrel_run_sync (p : BiplexCplxUnscramblerP) (ins : Array BcuStream)
    (T : ℕ) (s r a b e : BcuStream) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ u ≤ T, r[u]?.getD none=some ⟨ty,x u⟩)
    (t : ℕ) (ht : t ≤ T) :
    (bcurAt (runBlockStreams ins T (bcuBarrelPrim p)
      ([s,r,a,b] ++ if p.async then [e] else [])) T 0)[t]?.getD none=
      some ⟨ty,delayed 1 0 x t⟩ := by
  rw [bcurAt_sample,bcuBarrelPrim,run_lib_sample _ _ _ _ _ _ _ _ _ _
    (by cases p.async <;> decide)]
  apply biplexBarrel_sem_sync p.async 64 _ T t ty x ht
  intro u hu
  cases p.async <;> simpa using hx u hu

/-- Optional valid is its own ungated register in the enabled source branch. -/
theorem bcuBarrel_run_valid (p : BiplexCplxUnscramblerP) (ha : p.async=true)
    (ins : Array BcuStream) (T : ℕ) (s r a b e : BcuStream) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ u ≤ T, e[u]?.getD none=some ⟨ty,x u⟩)
    (t : ℕ) (ht : t ≤ T) :
    (bcurAt (runBlockStreams ins T (bcuBarrelPrim p)
      ([s,r,a,b] ++ if p.async then [e] else [])) T 3)[t]?.getD none=
      some ⟨ty,delayed 1 0 x t⟩ := by
  rw [bcurAt_sample,bcuBarrelPrim,run_lib_sample _ _ _ _ _ _ _ _ _ _ (by simp [ha])]
  rw [ha]
  apply biplexBarrel_sem_valid 64 _ T t ty x ht
  intro u hu
  simpa using hx u hu

/-- Actual first-barrel data for both source branches and arbitrary raw data words. -/
theorem bcurBarrel0_data (p : BiplexCplxUnscramblerP) (hn : 0 < p.FFTSize)
    (ins : Array BcuStream) (T : ℕ) (tyR tyE ty : Ty) (rst en : ℕ → Bool)
    (x y : ℕ → ℕ)
    (hr : ∀ s ≤ T, (ins[2]?.bind (·[s]?)).getD none=some ⟨tyR,if rst s then 1 else 0⟩)
    (he : p.async=true → ∀ s ≤ T,
      (ins[3]?.bind (·[s]?)).getD none=some ⟨tyE,if en s then 1 else 0⟩)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none=some ⟨ty,y s⟩)
    (q : Bool) (t : ℕ) (ht : t ≤ T) :
    (bcurAt (bcurBarrel0 p ins T) T (if q then 2 else 1))[t]?.getD none=
      some ⟨ty,bcuBarrelBits p rst en x y q t⟩ := by
  have h := bcuBarrel_run_data p ins T _ (bcurAt (bcurInput ins T 2) T 0)
    _ _ (bcurAt (bcurInput ins T 3) T 0) ty
    (fun s => ⟨{w:=1},bcuSelect p rst en s⟩) x y (by simp)
    (fun s hs => bcurSelector0_value p hn ins T tyR tyE rst en hr he s hs)
    (fun s hs => by rw [bcurInput_sample ins T 0 s hs]; exact hx s hs)
    (fun s hs => by rw [bcurInput_sample ins T 1 s hs]; exact hy s hs) q t ht
  simpa only [bcurBarrel0,biplexBarrelDataBits,bcuBarrelBits,bcuSelect_selection] using h

theorem bcurBarrel0_sync (p : BiplexCplxUnscramblerP) (ins : Array BcuStream)
    (T : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s ≤ T, (ins[2]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
    (t : ℕ) (ht : t ≤ T) :
    (bcurAt (bcurBarrel0 p ins T) T 0)[t]?.getD none=some ⟨ty,delayed 1 0 x t⟩ := by
  apply bcuBarrel_run_sync p ins T _ _ _ _ _ ty x _ t ht
  intro s hs
  rw [bcurInput_sample ins T 2 s hs]
  exact hx s hs

theorem bcurBarrel0_valid (p : BiplexCplxUnscramblerP) (ha : p.async=true)
    (ins : Array BcuStream) (T : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s ≤ T, (ins[3]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
    (t : ℕ) (ht : t ≤ T) :
    (bcurAt (bcurBarrel0 p ins T) T 3)[t]?.getD none=some ⟨ty,delayed 1 0 x t⟩ := by
  apply bcuBarrel_run_valid p ha ins T _ _ _ _ _ ty x _ t ht
  intro s hs
  rw [bcurInput_sample ins T 3 s hs]
  exact hx s hs

/-- The post-reset first barrel switches half-frames with its exact one-cycle latency. -/
theorem bcurBarrel0_frame (p : BiplexCplxUnscramblerP) (hn : 0 < p.FFTSize)
    (ha : p.async=false) (ins : Array BcuStream) (T : ℕ) (tyR ty : Ty)
    (x y : ℕ → ℕ) (t0 k : ℕ)
    (hr : ∀ s ≤ T, (ins[2]?.bind (·[s]?)).getD none=
      some ⟨tyR,if syncImpulse t0 s then 1 else 0⟩)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none=some ⟨ty,y s⟩)
    (q : Bool) (ht : t0+2+k ≤ T) :
    (bcurAt (bcurBarrel0 p ins T) T (if q then 2 else 1))[t0+2+k]?.getD none=
      some ⟨ty,if (k%2^p.FFTSize)/2^(p.FFTSize-1)=0
        then (if q then y (t0+1+k) else x (t0+1+k))
        else (if q then x (t0+1+k) else y (t0+1+k))⟩ := by
  rw [bcurBarrel0_data p hn ins T tyR tyR ty (syncImpulse t0) (fun _ => false)
    x y hr (by simp [ha]) hx hy q _ ht]
  simp only [bcuBarrelBits,delayed,show 1 ≤ t0+2+k by omega,↓reduceIte,
    show t0+2+k-1=t0+1+k by omega,bcuSelect_impulse_after p hn ha]

end Casper.Blocks
