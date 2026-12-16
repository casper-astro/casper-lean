/- Late reset recovery of the actual unscrambler counter and barrel controls. -/
import CasperLean.Blocks.BiplexCplxUnscramblerFinalValues

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- A reset at the shared marker erases all earlier counter state. The source
counter is read before the reset transition, so agreement begins one clock later. -/
theorem bcuPhase_history (p : BiplexCplxUnscramblerP) (rst en : ℕ → Bool)
    (marker T t : ℕ)
    (hr : ∀ s, marker ≤ s → s ≤ T → rst s=syncImpulse marker s)
    (hm : marker+1 ≤ t) (ht : t ≤ T) :
    bcuPhase p rst en t=bcuPhase p (syncImpulse marker) en t := by
  induction t with
  | zero => omega
  | succ s ih =>
      have hs := hr s (by omega) (by omega)
      by_cases he : s=marker
      · subst s
        simp [bcuPhase,twiddleStageTwoPhase,hs,syncImpulse]
      · have hprev : marker+1 ≤ s := by omega
        have hih := ih hprev (by omega)
        change twiddleStageTwoPhase p.FFTSize p.async rst en s =
          twiddleStageTwoPhase p.FFTSize p.async (syncImpulse marker) en s at hih
        have hreset : syncImpulse marker s=false := by simp [syncImpulse,he]
        simp [bcuPhase,twiddleStageTwoPhase,hs,hreset,hih]

/-- The actual one-bit threshold/convert selector likewise forgets earlier
counter history, independently of any data-word assumptions. -/
theorem bcuSelect_history (p : BiplexCplxUnscramblerP) (rst en : ℕ → Bool)
    (marker T t : ℕ)
    (hr : ∀ s, marker ≤ s → s ≤ T → rst s=syncImpulse marker s)
    (hm : marker+1 ≤ t) (ht : t ≤ T) :
    bcuSelect p rst en t=bcuSelect p (syncImpulse marker) en t := by
  simp [bcuSelect,bcuPhase_history p rst en marker T t hr hm ht]

private theorem bcuSelect_sync_enable (p : BiplexCplxUnscramblerP) (ha : p.async=false)
    (rst en : ℕ → Bool) (t : ℕ) :
    bcuSelect p rst en t=bcuSelect p rst (fun _=>false) t := by
  simp [bcuSelect,bcuPhase_sync p ha]

private theorem bcuBarrelBits_sync_enable (p : BiplexCplxUnscramblerP) (ha : p.async=false)
    (rst en : ℕ → Bool) (x y : ℕ → ℕ) (q : Bool) (t : ℕ) :
    bcuBarrelBits p rst en x y q t=bcuBarrelBits p rst (fun _=>false) x y q t := by
  simp [bcuBarrelBits,bcuSelect_sync_enable p ha]

/-- The registered barrel switches according to the recovered selector one
clock after the recovered counter. Raw data words and metadata are retained. -/
theorem bcuBarrelBits_history (p : BiplexCplxUnscramblerP) (rst en : ℕ → Bool)
    (x y : ℕ → ℕ) (q : Bool) (marker T t : ℕ)
    (hr : ∀ s, marker ≤ s → s ≤ T → rst s=syncImpulse marker s)
    (hm : marker+2 ≤ t) (ht : t ≤ T) :
    bcuBarrelBits p rst en x y q t=
      bcuBarrelBits p (syncImpulse marker) en x y q t := by
  have hsel := bcuSelect_history p rst en marker T (t-1) hr (by omega) (by omega)
  simp only [bcuBarrelBits,delayed,show 1≤t by omega,↓reduceIte]
  rw [hsel]

/-- At a synchronous source marker, the recovered phase starts at zero on
the following clock and then runs modulo the actual counter width. -/
theorem bcuPhase_history_frame (p : BiplexCplxUnscramblerP) (ha : p.async=false)
    (rst en : ℕ → Bool) (marker T j : ℕ)
    (hr : ∀ s, marker ≤ s → s ≤ T → rst s=syncImpulse marker s)
    (ht : marker+1+j≤T) :
    bcuPhase p rst en (marker+1+j)=j%2^p.FFTSize := by
  rw [bcuPhase_history p rst en marker T (marker+1+j) hr (by omega) ht,
    bcuPhase_impulse_after p ha]

/-- The first actual counter samples the recovered phase with its original
width tag, one clock after the genuine reset marker. -/
theorem bcurCounter0_history (p : BiplexCplxUnscramblerP) (ha : p.async=false)
    (ins : Array BcuStream) (T : ℕ) (tyR : Ty) (rst : ℕ → Bool)
    (marker t : ℕ)
    (hreset : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=
      some ⟨tyR,if rst s then 1 else 0⟩)
    (hr : ∀ s, marker ≤ s → s ≤ T → rst s=syncImpulse marker s)
    (hm : marker+1≤t) (ht : t≤T) :
    (bcurAt (bcurCounter0 p ins T) T 0)[t]?.getD none=
      some ⟨{w:=p.FFTSize},bcuPhase p (syncImpulse marker) (fun _=>false) t⟩ := by
  rw [bcurCounter0_value p ins T tyR tyR rst (fun _=>false)
    hreset (by simp [ha]) t ht,
    bcuPhase_history p rst (fun _=>false) marker T t hr hm ht]

/-- First physical counter, comparator and unsigned selector recover exact
source phase despite arbitrary Boolean sync pulses before the later marker. -/
theorem bcurSelector0_history (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize)
    (ha : p.async=false) (ins : Array BcuStream) (T : ℕ) (tyR : Ty)
    (rst : ℕ → Bool) (marker t : ℕ)
    (hreset : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=
      some ⟨tyR,if rst s then 1 else 0⟩)
    (hr : ∀ s, marker ≤ s → s ≤ T → rst s=syncImpulse marker s)
    (hm : marker+1 ≤ t) (ht : t≤T) :
    (bcurAt (bcurConv ins T (bcurRel ins T (bcurConstant p ins T) (bcurCounter0 p ins T)))
      T 0)[t]?.getD none=
      some ⟨{w:=1},bcuSelect p (syncImpulse marker) (fun _=>false) t⟩ := by
  rw [bcurSelector0_value p hn ins T tyR tyR rst (fun _=>false)
    hreset (by simp [ha]) t ht]
  rw [bcuSelect_history p rst (fun _=>false) marker T t hr hm ht]

/-- Post-marker first selector is the half-frame bit of the actual modulo
counter phase at its pre-update clock. -/
theorem bcurSelector0_history_frame (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize)
    (ha : p.async=false) (ins : Array BcuStream) (T : ℕ) (tyR : Ty)
    (rst : ℕ → Bool) (marker j : ℕ)
    (hreset : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=
      some ⟨tyR,if rst s then 1 else 0⟩)
    (hr : ∀ s, marker ≤ s → s ≤ T → rst s=syncImpulse marker s)
    (ht : marker+1+j≤T) :
    (bcurAt (bcurConv ins T (bcurRel ins T (bcurConstant p ins T) (bcurCounter0 p ins T)))
      T 0)[marker+1+j]?.getD none=
      some ⟨{w:=1},(j%2^p.FFTSize)/2^(p.FFTSize-1)⟩ := by
  rw [bcurSelector0_history p hn ha ins T tyR rst marker (marker+1+j) hreset hr
      (by omega) ht,
    bcuSelect_impulse_after p hn ha]

/-- First real barrel data retain the actual input words and metadata while
its selected branch recovers the isolated-marker source control. -/
theorem bcurBarrel0_data_history (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize)
    (ha : p.async=false) (ins : Array BcuStream) (T : ℕ) (tyR ty : Ty)
    (rst : ℕ → Bool) (x y : ℕ → ℕ) (marker t : ℕ)
    (hreset : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=
      some ⟨tyR,if rst s then 1 else 0⟩)
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
    (hy : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨ty,y s⟩)
    (hr : ∀ s, marker ≤ s → s ≤ T → rst s=syncImpulse marker s)
    (q : Bool) (hm : marker+2 ≤ t) (ht : t≤T) :
    (bcurAt (bcurBarrel0 p ins T) T (if q then 2 else 1))[t]?.getD none=
      some ⟨ty,bcuBarrelBits p (syncImpulse marker) (fun _=>false) x y q t⟩ := by
  rw [bcurBarrel0_data p hn ins T tyR tyR ty rst (fun _=>false) x y
    hreset (by simp [ha]) hx hy q t ht]
  rw [bcuBarrelBits_history p rst (fun _=>false) x y q marker T t hr hm ht]

/-- The second physical selector recovers after a late marker on the actual
first reorder sync stream. The first and second reorder data remain distinct. -/
theorem bcurSelector1_history (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize)
    (ha : p.async=false) (ins : Array BcuStream) (T : ℕ)
    (tyR tyE ty : Ty) (rst en0 en1 : ℕ → Bool) (x y : ℕ → ℕ)
    (H : BcuReorderPrefix p ins T tyR tyE ty rst en0 en1 x y)
    (marker t : ℕ)
    (hr : ∀ s, marker ≤ s → s ≤ T → rst s=syncImpulse marker s)
    (hm : marker+1 ≤ t) (ht : t≤T) :
    (bcurAt (bcurConv ins T (bcurRel ins T (bcurConstant p ins T) (bcurCounter1 p ins T)))
      T 0)[t]?.getD none=
      some ⟨{w:=1},bcuSelect p (syncImpulse marker) (fun _=>false) t⟩ := by
  rw [bcurSelector1_value p hn ins T tyR tyE ty rst en0 en1 x y H t ht]
  rw [bcuSelect_history p rst en0 marker T t hr hm ht,
    bcuSelect_sync_enable p ha (syncImpulse marker) en0 t]

/-- The second actual counter samples the reset-recovered first-reorder
phase; its earlier spurious sync history has no effect at these clocks. -/
theorem bcurCounter1_history (p : BiplexCplxUnscramblerP) (ha : p.async=false)
    (ins : Array BcuStream) (T : ℕ)
    (tyR tyE ty : Ty) (rst en0 en1 : ℕ → Bool) (x y : ℕ → ℕ)
    (H : BcuReorderPrefix p ins T tyR tyE ty rst en0 en1 x y)
    (marker t : ℕ)
    (hr : ∀ s, marker ≤ s → s ≤ T → rst s=syncImpulse marker s)
    (hm : marker+1≤t) (ht : t≤T) :
    (bcurAt (bcurCounter1 p ins T) T 0)[t]?.getD none=
      some ⟨{w:=p.FFTSize},bcuPhase p (syncImpulse marker) (fun _=>false) t⟩ := by
  rw [bcurCounter1_value p ins T tyR tyE ty rst en0 en1 x y H t ht,
    bcuPhase_history p rst en0 marker T t hr hm ht,
    bcuPhase_sync p ha (syncImpulse marker) en0 t]
  simp [bcuPhase,ha]

/-- The post-marker second selector uses exactly the same half-frame phase,
now relative to the first reorder's later reset marker. -/
theorem bcurSelector1_history_frame (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize)
    (ha : p.async=false) (ins : Array BcuStream) (T : ℕ)
    (tyR tyE ty : Ty) (rst en0 en1 : ℕ → Bool) (x y : ℕ → ℕ)
    (H : BcuReorderPrefix p ins T tyR tyE ty rst en0 en1 x y)
    (marker j : ℕ)
    (hr : ∀ s, marker ≤ s → s ≤ T → rst s=syncImpulse marker s)
    (ht : marker+1+j≤T) :
    (bcurAt (bcurConv ins T (bcurRel ins T (bcurConstant p ins T) (bcurCounter1 p ins T)))
      T 0)[marker+1+j]?.getD none=
      some ⟨{w:=1},(j%2^p.FFTSize)/2^(p.FFTSize-1)⟩ := by
  rw [bcurSelector1_history p hn ha ins T tyR tyE ty rst en0 en1 x y H
      marker (marker+1+j) hr (by omega) ht,
    bcuSelect_impulse_after p hn ha]

/-- The second physical barrel makes the matching late selector choice,
preserving both actual reorder data streams and their original one-cycle tag. -/
theorem bcurBarrel1_data_history (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize)
    (ha : p.async=false) (ins : Array BcuStream) (T : ℕ)
    (tyR tyE ty : Ty) (rst en0 en1 : ℕ → Bool) (x y : ℕ → ℕ)
    (H : BcuReorderPrefix p ins T tyR tyE ty rst en0 en1 x y)
    (marker t : ℕ)
    (hr : ∀ s, marker ≤ s → s ≤ T → rst s=syncImpulse marker s)
    (q : Bool) (hm : marker+2 ≤ t) (ht : t≤T) :
    (bcurAt (bcurBarrel1 p ins T) T (if q then 2 else 1))[t]?.getD none=
      some ⟨ty,bcuBarrelBits p (syncImpulse marker) (fun _=>false) x y q t⟩ := by
  rw [bcurBarrel1_data p hn ins T tyR tyE ty rst en0 en1 x y H q t ht,
    bcuBarrelBits_history p rst en0 x y q marker T t hr hm ht,
    bcuBarrelBits_sync_enable p ha (syncImpulse marker) en0 x y q t]

end Casper.Blocks
