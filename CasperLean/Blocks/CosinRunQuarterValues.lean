/- Registered low-address, reflected-address and sign paths of the actual quarter-cycle child. -/
import CasperLean.Blocks.CosinRunQuarterArithmetic

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def cosinRunQuarterReflection (p : CosinP) (x : ℕ) : ℕ :=
  2^(p.tableBits-1)-cosinRunQuarterLow p x

def cosinRunQuarterSelected (p : CosinP) (q : Bool) (x : ℕ) : ℕ :=
  if cosinRunQuarterBackwardsBit p q x=0 then cosinRunQuarterLow p x else cosinRunQuarterReflection p x

/-- The source converter clips its reflected one-past-end address to the last table entry. -/
def cosinRunQuarterAddress (p : CosinP) (q : Bool) (x : ℕ) : ℕ :=
  min (cosinRunQuarterSelected p q x) (2^(p.tableBits-1)-1)

variable (p : CosinP) (q : Bool) (ins : Array (Array (Option TV))) (T : ℕ)
  (hb : 2≤p.tableBits)

include hb in
theorem cosinRunQuarterEndpoint_value (t : ℕ) (ht : t≤T) :
    ((cosinRunQuarterEndpoint p q ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=p.tableBits},2^(p.tableBits-1)⟩ := by
  have hw : p.tableBits-1+1=p.tableBits := by omega
  have h := run_comb_delayed ins T
    (.constant {w:=p.tableBits} (2^(p.tableBits-1)) (toString (2^(p.tableBits-1):ℕ))) []
    rfl rfl (by intro n h; cases h) (fun _ => []) {w:=p.tableBits} (fun _ => 2^(p.tableBits-1))
    (by intro s _; rfl)
    (by intro s _; simpa [hw] using cosinRunQuarter_endpoint_comb (p.tableBits-1)) t ht
  simpa [cosinRunQuarterEndpoint,cosinRunQuarterPrims,Prim.latency,delayed] using h

variable (x : ℕ → ℕ) (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=p.tableBits},x s⟩)
include hb hx

theorem cosinRunQuarterAddDelay_value (t : ℕ) (ht : t≤T) :
    ((cosinRunQuarterAddDelay p q ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=p.tableBits-1},delayed p.addLatency 0 (fun s => cosinRunQuarterLow p (x s)) t⟩ := by
  unfold cosinRunQuarterAddDelay
  apply cosinRunDelay_value (ht:=ht)
  intro s hs
  simpa [cosinRunAt,run_sample_default] using cosinRunQuarterSlice_value p q ins T x hx hb s hs

theorem cosinRunQuarterSelectDelay_value (t : ℕ) (ht : t≤T) :
    ((cosinRunQuarterSelectDelay p q ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=1,bool:=true},delayed p.addLatency 0 (fun s => cosinRunQuarterBackwardsBit p q (x s)) t⟩ := by
  unfold cosinRunQuarterSelectDelay
  apply cosinRunDelay_value (ht:=ht)
  intro s hs
  simpa [cosinRunAt,run_sample_default] using cosinRunQuarterBackwards_value p q ins T x hx hb s hs

theorem cosinRunQuarterReflected_value (t : ℕ) (ht : t≤T) :
    ((cosinRunQuarterReflected p q ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=p.tableBits},delayed p.addLatency 0 (fun s => cosinRunQuarterReflection p (x s)) t⟩ := by
  have hw : p.tableBits-1+1=p.tableBits := by omega
  have hi (s : ℕ) (hs : s≤T) :
      (cosinRunAt (cosinRunQuarterEndpoint p q ins T) T 0)[s]?.getD none=
        some ⟨{w:=p.tableBits},2^(p.tableBits-1)⟩ := by
    simpa [cosinRunAt,run_sample_default] using cosinRunQuarterEndpoint_value p q ins T hb s hs
  have hj (s : ℕ) (hs : s≤T) :
      (cosinRunAt (cosinRunQuarterSlice p q ins T) T 0)[s]?.getD none=
        some ⟨{w:=p.tableBits-1},cosinRunQuarterLow p (x s)⟩ := by
    simpa [cosinRunAt,run_sample_default] using cosinRunQuarterSlice_value p q ins T x hx hb s hs
  have hc (s : ℕ) (_hs : s≤T) :
      (acAddSub true p.tableBits p.addLatency).evalComb
        [⟨{w:=p.tableBits},2^(p.tableBits-1)⟩,⟨{w:=p.tableBits-1},cosinRunQuarterLow p (x s)⟩]=
      some ⟨{w:=p.tableBits},cosinRunQuarterReflection p (x s)⟩ := by
    simpa [hw,cosinRunQuarterReflection] using
      cosinRunQuarter_reflect_comb (p.tableBits-1) (cosinRunQuarterLow p (x s)) p.addLatency
        (Nat.mod_lt _ (by positivity))
  have h := run_binary_delayed ins T (acAddSub true p.tableBits p.addLatency)
    (cosinRunAt (cosinRunQuarterEndpoint p q ins T) T 0) (cosinRunAt (cosinRunQuarterSlice p q ins T) T 0)
    rfl rfl (by intro n h; cases h)
    (fun _ => ⟨{w:=p.tableBits},2^(p.tableBits-1)⟩)
    (fun s => ⟨{w:=p.tableBits-1},cosinRunQuarterLow p (x s)⟩)
    {w:=p.tableBits} (fun s => cosinRunQuarterReflection p (x s)) hi hj hc t ht
  exact h

theorem cosinRunQuarterFlag_value (t : ℕ) (ht : t≤T) :
    ((cosinRunQuarterFlag p q ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=1,bool:=true},delayed (cosinRunAddressLatency p) 0
        (fun s => cosinRunQuarterFlagBit p q (x s)) t⟩ := by
  unfold cosinRunQuarterFlag
  apply cosinRunDelay_value (ht:=ht)
  intro s hs
  simpa [cosinRunAt,run_sample_default] using cosinRunQuarterInvert_value p q ins T x hx hb s hs

omit hb hx x in
theorem cosinRunQuarterMisc_value (ty : Ty) (y : ℕ → ℕ)
    (hy : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨ty,y s⟩) (t : ℕ) (ht : t≤T) :
    ((cosinRunQuarterMisc p q ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨ty,delayed (cosinRunAddressLatency p) 0 y t⟩ := by
  have h := cosinRunDelay_value ins T (p.muxLatency+p.addLatency+p.convLatency) true
    (cosinRunInput ins T 1) ty y
    (fun s hs => by rw [cosinRunInput_value ins T 1 s hs]; exact hy s hs) t ht
  simpa [cosinRunQuarterMisc,cosinRunQuarterPrims,cosinRunAddressLatency,Nat.add_comm,Nat.add_left_comm] using h

end Casper.Blocks
