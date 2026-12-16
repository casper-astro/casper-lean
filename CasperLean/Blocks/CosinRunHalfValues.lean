/- Exact register alignment of the half-cycle address and sign-control paths. -/
import CasperLean.Blocks.CosinRunHalfInputs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

private theorem csh_convert_comb (w x L : ℕ) (hx : x<2^w) :
    (Prim.xconvert .unsigned w 0 .truncate .saturate L).evalComb [⟨{w:=w},x⟩] = some ⟨{w:=w},x⟩ := by
  have h0 : (0:ℤ)≤x := by positivity
  have h1 : (x:ℤ)<2^w := by exact_mod_cast hx
  simp [Prim.evalComb,TV.val,ofBits,requant,fit,lo,hi,min_eq_right (by omega : (x:ℤ)≤2^w-1),
    toBits,Int.emod_eq_of_lt h0 h1]

variable (p : CosinP) (q : Bool) (ins : Array (Array (Option TV))) (T : ℕ)
  (x : ℕ → ℕ) (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=p.tableBits},x s⟩)
  (hb : 2≤p.tableBits)
include hx hb

theorem cosinRunHalfAddDelay_value (t : ℕ) (ht : t≤T) :
    ((cosinRunHalfAddDelay p q ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.tableBits},delayed p.addLatency 0 (fun s => cosinRunHalfAddress p q (x s)) t⟩ := by
  unfold cosinRunHalfAddDelay
  apply cosinRunDelay_value (ht:=ht)
  intro s hs
  simpa [cosinRunAt,run_sample_default] using cosinRunHalfSlice_value p q ins T x hx hb s hs

theorem cosinRunHalfMuxDelay_value (t : ℕ) (ht : t≤T) :
    ((cosinRunHalfMuxDelay p q ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.tableBits},delayed (p.addLatency+p.muxLatency) 0 (fun s => cosinRunHalfAddress p q (x s)) t⟩ := by
  have hi (s : ℕ) (hs : s≤T) :
      (cosinRunAt (cosinRunHalfAddDelay p q ins T) T 0)[s]?.getD none =
        some ⟨{w:=p.tableBits},delayed p.addLatency 0 (fun s => cosinRunHalfAddress p q (x s)) s⟩ := by
    simpa [cosinRunAt,run_sample_default] using cosinRunHalfAddDelay_value p q ins T x hx hb s hs
  simpa [cosinRunHalfMuxDelay,cosinRunHalfPrims,delayed_delayed,Nat.add_comm] using
    cosinRunDelay_value ins T p.muxLatency true _ {w:=p.tableBits}
      (delayed p.addLatency 0 (fun s => cosinRunHalfAddress p q (x s))) hi t ht

theorem cosinRunHalfConvert_value (t : ℕ) (ht : t≤T) :
    ((cosinRunHalfConvert p q ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.tableBits},delayed (cosinRunAddressLatency p) 0 (fun s => cosinRunHalfAddress p q (x s)) t⟩ := by
  let z := delayed (p.addLatency+p.muxLatency) 0 (fun s => cosinRunHalfAddress p q (x s))
  have hi (s : ℕ) (hs : s≤T) :
      (cosinRunAt (cosinRunHalfMuxDelay p q ins T) T 0)[s]?.getD none = some ⟨{w:=p.tableBits},z s⟩ := by
    simpa [cosinRunAt,run_sample_default,z] using cosinRunHalfMuxDelay_value p q ins T x hx hb s hs
  have hc (s : ℕ) (_hs : s≤T) :
      (Prim.xconvert .unsigned p.tableBits 0 .truncate .saturate p.convLatency).evalComb
        [⟨{w:=p.tableBits},z s⟩]=some ⟨{w:=p.tableBits},z s⟩ := by
    apply csh_convert_comb
    unfold z delayed
    split_ifs
    · exact Nat.mod_lt _ (by positivity)
    · positivity
  have h := run_unary_delayed ins T (.xconvert .unsigned p.tableBits 0 .truncate .saturate p.convLatency)
    (cosinRunAt (cosinRunHalfMuxDelay p q ins T) T 0) rfl rfl (by intro n h; cases h)
    (fun s => ⟨{w:=p.tableBits},z s⟩) {w:=p.tableBits} z hi hc t ht
  simpa [cosinRunHalfConvert,cosinRunHalfPrims,Prim.latency,z,delayed_delayed,
    cosinRunAddressLatency,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h

theorem cosinRunHalfFlag_value (t : ℕ) (ht : t≤T) :
    ((cosinRunHalfFlag p q ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=1,bool:=true},delayed (cosinRunAddressLatency p) 0
        (fun s => cosinRunHalfFlagBit p q (x s)) t⟩ := by
  unfold cosinRunHalfFlag
  apply cosinRunDelay_value (ht:=ht)
  intro s hs
  simpa [cosinRunAt,run_sample_default] using cosinRunHalfInvert_value p q ins T x hx hb s hs

omit hx x hb in
theorem cosinRunHalfMisc_value (ty : Ty) (y : ℕ → ℕ)
    (hy : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨ty,y s⟩) (t : ℕ) (ht : t≤T) :
    ((cosinRunHalfMisc p q ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed (cosinRunAddressLatency p) 0 y t⟩ := by
  have h := cosinRunDelay_value ins T (p.muxLatency+p.addLatency+p.convLatency) true
    (cosinRunInput ins T 1) ty y
    (fun s hs => by rw [cosinRunInput_value ins T 1 s hs]; exact hy s hs) t ht
  simpa [cosinRunHalfMisc,cosinRunHalfPrims,cosinRunAddressLatency,Nat.add_comm,Nat.add_left_comm] using h

end Casper.Blocks
