/- Exact typed address-pipeline values; no replacement of ROM contents or source startup. -/
import CasperLean.Blocks.CosinRunDirectProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Actual ordinary delay, for either source storage implementation flag. -/
theorem cosinRunDelay_value (ins : Array (Array (Option TV))) (T L : ℕ) (reg : Bool)
    (src : Array (Option TV)) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T, src[s]?.getD none=some ⟨ty,x s⟩) (t : ℕ) (ht : t≤T) :
    ((runBlockStreams ins T (.delay L reg) [src])[0]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed L 0 x t⟩ := by
  by_cases hl : L≤t
  · simp [runBlockStreams,show t<T+1 by omega,hx t ht,hx (t-L) (by omega),delayed,hl]
  · simp [runBlockStreams,show t<T+1 by omega,hx t ht,delayed,hl]

theorem cosinRunInput_value (ins : Array (Array (Option TV))) (T k t : ℕ) (ht : t≤T) :
    (cosinRunInput ins T k)[t]?.getD none=(ins[k]?.bind (·[t]?)).getD none := by
  simp [cosinRunInput,show t<T+1 by omega]

private theorem csd_convert_comb (w x L : ℕ) (hx : x<2^w) :
    (Prim.xconvert .unsigned w 0 .truncate .saturate L).evalComb [⟨{w:=w},x⟩] = some ⟨{w:=w},x⟩ := by
  have h0 : (0:ℤ)≤x := by positivity
  have h1 : (x:ℤ)<2^w := by exact_mod_cast hx
  simp [Prim.evalComb,TV.val,ofBits,requant,fit,lo,hi,min_eq_right (by omega : (x:ℤ)≤2^w-1),
    toBits,Int.emod_eq_of_lt h0 h1]

variable (p : CosinP) (ins : Array (Array (Option TV))) (T : ℕ) (x : ℕ → ℕ)
  (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=p.tableBits},x s⟩)
include hx

/-- Low-field slicing masks unrestricted raw addresses before the saturating converter. -/
theorem cosinRunDirectSlice_value (t : ℕ) (ht : t≤T) :
    ((cosinRunDirectSlice p ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.tableBits},x t % 2^p.tableBits⟩ := by
  unfold cosinRunDirectSlice
  simp [cosinRunDirectPrims,runBlockStreams,Prim.stateful,Prim.latency,
    show t<T+1 by omega,cosinRunInput,hx t ht,Prim.evalComb,Prim.sliceTy]

theorem cosinRunDirectAddDelay_value (t : ℕ) (ht : t≤T) :
    ((cosinRunDirectAddDelay p ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.tableBits},delayed p.addLatency 0 (fun s => x s % 2^p.tableBits) t⟩ := by
  unfold cosinRunDirectAddDelay
  apply cosinRunDelay_value (ht:=ht)
  intro s hs
  simpa [cosinRunAt,run_sample_default] using cosinRunDirectSlice_value p ins T x hx s hs

theorem cosinRunDirectMuxDelay_value (t : ℕ) (ht : t≤T) :
    ((cosinRunDirectMuxDelay p ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.tableBits},delayed (p.addLatency+p.muxLatency) 0 (fun s => x s % 2^p.tableBits) t⟩ := by
  have hi (s : ℕ) (hs : s≤T) :
      (cosinRunAt (cosinRunDirectAddDelay p ins T) T 0)[s]?.getD none =
        some ⟨{w:=p.tableBits},delayed p.addLatency 0 (fun s => x s % 2^p.tableBits) s⟩ := by
    simpa [cosinRunAt,run_sample_default] using cosinRunDirectAddDelay_value p ins T x hx s hs
  simpa [cosinRunDirectMuxDelay,cosinRunDirectPrims,delayed_delayed,Nat.add_comm] using
    cosinRunDelay_value ins T p.muxLatency true _ {w:=p.tableBits}
      (delayed p.addLatency 0 (fun s => x s % 2^p.tableBits)) hi t ht

theorem cosinRunDirectConvert_value (t : ℕ) (ht : t≤T) :
    ((cosinRunDirectConvert p ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.tableBits},delayed (cosinRunAddressLatency p) 0 (fun s => x s % 2^p.tableBits) t⟩ := by
  let z := delayed (p.addLatency+p.muxLatency) 0 (fun s => x s % 2^p.tableBits)
  have hi (s : ℕ) (hs : s≤T) :
      (cosinRunAt (cosinRunDirectMuxDelay p ins T) T 0)[s]?.getD none = some ⟨{w:=p.tableBits},z s⟩ := by
    simpa [cosinRunAt,run_sample_default,z] using cosinRunDirectMuxDelay_value p ins T x hx s hs
  have hc (s : ℕ) (_hs : s≤T) :
      (Prim.xconvert .unsigned p.tableBits 0 .truncate .saturate p.convLatency).evalComb
        [⟨{w:=p.tableBits},z s⟩]=some ⟨{w:=p.tableBits},z s⟩ := by
    apply csd_convert_comb
    unfold z delayed
    split_ifs
    · exact Nat.mod_lt _ (by positivity)
    · positivity
  have h := run_unary_delayed ins T (.xconvert .unsigned p.tableBits 0 .truncate .saturate p.convLatency)
    (cosinRunAt (cosinRunDirectMuxDelay p ins T) T 0) rfl rfl (by intro n h; cases h)
    (fun s => ⟨{w:=p.tableBits},z s⟩) {w:=p.tableBits} z hi hc t ht
  simpa [cosinRunDirectConvert,cosinRunDirectPrims,Prim.latency,z,delayed_delayed,
    cosinRunAddressLatency,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h

omit hx x in
/-- The direct path emits a false negate flag even if the address is absent. -/
theorem cosinRunDirectConst_value (t : ℕ) (ht : t≤T) :
    ((cosinRunDirectConst p ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=1,bool:=true},0⟩ := by
  simp [cosinRunDirectConst,cosinRunDirectPrims,runBlockStreams,Prim.stateful,Prim.latency,
    Prim.evalComb,fit,lo,hi,toBits,show t<T+1 by omega]

omit hx x in
theorem cosinRunDirectMisc_value (ty : Ty) (y : ℕ → ℕ)
    (hy : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨ty,y s⟩) (t : ℕ) (ht : t≤T) :
    ((cosinRunDirectMisc p ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed (cosinRunAddressLatency p) 0 y t⟩ := by
  have h := cosinRunDelay_value ins T (p.muxLatency+p.addLatency+p.convLatency) true
    (cosinRunInput ins T 1) ty y
    (fun s hs => by rw [cosinRunInput_value ins T 1 s hs]; exact hy s hs) t ht
  simpa [cosinRunDirectMisc,cosinRunDirectPrims,cosinRunAddressLatency,Nat.add_comm,Nat.add_left_comm] using h

end Casper.Blocks
