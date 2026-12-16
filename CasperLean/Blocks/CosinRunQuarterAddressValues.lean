/- Actual reflected mux and saturating-converter address timing, including endpoints. -/
import CasperLean.Blocks.CosinRunQuarterValues

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

private theorem csq_low_lt (p : CosinP) (hb : 2≤p.tableBits) (x : ℕ) :
    cosinRunQuarterLow p x<2^p.tableBits := by
  have hm : cosinRunQuarterLow p x<2^(p.tableBits-1) := Nat.mod_lt _ (by positivity)
  have hw : p.tableBits=p.tableBits-1+1 := by omega
  conv_rhs => rw [hw,pow_succ]
  omega

private theorem csq_reflected_lt (p : CosinP) (hb : 2≤p.tableBits) (x : ℕ) :
    cosinRunQuarterReflection p x<2^p.tableBits := by
  have hp : 0<2^(p.tableBits-1) := by positivity
  have hw : p.tableBits=p.tableBits-1+1 := by omega
  unfold cosinRunQuarterReflection
  conv_rhs => rw [hw,pow_succ]
  omega

variable (p : CosinP) (q : Bool) (ins : Array (Array (Option TV))) (T : ℕ)
  (hb : 2≤p.tableBits) (x : ℕ → ℕ)
  (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=p.tableBits},x s⟩)
include hb hx

theorem cosinRunQuarterMux_value (t : ℕ) (ht : t≤T) :
    ((cosinRunQuarterMux p q ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=p.tableBits},delayed (p.addLatency+p.muxLatency) 0
        (fun s => cosinRunQuarterSelected p q (x s)) t⟩ := by
  have hw : p.tableBits-1+1=p.tableBits := by omega
  have hg (s : ℕ) (hs : s≤T) :
      (cosinRunAt (cosinRunQuarterSelectDelay p q ins T) T 0)[s]?.getD none=
        some ⟨{w:=1,bool:=true},delayed p.addLatency 0 (fun u => cosinRunQuarterBackwardsBit p q (x u)) s⟩ := by
    simpa [cosinRunAt,run_sample_default] using cosinRunQuarterSelectDelay_value p q ins T hb x hx s hs
  have ha (s : ℕ) (hs : s≤T) :
      (cosinRunAt (cosinRunQuarterAddDelay p q ins T) T 0)[s]?.getD none=
        some ⟨{w:=p.tableBits-1},delayed p.addLatency 0 (fun u => cosinRunQuarterLow p (x u)) s⟩ := by
    simpa [cosinRunAt,run_sample_default] using cosinRunQuarterAddDelay_value p q ins T hb x hx s hs
  have hr (s : ℕ) (hs : s≤T) :
      (cosinRunAt (cosinRunQuarterReflected p q ins T) T 0)[s]?.getD none=
        some ⟨{w:=p.tableBits},delayed p.addLatency 0 (fun u => cosinRunQuarterReflection p (x u)) s⟩ := by
    simpa [cosinRunAt,run_sample_default] using cosinRunQuarterReflected_value p q ins T hb x hx s hs
  have hc (s : ℕ) (_hs : s≤T) :
      (Prim.mux 2 p.muxLatency).evalComb
        [⟨{w:=1,bool:=true},delayed p.addLatency 0 (fun u => cosinRunQuarterBackwardsBit p q (x u)) s⟩,
         ⟨{w:=p.tableBits-1},delayed p.addLatency 0 (fun u => cosinRunQuarterLow p (x u)) s⟩,
         ⟨{w:=p.tableBits},delayed p.addLatency 0 (fun u => cosinRunQuarterReflection p (x u)) s⟩] =
        some ⟨{w:=p.tableBits},delayed p.addLatency 0 (fun u => cosinRunQuarterSelected p q (x u)) s⟩ := by
    by_cases hl : p.addLatency ≤ s
    · simpa [delayed,hl,hw,cosinRunQuarterSelected] using
        cosinRunQuarter_mux_comb (p.tableBits-1) (cosinRunQuarterLow p (x (s-p.addLatency)))
          (cosinRunQuarterReflection p (x (s-p.addLatency)))
          (cosinRunQuarterBackwardsBit p q (x (s-p.addLatency))) p.muxLatency
          (by simpa [hw] using csq_low_lt p hb (x (s-p.addLatency)))
          (by simpa [hw] using csq_reflected_lt p hb (x (s-p.addLatency)))
          (Nat.mod_lt _ (by decide))
    · simpa [delayed,hl,hw] using cosinRunQuarter_mux_comb (p.tableBits-1) 0 0 0 p.muxLatency
        (by positivity) (by positivity) (by decide)
  have h := run_comb_delayed ins T (.mux 2 p.muxLatency)
    [cosinRunAt (cosinRunQuarterSelectDelay p q ins T) T 0,
     cosinRunAt (cosinRunQuarterAddDelay p q ins T) T 0,
     cosinRunAt (cosinRunQuarterReflected p q ins T) T 0] rfl rfl (by intro n h; cases h)
    (fun s => [⟨{w:=1,bool:=true},delayed p.addLatency 0 (fun u => cosinRunQuarterBackwardsBit p q (x u)) s⟩,
      ⟨{w:=p.tableBits-1},delayed p.addLatency 0 (fun u => cosinRunQuarterLow p (x u)) s⟩,
      ⟨{w:=p.tableBits},delayed p.addLatency 0 (fun u => cosinRunQuarterReflection p (x u)) s⟩])
    {w:=p.tableBits} (delayed p.addLatency 0 (fun u => cosinRunQuarterSelected p q (x u)))
    (by intro s hs; simp [hg s hs,ha s hs,hr s hs]) hc t ht
  simpa [cosinRunQuarterMux,cosinRunQuarterPrims,Prim.latency,delayed_delayed,Nat.add_comm] using h

theorem cosinRunQuarterConvert_value (t : ℕ) (ht : t≤T) :
    ((cosinRunQuarterConvert p q ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=p.tableBits-1},delayed (cosinRunAddressLatency p) 0
        (fun s => cosinRunQuarterAddress p q (x s)) t⟩ := by
  have hw : p.tableBits-1+1=p.tableBits := by omega
  let z := delayed (p.addLatency+p.muxLatency) 0 (fun s => cosinRunQuarterSelected p q (x s))
  let y := delayed (p.addLatency+p.muxLatency) 0 (fun s => cosinRunQuarterAddress p q (x s))
  have hi (s : ℕ) (hs : s≤T) :
      (cosinRunAt (cosinRunQuarterMux p q ins T) T 0)[s]?.getD none=some ⟨{w:=p.tableBits},z s⟩ := by
    simpa [z,cosinRunAt,run_sample_default] using cosinRunQuarterMux_value p q ins T hb x hx s hs
  have hc (s : ℕ) (_hs : s≤T) :
      (Prim.xconvert .unsigned (p.tableBits-1) 0 .truncate .saturate p.convLatency).evalComb
        [⟨{w:=p.tableBits},z s⟩]=some ⟨{w:=p.tableBits-1},y s⟩ := by
    have h := cosinRunQuarter_convert_comb (p.tableBits-1) (z s) p.convLatency
    by_cases hl : p.addLatency+p.muxLatency ≤ s <;>
      simpa [hw,z,y,delayed,hl,cosinRunQuarterAddress] using h
  have h := run_unary_delayed ins T
    (.xconvert .unsigned (p.tableBits-1) 0 .truncate .saturate p.convLatency)
    (cosinRunAt (cosinRunQuarterMux p q ins T) T 0) rfl rfl (by intro n h; cases h)
    (fun s => ⟨{w:=p.tableBits},z s⟩) {w:=p.tableBits-1} y hi hc t ht
  simpa [cosinRunQuarterConvert,cosinRunQuarterPrims,Prim.latency,y,delayed_delayed,
    cosinRunAddressLatency,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

omit hb hx x ins T in
theorem cosinRunQuarterAddress_bound (theta : ℕ) :
    cosinRunQuarterAddress p q theta<2^(p.tableBits-1) := by
  unfold cosinRunQuarterAddress
  have hp : 0<2^(p.tableBits-1) := by positivity
  omega

omit hb hx x ins T in
/-- The reflected endpoint is clipped to the final stored sample, not replaced by an ideal endpoint. -/
theorem cosinRunQuarterAddress_endpoint (theta : ℕ)
    (hlow : cosinRunQuarterLow p theta=0) (hback : cosinRunQuarterBackwardsBit p q theta=1) :
    cosinRunQuarterAddress p q theta=2^(p.tableBits-1)-1 := by
  simp [cosinRunQuarterAddress,cosinRunQuarterSelected,hback,cosinRunQuarterReflection,hlow]

omit hb hx x ins T q in
/-- At zero theta the cosine path requests the clipped endpoint of the stored sine quadrant. -/
theorem cosinRunQuarterAddress_cos_zero :
    cosinRunQuarterAddress p false 0=2^(p.tableBits-1)-1 := by
  apply cosinRunQuarterAddress_endpoint
  · simp [cosinRunQuarterLow]
  · simp [cosinRunQuarterBackwardsBit,cosinRunQuarterShifted]

end Casper.Blocks
