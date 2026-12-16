/- Typed direct-flag values of the actual cosin invert subsystem. -/
import CasperLean.Blocks.CosinRunInvertProofs
import CasperLean.Core.UserArithmeticProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def cosinRunInvertNegBits (p : CosinP) (x : ℕ → ℕ) (t : ℕ) : ℕ :=
  (negateValue p.nBits p.binPt .saturate ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},x t⟩).bits

variable (p : CosinP) (ins : Array (Array (Option TV))) (T : ℕ)

theorem cosinRunInvertNeg_value (x : ℕ → ℕ)
    (hx : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},x s⟩)
    (t : ℕ) (ht : t≤T) :
    ((cosinRunInvertNeg p ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},delayed p.negLatency 0 (cosinRunInvertNegBits p x) t⟩ := by
  unfold cosinRunInvertNeg
  apply run_unary_delayed ins T (.negate p.nBits p.binPt .saturate p.negLatency)
    (cosinRunInput ins T 1) rfl rfl (by intro n h; cases h)
    (fun s => ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},x s⟩)
    {w:=p.nBits,arith:=.signed,bp:=p.binPt} (cosinRunInvertNegBits p x) _ _ t ht
  · intro s hs
    rw [cosinRunInput_value ins T 1 s hs]
    exact hx s hs
  · intro s _
    rfl

/-- A false negate flag selects the ordinary data delay, while both mux inputs are still
computed by their actual primitive runners. No data fit assumption is needed. -/
theorem cosinRunInvertMux_value (x : ℕ → ℕ)
    (hs : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=1,bool:=true},0⟩)
    (hx : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},x s⟩)
    (t : ℕ) (ht : t≤T) :
    ((cosinRunInvertMux p ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},delayed (p.negLatency+p.muxLatency) 0 x t⟩ := by
  have hsel (s : ℕ) (hst : s≤T) :
      (cosinRunAt (cosinRunInvertControl p ins T) T 0)[s]?.getD none=some ⟨{w:=1,bool:=true},0⟩ := by
    have h := cosinRunDelay_value ins T p.negLatency true (cosinRunInput ins T 0)
      {w:=1,bool:=true} (fun _ => 0)
      (fun u hu => by rw [cosinRunInput_value ins T 0 u hu]; exact hs u hu) s hst
    simpa [cosinRunInvertControl,cosinRunAt,run_sample_default,delayed] using h
  have hdata (s : ℕ) (hst : s≤T) :
      (cosinRunAt (cosinRunInvertData p ins T) T 0)[s]?.getD none=
        some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},delayed p.negLatency 0 x s⟩ := by
    have h := cosinRunDelay_value ins T p.negLatency true (cosinRunInput ins T 1)
      {w:=p.nBits,arith:=.signed,bp:=p.binPt} x
      (fun u hu => by rw [cosinRunInput_value ins T 1 u hu]; exact hx u hu) s hst
    simpa [cosinRunInvertData,cosinRunAt,run_sample_default] using h
  have hneg (s : ℕ) (hst : s≤T) :
      (cosinRunAt (cosinRunInvertNeg p ins T) T 0)[s]?.getD none=
        some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},delayed p.negLatency 0 (cosinRunInvertNegBits p x) s⟩ := by
    simpa [cosinRunAt,run_sample_default] using cosinRunInvertNeg_value p ins T x hx s hst
  have h := run_comb_delayed ins T (.mux 2 p.muxLatency)
    [cosinRunAt (cosinRunInvertControl p ins T) T 0,
      cosinRunAt (cosinRunInvertData p ins T) T 0,cosinRunAt (cosinRunInvertNeg p ins T) T 0]
    rfl rfl (by intro n h; cases h)
    (fun s => [⟨{w:=1,bool:=true},0⟩,
      ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},delayed p.negLatency 0 x s⟩,
      ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},delayed p.negLatency 0 (cosinRunInvertNegBits p x) s⟩])
    {w:=p.nBits,arith:=.signed,bp:=p.binPt} (delayed p.negLatency 0 x)
    (by intro s hst; simp [hsel s hst,hdata s hst,hneg s hst])
    (by intro s _; simp [Prim.evalComb]) t ht
  simpa [cosinRunInvertMux,Prim.latency,delayed_delayed,Nat.add_comm] using h

theorem cosinRunInvertMisc_value (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩) (t : ℕ) (ht : t≤T) :
    ((cosinRunInvertMisc p ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed (p.negLatency+p.muxLatency) 0 x t⟩ := by
  have h := cosinRunDelay_value ins T (p.muxLatency+p.negLatency) true (cosinRunInput ins T 2) ty x
    (fun s hs => by rw [cosinRunInput_value ins T 2 s hs]; exact hx s hs) t ht
  simpa [cosinRunInvertMisc,Nat.add_comm] using h

/-- Physical first output of the actual source invert child for the direct-address flag. -/
theorem cosinRunInvert_sem_value (fuel : ℕ) (x : ℕ → ℕ)
    (hs : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=1,bool:=true},0⟩)
    (hx : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},x s⟩)
    (t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (.ok (invertNl p)) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},delayed (p.negLatency+p.muxLatency) 0 x t⟩ := by
  change (((invertNl p).run ins T)[0]?.bind (·[t]?)).getD none = _
  rw [cosinRunInvert_run]
  simpa [cosinRunInvertStreams,cosinRunAt,run_sample_default] using
    cosinRunInvertMux_value p ins T x hs hx t ht

theorem cosinRunInvert_sem_misc (fuel : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩) (t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (.ok (invertNl p)) ins T)[1]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed (p.negLatency+p.muxLatency) 0 x t⟩ := by
  change (((invertNl p).run ins T)[1]?.bind (·[t]?)).getD none = _
  rw [cosinRunInvert_run]
  simpa [cosinRunInvertStreams,cosinRunAt,run_sample_default] using
    cosinRunInvertMisc_value p ins T ty x hx t ht

end Casper.Blocks
