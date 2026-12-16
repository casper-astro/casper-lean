/- Typed control-dependent execution of the actual cosin invert subsystem. -/
import CasperLean.Blocks.CosinRunInvertValues

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The source selects the saturated signed negation only when its Boolean flag is one. -/
def cosinRunInvertSelected (p : CosinP) (flag x : ℕ → ℕ) (t : ℕ) : ℕ :=
  if flag t=0 then x t else cosinRunInvertNegBits p x t

variable (p : CosinP) (ins : Array (Array (Option TV))) (T : ℕ)

theorem cosinRunInvertMux_control (flag x : ℕ → ℕ)
    (hf : ∀ s≤T, flag s<2)
    (hs : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=1,bool:=true},flag s⟩)
    (hx : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},x s⟩)
    (t : ℕ) (ht : t≤T) :
    ((cosinRunInvertMux p ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},delayed (p.negLatency+p.muxLatency) 0 (cosinRunInvertSelected p flag x) t⟩ := by
  have hsel (s : ℕ) (hst : s≤T) :
      (cosinRunAt (cosinRunInvertControl p ins T) T 0)[s]?.getD none=some ⟨{w:=1,bool:=true},delayed p.negLatency 0 flag s⟩ := by
    have h := cosinRunDelay_value ins T p.negLatency true (cosinRunInput ins T 0)
      {w:=1,bool:=true} flag
      (fun u hu => by rw [cosinRunInput_value ins T 0 u hu]; exact hs u hu) s hst
    simpa [cosinRunInvertControl,cosinRunAt,run_sample_default] using h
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
  have hc (s : ℕ) (hst : s≤T) :
      (Prim.mux 2 p.muxLatency).evalComb
        [⟨{w:=1,bool:=true},delayed p.negLatency 0 flag s⟩,
         ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},delayed p.negLatency 0 x s⟩,
         ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},delayed p.negLatency 0 (cosinRunInvertNegBits p x) s⟩] =
        some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},
          delayed p.negLatency 0 (cosinRunInvertSelected p flag x) s⟩ := by
    by_cases hl : p.negLatency ≤ s
    · have hff := hf (s-p.negLatency) (by omega)
      have hfCases : flag (s-p.negLatency)=0 ∨ flag (s-p.negLatency)=1 := by omega
      rcases hfCases with hf0 | hf1
      · simp [Prim.evalComb,delayed,hl,hf0,cosinRunInvertSelected]
      · simp [Prim.evalComb,delayed,hl,hf1,cosinRunInvertSelected]
    · simp [Prim.evalComb,delayed,hl]
  have h := run_comb_delayed ins T (.mux 2 p.muxLatency)
    [cosinRunAt (cosinRunInvertControl p ins T) T 0,
      cosinRunAt (cosinRunInvertData p ins T) T 0,cosinRunAt (cosinRunInvertNeg p ins T) T 0]
    rfl rfl (by intro n h; cases h)
    (fun s => [⟨{w:=1,bool:=true},delayed p.negLatency 0 flag s⟩,
      ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},delayed p.negLatency 0 x s⟩,
      ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},delayed p.negLatency 0 (cosinRunInvertNegBits p x) s⟩])
    {w:=p.nBits,arith:=.signed,bp:=p.binPt} (delayed p.negLatency 0 (cosinRunInvertSelected p flag x))
    (by intro s hst; simp [hsel s hst,hdata s hst,hneg s hst])
    hc t ht
  simpa [cosinRunInvertMux,Prim.latency,delayed_delayed,Nat.add_comm] using h

/-- First output of the actual child, including both ordinary data and saturated negation. -/
theorem cosinRunInvert_sem_control (fuel : ℕ) (flag x : ℕ → ℕ)
    (hf : ∀ s≤T, flag s<2)
    (hs : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=1,bool:=true},flag s⟩)
    (hx : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},x s⟩)
    (t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (.ok (invertNl p)) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},
        delayed (p.negLatency+p.muxLatency) 0 (cosinRunInvertSelected p flag x) t⟩ := by
  change (((invertNl p).run ins T)[0]?.bind (·[t]?)).getD none = _
  rw [cosinRunInvert_run]
  simpa [cosinRunInvertStreams,cosinRunAt,run_sample_default] using
    cosinRunInvertMux_control p ins T flag x hf hs hx t ht

end Casper.Blocks
