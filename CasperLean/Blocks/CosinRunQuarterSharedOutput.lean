/- Public generated shared quarter-cycle lookup, startup, and physical-output contracts. -/
import CasperLean.Blocks.CosinRunQuarterSharedTiming
import CasperLean.Blocks.CosinRunQuarterSharedMisc

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

variable (p : CosinP) (dist : Bool) (h : CosinRunQuarterShared p) (hbits : 2≤p.tableBits)
  (hb : p.bram=if dist then "distributed RAM" else "BRAM")
  (h0 : p.output0="cos") (h1 : p.output1="-sin")
  (fuel T : ℕ) (ins : Array (Array (Option TV))) (theta : ℕ → ℕ)
  (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=p.tableBits},theta s⟩)
include h hbits hb h0 h1 hx

/-- Settled outputs contain the exact stored source word with the source's saturating sign selection. -/
theorem cosinRunQuarterShared_sem_value_after (q : Bool) (t : ℕ) (ht : t≤T) (hl : cosinLatency p≤t) :
    ((Netlist.sem fuel (cosin p) ins T)[if q then 1 else 0]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},
        cosinRunQuarterSharedLookup p q (theta (t-cosinLatency p))⟩ := by
  rw [cosinRunQuarterShared_sem_value p dist hbits h0 h1 ins T theta hx h hb fuel q t ht,
    cosinRunQuarterSharedData_after p q theta t hl]

theorem cosinRunQuarterShared_sem_startup (q : Bool) (t : ℕ) (ht : t≤T)
    (hl : t<p.bramLatency+p.negLatency+p.muxLatency) :
    ((Netlist.sem fuel (cosin p) ins T)[if q then 1 else 0]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},0⟩ := by
  rw [cosinRunQuarterShared_sem_value p dist hbits h0 h1 ins T theta hx h hb fuel q t ht,
    cosinRunQuarterSharedData_startup p q theta t hl]

/-- Both outputs initially read sine entry zero after RAM/output fill and before address fill. -/
theorem cosinRunQuarterShared_sem_entry_zero (q : Bool) (t : ℕ) (ht : t≤T)
    (hlo : p.bramLatency+p.negLatency+p.muxLatency≤t) (hhi : t<cosinLatency p) :
    ((Netlist.sem fuel (cosin p) ins T)[if q then 1 else 0]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},cosinRunQuarterSharedWord p 0⟩ := by
  rw [cosinRunQuarterShared_sem_value p dist hbits h0 h1 ins T theta hx h hb fuel q t ht,
    cosinRunQuarterSharedData_entry_zero p q theta t hlo hhi]

omit fuel T ins hx in
theorem cosinRunQuarterShared_out_value (inp : ℕ → ℕ → Option TV) (fuel : ℕ) (q : Bool) (t : ℕ)
    (hx : ∀ s≤t, inp 1 s=some ⟨{w:=p.tableBits},theta s⟩)
    (nl : Netlist CS) (hg : cosin p=.ok nl) :
    nl.out inp fuel ((if q then 1 else 0)+1) t =
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},cosinRunQuarterSharedData p q theta t⟩ := by
  rw [cosinRunQuarterShared_eq p dist h hbits hb] at hg
  cases Except.ok.inj hg
  rw [cosinRunQuarterSharedRaw_out]
  simp only [Nat.add_sub_cancel]
  apply cosinRunQuarterSharedStreams_value p dist hbits h0 h1 (cosinRunQuarterSharedOutInputs p inp t)
    t theta _ q t (Nat.le_refl t)
  intro s hs
  cases hm : p.misc <;> simp [cosinRunQuarterSharedOutInputs,hm,show s<t+1 by omega,hx s hs]

omit fuel T ins hx in
theorem cosinRunQuarterShared_out_value_after (inp : ℕ → ℕ → Option TV) (fuel : ℕ) (q : Bool) (t : ℕ)
    (hl : cosinLatency p≤t) (hx : ∀ s≤t, inp 1 s=some ⟨{w:=p.tableBits},theta s⟩)
    (nl : Netlist CS) (hg : cosin p=.ok nl) :
    nl.out inp fuel ((if q then 1 else 0)+1) t =
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},
        cosinRunQuarterSharedLookup p q (theta (t-cosinLatency p))⟩ := by
  rw [cosinRunQuarterShared_out_value p dist h hbits hb h0 h1 theta inp fuel q t hx nl hg,
    cosinRunQuarterSharedData_after p q theta t hl]

end Casper.Blocks
