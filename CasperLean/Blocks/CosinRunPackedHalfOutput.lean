/- Public source-faithful packed half-cycle lookup, startup and output contracts. -/
import CasperLean.Blocks.CosinRunPackedHalfTiming
import CasperLean.Blocks.CosinRunPackedHalfMisc

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

variable (p : CosinP) (h : CosinRunPackedHalf p) (hbits : 2≤p.tableBits)
  (hb : p.bram="BRAM" ∨ p.bram="distributed RAM")
  (h0 : p.output0="cos") (h1 : p.output1="-sin")
  (fuel T : ℕ) (ins : Array (Array (Option TV))) (theta : ℕ → ℕ)
  (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=p.tableBits},theta s⟩)
include h hbits hb h0 h1 hx

/-- Raw theta remains unrestricted; its actual translated sign bit is retained. -/
theorem cosinRunPackedHalf_sem_value_after (q t : ℕ) (hq : q<2) (ht : t≤T) (hl : cosinLatency p≤t) :
    ((Netlist.sem fuel (cosin p) ins T)[q]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},cosinRunPackedHalfLookup p q (theta (t-cosinLatency p))⟩ := by
  rw [cosinRunPackedHalf_sem_value p hbits h0 h1 ins T theta hx h hb fuel q t hq ht,
    cosinRunPackedHalfData_after p q theta t hl]

/-- On fitted theta, settled outputs are exactly the original generated half-cycle ROM entries. -/
theorem cosinRunPackedHalf_sem_value_fitted_after
    (hfit : ∀ s≤T, theta s<2^p.tableBits) (q t : ℕ) (hq : q<2) (ht : t≤T) (hl : cosinLatency p≤t) :
    ((Netlist.sem fuel (cosin p) ins T)[q]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},d2u p.nBits p.binPt
        (genVal (if q=0 then p.output0 else p.output1) p.phase (p.tableBits+1)
          (theta (t-cosinLatency p)))⟩ := by
  rw [cosinRunPackedHalf_sem_value_after p h hbits hb h0 h1 fuel T ins theta hx q t hq ht hl,
    cosinRunPackedHalfLookup_fitted p hbits q _ hq (hfit _ (by omega))]

theorem cosinRunPackedHalf_sem_startup (q t : ℕ) (hq : q<2) (ht : t≤T)
    (hl : t<p.bramLatency+p.negLatency+p.muxLatency) :
    ((Netlist.sem fuel (cosin p) ins T)[q]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},0⟩ := by
  rw [cosinRunPackedHalf_sem_value p hbits h0 h1 ins T theta hx h hb fuel q t hq ht,
    cosinRunPackedHalfData_startup p q theta t hl]

theorem cosinRunPackedHalf_sem_entry_zero (q t : ℕ) (hq : q<2) (ht : t≤T)
    (hlo : p.bramLatency+p.negLatency+p.muxLatency≤t) (hhi : t<cosinLatency p) :
    ((Netlist.sem fuel (cosin p) ins T)[q]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},d2u p.nBits p.binPt
        (genVal (if q=0 then p.output0 else p.output1) p.phase (p.tableBits+1) 0)⟩ := by
  rw [cosinRunPackedHalf_sem_value p hbits h0 h1 ins T theta hx h hb fuel q t hq ht,
    cosinRunPackedHalfData_entry_zero p q theta t hlo hhi,
    cosinRunPackedHalfComponent_rom p q 0 hq]

omit fuel T ins hx in
theorem cosinRunPackedHalf_out_value (inp : ℕ → ℕ → Option TV) (fuel q t : ℕ) (hq : q<2)
    (hx : ∀ s≤t, inp 1 s=some ⟨{w:=p.tableBits},theta s⟩)
    (nl : Netlist CS) (hg : cosin p=.ok nl) :
    nl.out inp fuel (q+1) t =
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},cosinRunPackedHalfData p theta q t⟩ := by
  rw [cosinRunPackedHalf_eq p h hbits hb] at hg
  cases Except.ok.inj hg
  rw [cosinRunPackedHalfRaw_out]
  simp only [Nat.add_sub_cancel]
  apply cosinRunPackedHalfStreams_value p hbits h0 h1 (cosinRunPackedHalfOutInputs p inp t)
    t theta _ q t hq (Nat.le_refl t)
  intro s hs
  cases hm : p.misc <;> simp [cosinRunPackedHalfOutInputs,hm,show s<t+1 by omega,hx s hs]

omit fuel T ins hx in
theorem cosinRunPackedHalf_out_value_fitted_after (inp : ℕ → ℕ → Option TV) (fuel q t : ℕ)
    (hq : q<2) (hl : cosinLatency p≤t) (hfit : ∀ s≤t, theta s<2^p.tableBits)
    (hx : ∀ s≤t, inp 1 s=some ⟨{w:=p.tableBits},theta s⟩)
    (nl : Netlist CS) (hg : cosin p=.ok nl) :
    nl.out inp fuel (q+1) t =
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},d2u p.nBits p.binPt
        (genVal (if q=0 then p.output0 else p.output1) p.phase (p.tableBits+1)
          (theta (t-cosinLatency p)))⟩ := by
  rw [cosinRunPackedHalf_out_value p h hbits hb h0 h1 theta inp fuel q t hq hx nl hg,
    cosinRunPackedHalfData_after p q theta t hl,
    cosinRunPackedHalfLookup_fitted p hbits q _ hq (hfit _ (by omega))]

end Casper.Blocks
