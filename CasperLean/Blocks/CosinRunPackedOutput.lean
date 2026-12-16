/- Public ROM-faithful lookup, startup, and output contracts. -/
import CasperLean.Blocks.CosinRunPackedTiming
import CasperLean.Blocks.CosinRunPackedMisc

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

variable (p : CosinP) (h : CosinRunPackedDirect p) (hbits : 3≤p.tableBits)
  (hb : p.bram="BRAM" ∨ p.bram="distributed RAM")
  (h0 : p.output0="cos") (h1 : p.output1="-sin")
  (fuel T : ℕ) (ins : Array (Array (Option TV))) (theta : ℕ → ℕ)
  (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=p.tableBits},theta s⟩)
include h hbits hb h0 h1 hx

/-- Settled generated outputs contain exactly the source's Float-generated quantized ROM words. -/
theorem cosinRunPacked_sem_value_after (q t : ℕ) (hq : q<2) (ht : t≤T) (hl : cosinLatency p≤t) :
    ((Netlist.sem fuel (cosin p) ins T)[q]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},d2u p.nBits p.binPt
        (genVal (if q=0 then p.output0 else p.output1) p.phase p.tableBits
          (theta (t-cosinLatency p) % 2^p.tableBits))⟩ := by
  rw [cosinRunPacked_sem_value p h0 h1 ins T theta hx h hbits hb fuel q t hq ht,
    cosinRunPackedData_after p theta q t hq hl]

/-- Only the ROM-plus-output-register startup interval is uniformly zero. -/
theorem cosinRunPacked_sem_startup (q t : ℕ) (hq : q<2) (ht : t≤T)
    (hl : t<p.bramLatency+p.negLatency+p.muxLatency) :
    ((Netlist.sem fuel (cosin p) ins T)[q]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},0⟩ := by
  rw [cosinRunPacked_sem_value p h0 h1 ins T theta hx h hbits hb fuel q t hq ht,
    cosinRunPackedData_startup p theta q t hl]

/-- The remaining address-fill interval returns entry zero, preserving the actual source behavior. -/
theorem cosinRunPacked_sem_entry_zero (q t : ℕ) (hq : q<2) (ht : t≤T)
    (hlo : p.bramLatency+p.negLatency+p.muxLatency≤t) (hhi : t<cosinLatency p) :
    ((Netlist.sem fuel (cosin p) ins T)[q]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},d2u p.nBits p.binPt
        (genVal (if q=0 then p.output0 else p.output1) p.phase p.tableBits 0)⟩ := by
  rw [cosinRunPacked_sem_value p h0 h1 ins T theta hx h hbits hb fuel q t hq ht,
    cosinRunPackedData_entry_zero p theta q t hq hlo hhi]

omit fuel T ins hx in
/-- The actual public physical output interface, on a finite present address prefix. -/
theorem cosinRunPacked_out_value (inp : ℕ → ℕ → Option TV) (fuel q t : ℕ) (hq : q<2)
    (hx : ∀ s≤t, inp 1 s=some ⟨{w:=p.tableBits},theta s⟩)
    (nl : Netlist CS) (hg : cosin p=.ok nl) :
    nl.out inp fuel (q+1) t =
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},cosinRunPackedData p theta q t⟩ := by
  rw [cosinRunPacked_eq p h hbits hb] at hg
  cases Except.ok.inj hg
  rw [cosinRunPackedRaw_out]
  simp only [Nat.add_sub_cancel]
  apply cosinRunPackedStreams_value p h0 h1 (cosinRunPackedOutInputs p inp t) t theta _ q t hq (Nat.le_refl t)
  intro s hs
  cases hm : p.misc <;> simp [cosinRunPackedOutInputs,hm,show s<t+1 by omega,hx s hs]

omit fuel T ins hx in
/-- After full latency, the actual public output samples the original generated ROM entry. -/
theorem cosinRunPacked_out_value_after (inp : ℕ → ℕ → Option TV) (fuel q t : ℕ)
    (hq : q<2) (hl : cosinLatency p≤t)
    (hx : ∀ s≤t, inp 1 s=some ⟨{w:=p.tableBits},theta s⟩)
    (nl : Netlist CS) (hg : cosin p=.ok nl) :
    nl.out inp fuel (q+1) t = some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},d2u p.nBits p.binPt
      (genVal (if q=0 then p.output0 else p.output1) p.phase p.tableBits
        (theta (t-cosinLatency p) % 2^p.tableBits))⟩ := by
  rw [cosinRunPacked_out_value p h hbits hb h0 h1 theta inp fuel q t hq hx nl hg,
    cosinRunPackedData_after p theta q t hq hl]

end Casper.Blocks
