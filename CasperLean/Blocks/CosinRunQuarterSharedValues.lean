/- Exact source memory words and controlled inversion through the shared quarter-cycle parent. -/
import CasperLean.Blocks.CosinRunQuarterSharedRam

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def cosinRunQuarterSharedFlagTrace (p : CosinP) (q : Bool) (theta : ℕ → ℕ) : ℕ → ℕ :=
  delayed (cosinRunAddressLatency p+p.bramLatency) 0 (fun s => cosinRunQuarterFlagBit p q (theta s))

/-- This is the execution of the source RAM and saturating invert children, not ideal trig. -/
def cosinRunQuarterSharedData (p : CosinP) (q : Bool) (theta : ℕ → ℕ) : ℕ → ℕ :=
  delayed (p.negLatency+p.muxLatency) 0
    (cosinRunInvertSelected p (cosinRunQuarterSharedFlagTrace p q theta) (cosinRunQuarterSharedWordTrace p q theta))

theorem cosinRunQuarterSharedFlagTrace_bound (p : CosinP) (q : Bool) (theta : ℕ → ℕ) (s : ℕ) :
    cosinRunQuarterSharedFlagTrace p q theta s<2 := by
  unfold cosinRunQuarterSharedFlagTrace delayed
  split_ifs
  · exact Nat.mod_lt _ (by decide)
  · omega

variable (p : CosinP) (dist : Bool) (hb : 2≤p.tableBits) (h0 : p.output0="cos") (h1 : p.output1="-sin")
  (ins : Array (Array (Option TV))) (T : ℕ) (theta : ℕ → ℕ)
  (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=p.tableBits},theta s⟩)
include hb h0 h1 hx

theorem cosinRunQuarterSharedInvertStage_value (q : Bool) (t : ℕ) (ht : t≤T) :
    ((cosinRunQuarterSharedInvertStage p dist ins T q)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},cosinRunQuarterSharedData p q theta t⟩ := by
  let srcs := #[cosinRunAt (cosinRunQuarterSharedFlagBram p dist ins T q) T 0,
    cosinRunAt (cosinRunQuarterSharedRam p dist ins T) T (if q then 1 else 0),
    cosinRunAt (if q then cosinRunQuarterSharedMiscBram p dist ins T else cosinRunQuarterSharedConstant p dist ins T) T 0]
  have hflag (s : ℕ) (hs : s≤T) : (srcs[0]?.bind (·[s]?)).getD none=
      some ⟨{w:=1,bool:=true},cosinRunQuarterSharedFlagTrace p q theta s⟩ := by
    simpa [srcs,cosinRunAt,run_sample_default,cosinRunQuarterSharedFlagTrace] using
      cosinRunQuarterSharedFlagBram_value p dist hb h0 h1 ins T theta hx q s hs
  have hdata (s : ℕ) (hs : s≤T) : (srcs[1]?.bind (·[s]?)).getD none=
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},cosinRunQuarterSharedWordTrace p q theta s⟩ := by
    simpa [srcs,cosinRunAt,run_sample_default] using
      cosinRunQuarterSharedRam_value p dist ins T hb h0 h1 theta hx q s hs
  have h := cosinRunInvert_sem_control p srcs T 64
    (cosinRunQuarterSharedFlagTrace p q theta) (cosinRunQuarterSharedWordTrace p q theta)
    (fun s _ => cosinRunQuarterSharedFlagTrace_bound p q theta s) hflag hdata t ht
  unfold cosinRunQuarterSharedInvertStage
  cases q <;> simp only [Bool.false_eq_true,ite_false,ite_true,cosinRunQuarterSharedPrims,cosinRunPackedInvert] <;>
    rw [run_lib_sample ins T _ _ 3 2 _ _ 0 t (by omega)] <;> exact h

theorem cosinRunQuarterSharedStreams_value (q : Bool) (t : ℕ) (ht : t≤T) :
    ((cosinRunQuarterSharedStreams p dist ins T)[if q then 1 else 0]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},cosinRunQuarterSharedData p q theta t⟩ := by
  cases q <;> cases hm : p.misc <;>
    simpa [cosinRunQuarterSharedStreams,cosinRunAt,run_sample_default,hm] using
      cosinRunQuarterSharedInvertStage_value p dist hb h0 h1 ins T theta hx _ t ht

/-- Finite-prefix semantics of the actual quarter-cycle shared RAM branch, with arbitrary raw theta. -/
theorem cosinRunQuarterShared_sem_value (h : CosinRunQuarterShared p)
    (hbr : p.bram=if dist then "distributed RAM" else "BRAM") (fuel : ℕ)
    (q : Bool) (t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (cosin p) ins T)[if q then 1 else 0]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},cosinRunQuarterSharedData p q theta t⟩ := by
  rw [cosinRunQuarterShared_sem p dist h hb hbr]
  exact cosinRunQuarterSharedStreams_value p dist hb h0 h1 ins T theta hx q t ht

end Casper.Blocks
