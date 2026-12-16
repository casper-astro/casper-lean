/- Exact source memory words and controlled inversion through the shared half-cycle parent. -/
import CasperLean.Blocks.CosinRunSharedRam

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def cosinRunSharedFlagTrace (p : CosinP) (q : Bool) (theta : ℕ → ℕ) : ℕ → ℕ :=
  delayed (cosinRunAddressLatency p+p.bramLatency) 0 (fun s => cosinRunHalfFlagBit p q (theta s))

/-- This is the execution of the source RAM and saturating invert children, not ideal trig. -/
def cosinRunSharedData (p : CosinP) (q : Bool) (theta : ℕ → ℕ) : ℕ → ℕ :=
  delayed (p.negLatency+p.muxLatency) 0
    (cosinRunInvertSelected p (cosinRunSharedFlagTrace p q theta) (cosinRunSharedWordTrace p q theta))

theorem cosinRunSharedFlagTrace_bound (p : CosinP) (q : Bool) (theta : ℕ → ℕ) (s : ℕ) :
    cosinRunSharedFlagTrace p q theta s<2 := by
  unfold cosinRunSharedFlagTrace delayed
  split_ifs
  · exact Nat.mod_lt _ (by decide)
  · omega

variable (p : CosinP) (dist : Bool) (hb : 2≤p.tableBits) (h0 : p.output0="cos") (h1 : p.output1="-sin")
  (ins : Array (Array (Option TV))) (T : ℕ) (theta : ℕ → ℕ)
  (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=p.tableBits},theta s⟩)
include hb h0 h1 hx

theorem cosinRunSharedInvertStage_value (q : Bool) (t : ℕ) (ht : t≤T) :
    ((cosinRunSharedInvertStage p dist ins T q)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},cosinRunSharedData p q theta t⟩ := by
  let srcs := #[cosinRunAt (cosinRunSharedFlagBram p dist ins T q) T 0,
    cosinRunAt (cosinRunSharedRam p dist ins T) T (if q then 1 else 0),
    cosinRunAt (if q then cosinRunSharedMiscBram p dist ins T else cosinRunSharedConstant p dist ins T) T 0]
  have hflag (s : ℕ) (hs : s≤T) : (srcs[0]?.bind (·[s]?)).getD none=
      some ⟨{w:=1,bool:=true},cosinRunSharedFlagTrace p q theta s⟩ := by
    simpa [srcs,cosinRunAt,run_sample_default,cosinRunSharedFlagTrace] using
      cosinRunSharedFlagBram_value p dist hb h0 h1 ins T theta hx q s hs
  have hdata (s : ℕ) (hs : s≤T) : (srcs[1]?.bind (·[s]?)).getD none=
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},cosinRunSharedWordTrace p q theta s⟩ := by
    simpa [srcs,cosinRunAt,run_sample_default] using
      cosinRunSharedRam_value p dist ins T hb h0 h1 theta hx q s hs
  have h := cosinRunInvert_sem_control p srcs T 64
    (cosinRunSharedFlagTrace p q theta) (cosinRunSharedWordTrace p q theta)
    (fun s _ => cosinRunSharedFlagTrace_bound p q theta s) hflag hdata t ht
  unfold cosinRunSharedInvertStage
  cases q <;> simp only [Bool.false_eq_true,ite_false,ite_true,cosinRunSharedPrims,cosinRunPackedInvert] <;>
    rw [run_lib_sample ins T _ _ 3 2 _ _ 0 t (by omega)] <;> exact h

theorem cosinRunSharedStreams_value (q : Bool) (t : ℕ) (ht : t≤T) :
    ((cosinRunSharedStreams p dist ins T)[if q then 1 else 0]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},cosinRunSharedData p q theta t⟩ := by
  cases q <;> cases hm : p.misc <;>
    simpa [cosinRunSharedStreams,cosinRunAt,run_sample_default,hm] using
      cosinRunSharedInvertStage_value p dist hb h0 h1 ins T theta hx _ t ht

/-- Finite-prefix semantics of the actual half-cycle shared RAM branch, with arbitrary raw theta. -/
theorem cosinRunShared_sem_value (h : CosinRunHalfShared p)
    (hbr : p.bram=if dist then "distributed RAM" else "BRAM") (fuel : ℕ)
    (q : Bool) (t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (cosin p) ins T)[if q then 1 else 0]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},cosinRunSharedData p q theta t⟩ := by
  rw [cosinRunShared_sem p dist h hb hbr]
  exact cosinRunSharedStreams_value p dist hb h0 h1 ins T theta hx q t ht

end Casper.Blocks
