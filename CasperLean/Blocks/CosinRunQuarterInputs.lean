/- Source quadrant translation and Boolean sign flag for the quarter-cycle child. -/
import CasperLean.Blocks.CosinRunQuarterProofs
import CasperLean.Blocks.CosinRunDirectValues

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The source adds its two-bit function offset with wrapping arithmetic. -/
def cosinRunQuarterShifted (p : CosinP) (q : Bool) (x : ℕ) : ℕ :=
  ((if q then 2 else 1) + x / 2^(p.tableBits-1) % 4) % 4

def cosinRunQuarterLow (p : CosinP) (x : ℕ) : ℕ := x%2^(p.tableBits-1)

def cosinRunQuarterBackwardsBit (p : CosinP) (q : Bool) (x : ℕ) : ℕ :=
  cosinRunQuarterShifted p q x%2

def cosinRunQuarterFlagBit (p : CosinP) (q : Bool) (x : ℕ) : ℕ :=
  cosinRunQuarterShifted p q x / 2 % 2

private theorem csq_add_comb (a b : ℕ) :
    (Prim.addSub false .unsigned 2 0 .truncate .wrap 0).evalComb [⟨{w:=2},a⟩,⟨{w:=2},b⟩] =
      some ⟨{w:=2},(a+b)%4⟩ := by
  simp [Prim.evalComb,TV.val,ofBits,requant,fit,toBits]
  norm_cast

variable (p : CosinP) (q : Bool) (ins : Array (Array (Option TV))) (T : ℕ)
  (x : ℕ → ℕ) (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=p.tableBits},x s⟩)

omit x hx in
theorem cosinRunQuarterPad_value (t : ℕ) (ht : t≤T) :
    ((cosinRunQuarterPad p q ins T)[0]?.bind (·[t]?)).getD none=some ⟨{w:=1},0⟩ := by
  simp [cosinRunQuarterPad,cosinRunQuarterPrims,runBlockStreams,Prim.stateful,Prim.latency,
    Prim.evalComb,fit,lo,hi,toBits,show t<T+1 by omega]

omit x hx in
theorem cosinRunQuarterOffset_value (t : ℕ) (ht : t≤T) :
    ((cosinRunQuarterOffset p q ins T)[0]?.bind (·[t]?)).getD none=some ⟨{w:=2},if q then 2 else 1⟩ := by
  cases q <;> simp [cosinRunQuarterOffset,cosinRunQuarterPrims,runBlockStreams,Prim.stateful,Prim.latency,
    Prim.evalComb,fit,lo,hi,toBits,show t<T+1 by omega]

include hx in
theorem cosinRunQuarterFluff_value (t : ℕ) (ht : t≤T) :
    ((cosinRunQuarterFluff p q ins T)[0]?.bind (·[t]?)).getD none=some ⟨{w:=p.tableBits+1},x t⟩ := by
  simp [cosinRunQuarterFluff,cosinRunQuarterPrims,runBlockStreams,Prim.stateful,Prim.latency,
    cosinRunAt,run_sample_default,cosinRunQuarterPad_value p q ins T t ht,
    cosinRunInput_value ins T 0 t ht,hx t ht,Prim.evalComb,Prim.concatOk,show t<T+1 by omega,Nat.add_comm]

include hx in
theorem cosinRunQuarterQuadrant_value (hb : 2≤p.tableBits) (t : ℕ) (ht : t≤T) :
    ((cosinRunQuarterQuadrant p q ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=2},x t / 2^(p.tableBits-1) % 4⟩ := by
  have he : p.tableBits+1-2=p.tableBits-1 := by omega
  simp [cosinRunQuarterQuadrant,cosinRunQuarterPrims,runBlockStreams,Prim.stateful,Prim.latency,
    cosinRunAt,run_sample_default,cosinRunQuarterFluff_value p q ins T x hx t ht,
    Prim.evalComb,Prim.sliceTy,show t<T+1 by omega,he]
  omega

include hx in
theorem cosinRunQuarterShift_value (hb : 2≤p.tableBits) (t : ℕ) (ht : t≤T) :
    ((cosinRunQuarterShift p q ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=2},cosinRunQuarterShifted p q (x t)⟩ := by
  simp [cosinRunQuarterShift,cosinRunQuarterPrims,runBlockStreams,acAddSub,Prim.stateful,Prim.latency,
    cosinRunAt,run_sample_default,cosinRunQuarterOffset_value p q ins T t ht,
    cosinRunQuarterQuadrant_value p q ins T x hx hb t ht,show t<T+1 by omega,
    csq_add_comb,cosinRunQuarterShifted]

include hx in
theorem cosinRunQuarterLookup_value (t : ℕ) (ht : t≤T) :
    ((cosinRunQuarterLookup p q ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=p.tableBits-1},x t % 2^(p.tableBits-1)⟩ := by
  simp [cosinRunQuarterLookup,cosinRunQuarterPrims,runBlockStreams,Prim.stateful,Prim.latency,
    cosinRunAt,run_sample_default,cosinRunQuarterFluff_value p q ins T x hx t ht,
    Prim.evalComb,Prim.sliceTy,show t<T+1 by omega]
  omega

include hx in
theorem cosinRunQuarterConcat_value (hb : 2≤p.tableBits) (t : ℕ) (ht : t≤T) :
    ((cosinRunQuarterConcat p q ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=p.tableBits+1},
        cosinRunQuarterShifted p q (x t)*2^(p.tableBits-1)+x t%2^(p.tableBits-1)⟩ := by
  have he : 2+(p.tableBits-1)=p.tableBits+1 := by omega
  simp [cosinRunQuarterConcat,cosinRunQuarterPrims,runBlockStreams,Prim.stateful,Prim.latency,
    cosinRunAt,run_sample_default,cosinRunQuarterShift_value p q ins T x hx hb t ht,
    cosinRunQuarterLookup_value p q ins T x hx t ht,Prim.evalComb,Prim.concatOk,show t<T+1 by omega,he]

include hx in
theorem cosinRunQuarterSlice_value (hb : 2≤p.tableBits) (t : ℕ) (ht : t≤T) :
    ((cosinRunQuarterSlice p q ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=p.tableBits-1},cosinRunQuarterLow p (x t)⟩ := by
  simp [cosinRunQuarterSlice,cosinRunQuarterPrims,runBlockStreams,Prim.stateful,Prim.latency,
    cosinRunAt,run_sample_default,cosinRunQuarterConcat_value p q ins T x hx hb t ht,
    Prim.evalComb,Prim.sliceTy,show t<T+1 by omega,cosinRunQuarterLow,Nat.add_mod]
  omega

include hx in
theorem cosinRunQuarterInvert_value (hb : 2≤p.tableBits) (t : ℕ) (ht : t≤T) :
    ((cosinRunQuarterInvert p q ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=1,bool:=true},cosinRunQuarterFlagBit p q (x t)⟩ := by
  simp [cosinRunQuarterInvert,cosinRunQuarterPrims,runBlockStreams,Prim.stateful,Prim.latency,
    cosinRunAt,run_sample_default,cosinRunQuarterShift_value p q ins T x hx hb t ht,
    Prim.evalComb,Prim.sliceTy,show t<T+1 by omega,cosinRunQuarterFlagBit]

include hx in
theorem cosinRunQuarterBackwards_value (hb : 2≤p.tableBits) (t : ℕ) (ht : t≤T) :
    ((cosinRunQuarterBackwards p q ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=1,bool:=true},cosinRunQuarterBackwardsBit p q (x t)⟩ := by
  simp [cosinRunQuarterBackwards,cosinRunQuarterPrims,runBlockStreams,Prim.stateful,Prim.latency,
    cosinRunAt,run_sample_default,cosinRunQuarterShift_value p q ins T x hx hb t ht,
    Prim.evalComb,Prim.sliceTy,show t<T+1 by omega,cosinRunQuarterBackwardsBit]

end Casper.Blocks
