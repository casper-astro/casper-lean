/- Source quadrant translation and Boolean sign flag for the half-cycle child. -/
import CasperLean.Blocks.CosinRunHalfProofs
import CasperLean.Blocks.CosinRunDirectValues

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The source adds its two-bit function offset with wrapping arithmetic. -/
def cosinRunHalfShifted (p : CosinP) (q : Bool) (x : ℕ) : ℕ :=
  ((if q then 1 else 0) + x / 2^(p.tableBits-1) % 4) % 4

def cosinRunHalfAddress (p : CosinP) (q : Bool) (x : ℕ) : ℕ :=
  (cosinRunHalfShifted p q x * 2^(p.tableBits-1) + x % 2^(p.tableBits-1)) % 2^p.tableBits

def cosinRunHalfFlagBit (p : CosinP) (q : Bool) (x : ℕ) : ℕ :=
  cosinRunHalfShifted p q x / 2 % 2

private theorem csh_add_comb (a b : ℕ) :
    (Prim.addSub false .unsigned 2 0 .truncate .wrap 0).evalComb [⟨{w:=2},a⟩,⟨{w:=2},b⟩] =
      some ⟨{w:=2},(a+b)%4⟩ := by
  simp [Prim.evalComb,TV.val,ofBits,requant,fit,toBits]
  norm_cast

variable (p : CosinP) (q : Bool) (ins : Array (Array (Option TV))) (T : ℕ)
  (x : ℕ → ℕ) (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=p.tableBits},x s⟩)

omit x hx in
theorem cosinRunHalfPad_value (t : ℕ) (ht : t≤T) :
    ((cosinRunHalfPad p q ins T)[0]?.bind (·[t]?)).getD none=some ⟨{w:=1},0⟩ := by
  simp [cosinRunHalfPad,cosinRunHalfPrims,runBlockStreams,Prim.stateful,Prim.latency,
    Prim.evalComb,fit,lo,hi,toBits,show t<T+1 by omega]

omit x hx in
theorem cosinRunHalfOffset_value (t : ℕ) (ht : t≤T) :
    ((cosinRunHalfOffset p q ins T)[0]?.bind (·[t]?)).getD none=some ⟨{w:=2},if q then 1 else 0⟩ := by
  cases q <;> simp [cosinRunHalfOffset,cosinRunHalfPrims,runBlockStreams,Prim.stateful,Prim.latency,
    Prim.evalComb,fit,lo,hi,toBits,show t<T+1 by omega]

include hx in
theorem cosinRunHalfFluff_value (t : ℕ) (ht : t≤T) :
    ((cosinRunHalfFluff p q ins T)[0]?.bind (·[t]?)).getD none=some ⟨{w:=p.tableBits+1},x t⟩ := by
  simp [cosinRunHalfFluff,cosinRunHalfPrims,runBlockStreams,Prim.stateful,Prim.latency,
    cosinRunAt,run_sample_default,cosinRunHalfPad_value p q ins T t ht,
    cosinRunInput_value ins T 0 t ht,hx t ht,Prim.evalComb,Prim.concatOk,show t<T+1 by omega,Nat.add_comm]

include hx in
theorem cosinRunHalfQuadrant_value (hb : 2≤p.tableBits) (t : ℕ) (ht : t≤T) :
    ((cosinRunHalfQuadrant p q ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=2},x t / 2^(p.tableBits-1) % 4⟩ := by
  have he : p.tableBits+1-2=p.tableBits-1 := by omega
  simp [cosinRunHalfQuadrant,cosinRunHalfPrims,runBlockStreams,Prim.stateful,Prim.latency,
    cosinRunAt,run_sample_default,cosinRunHalfFluff_value p q ins T x hx t ht,
    Prim.evalComb,Prim.sliceTy,show t<T+1 by omega,he]
  omega

include hx in
theorem cosinRunHalfShift_value (hb : 2≤p.tableBits) (t : ℕ) (ht : t≤T) :
    ((cosinRunHalfShift p q ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=2},cosinRunHalfShifted p q (x t)⟩ := by
  simp [cosinRunHalfShift,cosinRunHalfPrims,runBlockStreams,acAddSub,Prim.stateful,Prim.latency,
    cosinRunAt,run_sample_default,cosinRunHalfOffset_value p q ins T t ht,
    cosinRunHalfQuadrant_value p q ins T x hx hb t ht,show t<T+1 by omega,
    csh_add_comb,cosinRunHalfShifted]

include hx in
theorem cosinRunHalfLookup_value (t : ℕ) (ht : t≤T) :
    ((cosinRunHalfLookup p q ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=p.tableBits-1},x t % 2^(p.tableBits-1)⟩ := by
  simp [cosinRunHalfLookup,cosinRunHalfPrims,runBlockStreams,Prim.stateful,Prim.latency,
    cosinRunAt,run_sample_default,cosinRunHalfFluff_value p q ins T x hx t ht,
    Prim.evalComb,Prim.sliceTy,show t<T+1 by omega]
  omega

include hx in
theorem cosinRunHalfConcat_value (hb : 2≤p.tableBits) (t : ℕ) (ht : t≤T) :
    ((cosinRunHalfConcat p q ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=p.tableBits+1},
        cosinRunHalfShifted p q (x t)*2^(p.tableBits-1)+x t%2^(p.tableBits-1)⟩ := by
  have he : 2+(p.tableBits-1)=p.tableBits+1 := by omega
  simp [cosinRunHalfConcat,cosinRunHalfPrims,runBlockStreams,Prim.stateful,Prim.latency,
    cosinRunAt,run_sample_default,cosinRunHalfShift_value p q ins T x hx hb t ht,
    cosinRunHalfLookup_value p q ins T x hx t ht,Prim.evalComb,Prim.concatOk,show t<T+1 by omega,he]

include hx in
theorem cosinRunHalfSlice_value (hb : 2≤p.tableBits) (t : ℕ) (ht : t≤T) :
    ((cosinRunHalfSlice p q ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=p.tableBits},cosinRunHalfAddress p q (x t)⟩ := by
  simp [cosinRunHalfSlice,cosinRunHalfPrims,runBlockStreams,Prim.stateful,Prim.latency,
    cosinRunAt,run_sample_default,cosinRunHalfConcat_value p q ins T x hx hb t ht,
    Prim.evalComb,Prim.sliceTy,show t<T+1 by omega,cosinRunHalfAddress]

include hx in
theorem cosinRunHalfInvert_value (hb : 2≤p.tableBits) (t : ℕ) (ht : t≤T) :
    ((cosinRunHalfInvert p q ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=1,bool:=true},cosinRunHalfFlagBit p q (x t)⟩ := by
  simp [cosinRunHalfInvert,cosinRunHalfPrims,runBlockStreams,Prim.stateful,Prim.latency,
    cosinRunAt,run_sample_default,cosinRunHalfShift_value p q ins T x hx hb t ht,
    Prim.evalComb,Prim.sliceTy,show t<T+1 by omega,cosinRunHalfFlagBit]

end Casper.Blocks
