/- Timed, typed values of the actual resolved shared-cosine circuit. -/
import CasperLean.Blocks.CosinRunSharedResolvedProofs
import CasperLean.Blocks.CosinRunSharedValues

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Read-only ROM value with the same `getD` behavior as the actual primitive. -/
def cosinRunSharedResolvedWord (words : Array ℕ) (a : ℕ) : ℕ := words.getD a 0

def cosinRunSharedResolvedWordTrace (p : CosinP) (words : Array ℕ)
    (q : Bool) (theta : ℕ → ℕ) : ℕ → ℕ :=
  delayed p.bramLatency 0 (fun s =>
    cosinRunSharedResolvedWord words (cosinRunSharedAddressTrace p q theta s))

def cosinRunSharedResolvedLookup (p : CosinP) (words : Array ℕ)
    (q : Bool) (theta : ℕ) : ℕ :=
  let word := cosinRunSharedResolvedWord words (cosinRunHalfAddress p q theta)
  if cosinRunHalfFlagBit p q theta = 0 then word else
    (negateValue p.nBits p.binPt .saturate
      ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},word⟩).bits

def cosinRunSharedResolvedData (p : CosinP) (words : Array ℕ)
    (q : Bool) (theta : ℕ → ℕ) : ℕ → ℕ :=
  delayed (p.negLatency+p.muxLatency) 0
    (cosinRunInvertSelected p (cosinRunSharedFlagTrace p q theta)
      (cosinRunSharedResolvedWordTrace p words q theta))

variable (p : CosinP) (dist : Bool) (words : Array ℕ)
  (hb : 2≤p.tableBits) (h0 : p.output0="cos") (h1 : p.output1="-sin")
  (ins : Array (Array (Option TV))) (T : ℕ) (theta : ℕ → ℕ)
  (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=
    some ⟨{w:=p.tableBits},theta s⟩)
include hb h0 h1 hx

theorem cosinRunSharedResolvedRam_value (q : Bool) (t : ℕ) (ht : t≤T) :
    ((cosinRunSharedResolvedRam p dist words ins T)[if q then 1 else 0]?.bind
      (·[t]?)).getD none =
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},
        cosinRunSharedResolvedWordTrace p words q theta t⟩ := by
  have h := dpramSem_readOnly_value (2^p.tableBits) p.bramLatency
    {w:=p.nBits,arith:=.signed,bp:=p.binPt} words (!dist)
    (cosinRunSharedRamInputs p dist ins T) T
    (cosinRunSharedAddressTrace p false theta)
    (cosinRunSharedAddressTrace p true theta)
    (cosinRunSharedRam_prefix p dist ins T hb h0 h1 theta hx)
    (if q then 1 else 0) t (by cases q <;> simp) ht
  unfold cosinRunSharedResolvedRam
  simp only [cosinRunSharedResolvedPrims,Prim.dualPortRam]
  rw [run_lib_sample ins T _ _ _ 2 _ _ _ t (by cases q <;> simp)]
  cases q <;>
    simpa [cosinRunSharedRamInputs,cosinRunSharedResolvedWordTrace,
      cosinRunSharedResolvedWord,delayed] using h

theorem cosinRunSharedResolvedInvertStage_value (q : Bool) (t : ℕ) (ht : t≤T) :
    ((cosinRunSharedResolvedInvertStage p dist words ins T q)[0]?.bind
      (·[t]?)).getD none =
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},
        cosinRunSharedResolvedData p words q theta t⟩ := by
  let srcs := #[cosinRunAt (cosinRunSharedFlagBram p dist ins T q) T 0,
    cosinRunAt (cosinRunSharedResolvedRam p dist words ins T) T (if q then 1 else 0),
    cosinRunAt (if q then cosinRunSharedMiscBram p dist ins T else
      cosinRunSharedConstant p dist ins T) T 0]
  have hflag (s : ℕ) (hs : s≤T) : (srcs[0]?.bind (·[s]?)).getD none=
      some ⟨{w:=1,bool:=true},cosinRunSharedFlagTrace p q theta s⟩ := by
    simpa [srcs,cosinRunAt,run_sample_default,cosinRunSharedFlagTrace] using
      cosinRunSharedFlagBram_value p dist hb h0 h1 ins T theta hx q s hs
  have hdata (s : ℕ) (hs : s≤T) : (srcs[1]?.bind (·[s]?)).getD none=
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},
        cosinRunSharedResolvedWordTrace p words q theta s⟩ := by
    simpa [srcs,cosinRunAt,run_sample_default] using
      cosinRunSharedResolvedRam_value p dist words hb h0 h1 ins T theta hx q s hs
  have h := cosinRunInvert_sem_control p srcs T 64
    (cosinRunSharedFlagTrace p q theta)
    (cosinRunSharedResolvedWordTrace p words q theta)
    (fun s _ => cosinRunSharedFlagTrace_bound p q theta s) hflag hdata t ht
  unfold cosinRunSharedResolvedInvertStage
  cases q <;> simp only [Bool.false_eq_true,ite_false,ite_true,
    cosinRunSharedPrims,cosinRunPackedInvert] <;>
    rw [run_lib_sample ins T _ _ 3 2 _ _ 0 t (by omega)] <;> exact h

theorem cosinRunSharedResolvedStreams_value (q : Bool) (t : ℕ) (ht : t≤T) :
    ((cosinRunSharedResolvedStreams p dist words ins T)[if q then 1 else 0]?.bind
      (·[t]?)).getD none =
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},
        cosinRunSharedResolvedData p words q theta t⟩ := by
  cases q <;> cases hm : p.misc <;>
    simpa [cosinRunSharedResolvedStreams,cosinRunAt,run_sample_default,hm] using
      cosinRunSharedResolvedInvertStage_value p dist words hb h0 h1 ins T theta hx _ t ht

/-- Source sign and timing circuitry with the explicitly resolved ROM image. -/
theorem cosinRunSharedResolved_sem_value (fuel : ℕ) (q : Bool) (t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (.ok (cosinRunSharedResolvedRaw p dist words)) ins T)[
      if q then 1 else 0]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},
        cosinRunSharedResolvedData p words q theta t⟩ := by
  rw [cosinRunSharedResolved_sem p dist words fuel ins T]
  exact cosinRunSharedResolvedStreams_value p dist words hb h0 h1 ins T theta hx q t ht

end Casper.Blocks
