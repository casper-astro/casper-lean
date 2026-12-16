/- Exact read-only dual-port RAM execution in the generated shared cosin. -/
import CasperLean.Blocks.CosinRunQuarterSharedInputs
import CasperLean.Core.DpramReadProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The RAM stores the source expression and System Generator quantization verbatim. -/
def cosinRunQuarterSharedWord (p : CosinP) (a : ℕ) : ℕ :=
  sgQuant p.nBits p.binPt (genValExpr "sin" p.phase (p.tableBits+1) a)

def cosinRunQuarterSharedAddressTrace (p : CosinP) (q : Bool) (theta : ℕ → ℕ) : ℕ → ℕ :=
  delayed (cosinRunAddressLatency p) 0 (fun s => cosinRunQuarterAddress p q (theta s))

/-- Each port reads its own translated address, including entry-zero address-pipeline fill. -/
def cosinRunQuarterSharedWordTrace (p : CosinP) (q : Bool) (theta : ℕ → ℕ) : ℕ → ℕ :=
  delayed p.bramLatency 0 (fun s => cosinRunQuarterSharedWord p (cosinRunQuarterSharedAddressTrace p q theta s))

theorem cosinRunQuarterSharedAddressTrace_bound (p : CosinP) (q : Bool) (theta : ℕ → ℕ) (s : ℕ) :
    cosinRunQuarterSharedAddressTrace p q theta s<2^(p.tableBits-1) := by
  unfold cosinRunQuarterSharedAddressTrace delayed
  split_ifs
  · exact cosinRunQuarterAddress_bound _ _ _
  · positivity

variable (p : CosinP) (dist : Bool) (ins : Array (Array (Option TV))) (T : ℕ)

private def csqsZeroData (p : CosinP) : TV :=
  ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},toBits p.nBits (fit .saturate true p.nBits 0)⟩

theorem cosinRunQuarterSharedZeroData_value (t : ℕ) (ht : t≤T) :
    ((cosinRunQuarterSharedZeroData p dist ins T)[0]?.bind (·[t]?)).getD none=some (csqsZeroData p) := by
  simp [cosinRunQuarterSharedZeroData,cosinRunQuarterSharedPrims,runBlockStreams,Prim.stateful,Prim.latency,
    Prim.evalComb,csqsZeroData,show t<T+1 by omega]

theorem cosinRunQuarterSharedZeroWrite_value (t : ℕ) (ht : t≤T) :
    ((cosinRunQuarterSharedZeroWrite p dist ins T)[0]?.bind (·[t]?)).getD none=some ⟨{w:=1,bool:=true},0⟩ := by
  simp [cosinRunQuarterSharedZeroWrite,cosinRunQuarterSharedPrims,runBlockStreams,Prim.stateful,Prim.latency,
    Prim.evalComb,toBits,fit,lo,hi,show t<T+1 by omega]

def cosinRunQuarterSharedRamInputs : Array (Array (Option TV)) :=
  ([cosinRunAt (cosinRunQuarterSharedAddress p dist ins T false) T 1,
    cosinRunAt (cosinRunQuarterSharedZeroData p dist ins T) T 0,
    cosinRunAt (cosinRunQuarterSharedZeroWrite p dist ins T) T 0,
    cosinRunAt (cosinRunQuarterSharedAddress p dist ins T true) T 1] ++
    if dist then [] else [cosinRunAt (cosinRunQuarterSharedZeroData p dist ins T) T 0,
      cosinRunAt (cosinRunQuarterSharedZeroWrite p dist ins T) T 0]).toArray

variable (hb : 2≤p.tableBits) (h0 : p.output0="cos") (h1 : p.output1="-sin")
  (theta : ℕ → ℕ)
  (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=p.tableBits},theta s⟩)
include hb h0 h1 hx

/-- The actual child-produced addresses and source constants satisfy the RAM's read contract. -/
theorem cosinRunQuarterSharedRam_prefix :
    DpramReadOnlyPrefix (2^(p.tableBits-1)) (!dist) (cosinRunQuarterSharedRamInputs p dist ins T) T
      (cosinRunQuarterSharedAddressTrace p false theta) (cosinRunQuarterSharedAddressTrace p true theta) := by
  have ha (q : Bool) (s : ℕ) (hs : s≤T) :
      (cosinRunAt (cosinRunQuarterSharedAddress p dist ins T q) T 1)[s]?.getD none=
        some ⟨{w:=p.tableBits-1},cosinRunQuarterSharedAddressTrace p q theta s⟩ := by
    simpa [cosinRunAt,run_sample_default,cosinRunQuarterSharedAddressTrace] using
      cosinRunQuarterSharedAddress_value p dist hb h0 h1 ins T theta hx q s hs
  have hd (s : ℕ) (hs : s≤T) :
      (cosinRunAt (cosinRunQuarterSharedZeroData p dist ins T) T 0)[s]?.getD none=some (csqsZeroData p) := by
    simpa [cosinRunAt,run_sample_default] using cosinRunQuarterSharedZeroData_value p dist ins T s hs
  have hw (s : ℕ) (hs : s≤T) :
      (cosinRunAt (cosinRunQuarterSharedZeroWrite p dist ins T) T 0)[s]?.getD none=some ⟨{w:=1,bool:=true},0⟩ := by
    simpa [cosinRunAt,run_sample_default] using cosinRunQuarterSharedZeroWrite_value p dist ins T s hs
  constructor
  · intro s hs
    refine ⟨⟨{w:=p.tableBits-1},cosinRunQuarterSharedAddressTrace p false theta s⟩,?_,rfl,rfl⟩
    cases dist <;> simp [dpramReadSample_eq,cosinRunQuarterSharedRamInputs,ha false s hs]
  · intro s hs
    refine ⟨⟨{w:=p.tableBits-1},cosinRunQuarterSharedAddressTrace p true theta s⟩,?_,rfl,rfl⟩
    cases dist <;> simp [dpramReadSample_eq,cosinRunQuarterSharedRamInputs,ha true s hs]
  · intro s _; exact cosinRunQuarterSharedAddressTrace_bound p false theta s
  · intro s _; exact cosinRunQuarterSharedAddressTrace_bound p true theta s
  · intro s hs
    refine ⟨csqsZeroData p,?_⟩
    cases dist <;> simp [dpramReadSample_eq,cosinRunQuarterSharedRamInputs,hd s hs]
  · intro s hs
    refine ⟨⟨{w:=1,bool:=true},0⟩,?_,rfl⟩
    cases dist <;> simp [dpramReadSample_eq,cosinRunQuarterSharedRamInputs,hw s hs]
  · intro hdist s hs
    refine ⟨csqsZeroData p,?_⟩
    cases dist <;> simp_all [dpramReadSample_eq,cosinRunQuarterSharedRamInputs,hd s hs]
  · intro hdist s hs
    refine ⟨⟨{w:=1,bool:=true},0⟩,?_,rfl⟩
    cases dist <;> simp_all [dpramReadSample_eq,cosinRunQuarterSharedRamInputs,hw s hs]

theorem cosinRunQuarterSharedRam_value (q : Bool) (t : ℕ) (ht : t≤T) :
    ((cosinRunQuarterSharedRam p dist ins T)[if q then 1 else 0]?.bind (·[t]?)).getD none=
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},cosinRunQuarterSharedWordTrace p q theta t⟩ := by
  have h := dpramSem_readOnly_value (2^(p.tableBits-1)) p.bramLatency
    {w:=p.nBits,arith:=.signed,bp:=p.binPt} (cosinRunQuarterSharedWords p).toArray (!dist)
    (cosinRunQuarterSharedRamInputs p dist ins T) T
    (cosinRunQuarterSharedAddressTrace p false theta) (cosinRunQuarterSharedAddressTrace p true theta)
    (cosinRunQuarterSharedRam_prefix p dist ins T hb h0 h1 theta hx)
    (if q then 1 else 0) t (by cases q <;> simp) ht
  unfold cosinRunQuarterSharedRam
  simp only [cosinRunQuarterSharedPrims,Prim.dualPortRam]
  rw [run_lib_sample ins T _ _ _ 2 _ _ _ t (by cases q <;> simp)]
  have hwords (a : ℕ) (ha : a<2^(p.tableBits-1)) :
      (cosinRunQuarterSharedWords p).toArray.getD a 0=cosinRunQuarterSharedWord p a := by
    simp [cosinRunQuarterSharedWords,cosinRunQuarterSharedWord,ha,Array.getD_eq_getD_getElem?]
  cases q <;>
    simpa [cosinRunQuarterSharedRamInputs,cosinRunQuarterSharedWordTrace,delayed,hwords,
      cosinRunQuarterSharedAddressTrace_bound] using h

end Casper.Blocks
