/- Exact read-only dual-port RAM execution in the generated shared cosin. -/
import CasperLean.Blocks.CosinRunSharedInputs
import CasperLean.Core.DpramReadProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The RAM stores the source expression and System Generator quantization verbatim. -/
def cosinRunSharedWord (p : CosinP) (a : ℕ) : ℕ :=
  sgQuant p.nBits p.binPt (genValExpr "cos" p.phase (p.tableBits+1) a)

def cosinRunSharedAddressTrace (p : CosinP) (q : Bool) (theta : ℕ → ℕ) : ℕ → ℕ :=
  delayed (cosinRunAddressLatency p) 0 (fun s => cosinRunHalfAddress p q (theta s))

/-- Each port reads its own translated address, including entry-zero address-pipeline fill. -/
def cosinRunSharedWordTrace (p : CosinP) (q : Bool) (theta : ℕ → ℕ) : ℕ → ℕ :=
  delayed p.bramLatency 0 (fun s => cosinRunSharedWord p (cosinRunSharedAddressTrace p q theta s))

theorem cosinRunSharedAddressTrace_bound (p : CosinP) (q : Bool) (theta : ℕ → ℕ) (s : ℕ) :
    cosinRunSharedAddressTrace p q theta s<2^p.tableBits := by
  unfold cosinRunSharedAddressTrace delayed
  split_ifs
  · exact Nat.mod_lt _ (by positivity)
  · positivity

variable (p : CosinP) (dist : Bool) (ins : Array (Array (Option TV))) (T : ℕ)

private def cssZeroData (p : CosinP) : TV :=
  ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},toBits p.nBits (fit .saturate true p.nBits 0)⟩

theorem cosinRunSharedZeroData_value (t : ℕ) (ht : t≤T) :
    ((cosinRunSharedZeroData p dist ins T)[0]?.bind (·[t]?)).getD none=some (cssZeroData p) := by
  simp [cosinRunSharedZeroData,cosinRunSharedPrims,runBlockStreams,Prim.stateful,Prim.latency,
    Prim.evalComb,cssZeroData,show t<T+1 by omega]

theorem cosinRunSharedZeroWrite_value (t : ℕ) (ht : t≤T) :
    ((cosinRunSharedZeroWrite p dist ins T)[0]?.bind (·[t]?)).getD none=some ⟨{w:=1,bool:=true},0⟩ := by
  simp [cosinRunSharedZeroWrite,cosinRunSharedPrims,runBlockStreams,Prim.stateful,Prim.latency,
    Prim.evalComb,toBits,fit,lo,hi,show t<T+1 by omega]

def cosinRunSharedRamInputs : Array (Array (Option TV)) :=
  ([cosinRunAt (cosinRunSharedAddress p dist ins T false) T 1,
    cosinRunAt (cosinRunSharedZeroData p dist ins T) T 0,
    cosinRunAt (cosinRunSharedZeroWrite p dist ins T) T 0,
    cosinRunAt (cosinRunSharedAddress p dist ins T true) T 1] ++
    if dist then [] else [cosinRunAt (cosinRunSharedZeroData p dist ins T) T 0,
      cosinRunAt (cosinRunSharedZeroWrite p dist ins T) T 0]).toArray

variable (hb : 2≤p.tableBits) (h0 : p.output0="cos") (h1 : p.output1="-sin")
  (theta : ℕ → ℕ)
  (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=p.tableBits},theta s⟩)
include hb h0 h1 hx

/-- The actual child-produced addresses and source constants satisfy the RAM's read contract. -/
theorem cosinRunSharedRam_prefix :
    DpramReadOnlyPrefix (2^p.tableBits) (!dist) (cosinRunSharedRamInputs p dist ins T) T
      (cosinRunSharedAddressTrace p false theta) (cosinRunSharedAddressTrace p true theta) := by
  have ha (q : Bool) (s : ℕ) (hs : s≤T) :
      (cosinRunAt (cosinRunSharedAddress p dist ins T q) T 1)[s]?.getD none=
        some ⟨{w:=p.tableBits},cosinRunSharedAddressTrace p q theta s⟩ := by
    simpa [cosinRunAt,run_sample_default,cosinRunSharedAddressTrace] using
      cosinRunSharedAddress_value p dist hb h0 h1 ins T theta hx q s hs
  have hd (s : ℕ) (hs : s≤T) :
      (cosinRunAt (cosinRunSharedZeroData p dist ins T) T 0)[s]?.getD none=some (cssZeroData p) := by
    simpa [cosinRunAt,run_sample_default] using cosinRunSharedZeroData_value p dist ins T s hs
  have hw (s : ℕ) (hs : s≤T) :
      (cosinRunAt (cosinRunSharedZeroWrite p dist ins T) T 0)[s]?.getD none=some ⟨{w:=1,bool:=true},0⟩ := by
    simpa [cosinRunAt,run_sample_default] using cosinRunSharedZeroWrite_value p dist ins T s hs
  constructor
  · intro s hs
    refine ⟨⟨{w:=p.tableBits},cosinRunSharedAddressTrace p false theta s⟩,?_,rfl,rfl⟩
    cases dist <;> simp [dpramReadSample_eq,cosinRunSharedRamInputs,ha false s hs]
  · intro s hs
    refine ⟨⟨{w:=p.tableBits},cosinRunSharedAddressTrace p true theta s⟩,?_,rfl,rfl⟩
    cases dist <;> simp [dpramReadSample_eq,cosinRunSharedRamInputs,ha true s hs]
  · intro s _; exact cosinRunSharedAddressTrace_bound p false theta s
  · intro s _; exact cosinRunSharedAddressTrace_bound p true theta s
  · intro s hs
    refine ⟨cssZeroData p,?_⟩
    cases dist <;> simp [dpramReadSample_eq,cosinRunSharedRamInputs,hd s hs]
  · intro s hs
    refine ⟨⟨{w:=1,bool:=true},0⟩,?_,rfl⟩
    cases dist <;> simp [dpramReadSample_eq,cosinRunSharedRamInputs,hw s hs]
  · intro hdist s hs
    refine ⟨cssZeroData p,?_⟩
    cases dist <;> simp_all [dpramReadSample_eq,cosinRunSharedRamInputs,hd s hs]
  · intro hdist s hs
    refine ⟨⟨{w:=1,bool:=true},0⟩,?_,rfl⟩
    cases dist <;> simp_all [dpramReadSample_eq,cosinRunSharedRamInputs,hw s hs]

theorem cosinRunSharedRam_value (q : Bool) (t : ℕ) (ht : t≤T) :
    ((cosinRunSharedRam p dist ins T)[if q then 1 else 0]?.bind (·[t]?)).getD none=
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},cosinRunSharedWordTrace p q theta t⟩ := by
  have h := dpramSem_readOnly_value (2^p.tableBits) p.bramLatency
    {w:=p.nBits,arith:=.signed,bp:=p.binPt} (cosinRunSharedWords p).toArray (!dist)
    (cosinRunSharedRamInputs p dist ins T) T
    (cosinRunSharedAddressTrace p false theta) (cosinRunSharedAddressTrace p true theta)
    (cosinRunSharedRam_prefix p dist ins T hb h0 h1 theta hx)
    (if q then 1 else 0) t (by cases q <;> simp) ht
  unfold cosinRunSharedRam
  simp only [cosinRunSharedPrims,Prim.dualPortRam]
  rw [run_lib_sample ins T _ _ _ 2 _ _ _ t (by cases q <;> simp)]
  have hwords (a : ℕ) (ha : a<2^p.tableBits) :
      (cosinRunSharedWords p).toArray.getD a 0=cosinRunSharedWord p a := by
    simp [cosinRunSharedWords,cosinRunSharedWord,ha,Array.getD_eq_getD_getElem?]
  cases q <;>
    simpa [cosinRunSharedRamInputs,cosinRunSharedWordTrace,delayed,hwords,
      cosinRunSharedAddressTrace_bound] using h

end Casper.Blocks
