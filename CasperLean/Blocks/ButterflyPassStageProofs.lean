/- Typed stages of the bitgrowth biplex pass-through butterfly. -/
import CasperLean.Blocks.ButterflyRunStreams
import CasperLean.Blocks.BusAddsubButterflyProofs
import CasperLean.Blocks.BusConvertOfButterflyValues
import CasperLean.Blocks.ButterflyFlagProofs
import CasperLean.Blocks.TwiddleSimpleProofs
import CasperLean.Core.RunRegisteredCombLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed Casper.Convert

/-- Exact source add/sub latency, including DSP48 override. -/
def butterflyPassAddL (p : ButterflyP) : ℕ :=
  if p.dsp48Adders then 2 else p.addLatency

def butterflyPassTwSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)) :=
  fun ins T => twiddlePassStreams false ins T

/-- The source's two arithmetic children use the fixed truncate/wrap scalar
mask, independent of the later conversion popup choices. -/
theorem butterflyPassAddPrim (p : ButterflyP)
    (hc : p.coeffs = [0]) (hb : p.biplex = true)
    (q o : ℤ) (sub : Bool) :
    butterflyRunPrims p q o butterflyPassTwSem (if sub then .busSub else .busAdd) =
      .lib "casper_library_bus/bus_addsub"
        [("opmode",if sub then "1" else "0"),
         ("csp_latency",toString (butterflyPassAddL p)),
         ("n_bits_a",mat2str (List.replicate p.nInputs (p.inputBitWidth : ℤ))),
         ("bin_pt_a",toString p.binPtIn),("type_a","1"),("misc","off"),
         ("n_bits_b",mat2str (List.replicate p.nInputs (p.inputBitWidth : ℤ))),
         ("bin_pt_b",toString p.binPtIn),("type_b","1"),
         ("n_bits_out",toString ((p.inputBitWidth : ℤ)+1)),
         ("bin_pt_out",toString p.binPtIn),("type_out","1"),
         ("quantization","0"),("overflow","0")] 2 1
        (Netlist.sem 64 (busAddsub (busAddsubButterflyParams
          p.nInputs p.inputBitWidth p.inputBitWidth p.binPtIn p.binPtIn sub
          (butterflyPassAddL p)))) := by
  cases sub <;>
    simp [butterflyRunPrims,ButterflyP.twiddleType,hc,hb,
      butterflyPassAddL,busAddsubButterflyParams]

/-- The actual pass-through twiddle child returns each current physical input. -/
theorem butterflyPassTwiddle_sample (p : ButterflyP) (q o : ℤ)
    (ins : Array (Array (Option TV))) (T t k : ℕ) (hk : k < 3) (ht : t ≤ T) :
    ((butterflyRunTwiddle p q o butterflyPassTwSem ins T)[k]?.bind (·[t]?)).getD none =
      (ins[k]?.bind (·[t]?)).getD none := by
  interval_cases k <;>
    simp [butterflyRunTwiddle,butterflyRunPrims,runBlockStreams,
      butterflyPassTwSem,twiddlePassStreams,twiddleSimpleInput,butterflyRunInput,
      show t < T+1 by omega]

/-- Each original source add/sub child computes its paired complex lane values
from the pass-through twiddle inputs on a present finite prefix. -/
theorem butterflyPassAdd_value (p : ButterflyP) (hc : p.coeffs = [0])
    (hb : p.biplex = true) (hn : 0 < p.nInputs) (hwi : 0 < p.inputBitWidth)
    (hbp : p.binPtIn ≤ p.inputBitWidth) (q o : ℤ) (sub : Bool)
    (ins : Array (Array (Option TV))) (T t : ℕ) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (ht : t ≤ T) (hwA : tyA.w = 2*p.nInputs*p.inputBitWidth)
    (hwB : tyB.w = 2*p.nInputs*p.inputBitWidth)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩) :
    ((butterflyRunAdd p q o butterflyPassTwSem ins T sub)[0]?.bind (·[t]?)).getD none =
      some (busAddsubOutput
        (busAddsubComplexLanes (busAddsubButterflyLanes p.nInputs p.inputBitWidth
          p.inputBitWidth p.binPtIn p.binPtIn sub)) (butterflyPassAddL p) x y t) := by
  let xs : Array (Array (Option TV)) :=
    #[butterflyRunAt (butterflyRunTwiddle p q o butterflyPassTwSem ins T) T 0,
      butterflyRunAt (butterflyRunTwiddle p q o butterflyPassTwSem ins T) T 1]
  have ha : ∀ s ≤ T, (xs[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩ := by
    intro s hs
    simpa [xs,butterflyRunAt,run_sample_default] using
      (butterflyPassTwiddle_sample p q o ins T s 0 (by omega) hs).trans (hx s hs)
  have hb' : ∀ s ≤ T, (xs[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩ := by
    intro s hs
    simpa [xs,butterflyRunAt,run_sample_default] using
      (butterflyPassTwiddle_sample p q o ins T s 1 (by omega) hs).trans (hy s hs)
  have hwa : tyA.w = (busAddsubWidthsA
      (busAddsubComplexLanes (busAddsubButterflyLanes p.nInputs p.inputBitWidth
        p.inputBitWidth p.binPtIn p.binPtIn sub))).sum := by
    have htwice : p.inputBitWidth + p.inputBitWidth = p.inputBitWidth * 2 := by omega
    simpa [busAddsubWidthsA,busAddsubInputsA,busExpandWidths,
      busAddsubComplexLanes,busAddsubButterflyLanes,busAddsubButterflyLane,
      List.flatMap_replicate,List.map_replicate,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,
      htwice]
      using hwA
  have hwb : tyB.w = (busAddsubWidthsB
      (busAddsubComplexLanes (busAddsubButterflyLanes p.nInputs p.inputBitWidth
        p.inputBitWidth p.binPtIn p.binPtIn sub))).sum := by
    have htwice : p.inputBitWidth + p.inputBitWidth = p.inputBitWidth * 2 := by omega
    simpa [busAddsubWidthsB,busAddsubInputsB,busExpandWidths,
      busAddsubComplexLanes,busAddsubButterflyLanes,busAddsubButterflyLane,
      List.flatMap_replicate,List.map_replicate,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,
      htwice]
      using hwB
  unfold butterflyRunAdd
  rw [butterflyPassAddPrim p hc hb q o sub]
  rw [run_lib_sample ins T _ _ 2 1 _ _ 0 t (by omega)]
  change ((Netlist.sem 64 (busAddsub (busAddsubButterflyParams p.nInputs
      p.inputBitWidth p.inputBitWidth p.binPtIn p.binPtIn sub (butterflyPassAddL p))) xs T)[0]?.bind
        (·[t]?)).getD none = _
  exact busAddsubButterfly_sem_value p.nInputs p.inputBitWidth p.inputBitWidth
    p.binPtIn p.binPtIn sub (butterflyPassAddL p) hn hwi hwi hbp hbp
    64 T t xs tyA tyB x y ht hwa hwb ha hb'

private theorem butterflyPassAddOutput_width (n wi : ℕ) (bp : ℤ) (sub : Bool)
    (L : ℕ) (x y : ℕ → ℕ) (t : ℕ) :
    (busAddsubOutput (busAddsubComplexLanes
      (busAddsubButterflyLanes n wi wi bp bp sub)) L x y t).ty.w =
      2*n*(wi+1) := by
  rw [busAddsubOutput_width]
  simp [busAddsubOutputWidths,busAddsubComplexLanes,
    busAddsubButterflyLanes,busAddsubButterflyLane,List.flatMap_replicate,
    List.map_replicate]
  ring

/-- The source concat places the paired sum bus above the paired difference bus. -/
def butterflyPassConcatBits (p : ButterflyP) (x y : ℕ → ℕ) (t : ℕ) : ℕ :=
  let wi := p.inputBitWidth
  let bp := p.binPtIn
  let l := butterflyPassAddL p
  let plus := busAddsubOutput (busAddsubComplexLanes
    (busAddsubButterflyLanes p.nInputs wi wi bp bp false)) l x y t
  let minus := busAddsubOutput (busAddsubComplexLanes
    (busAddsubButterflyLanes p.nInputs wi wi bp bp true)) l x y t
  plus.bits * 2^(2*p.nInputs*(wi+1)) + minus.bits

private theorem butterflyPassConcatComb (a b : TV)
    (ha : Prim.concatOk a = true) (hb : Prim.concatOk b = true) :
    Prim.evalComb (.concat 2) [a,b] =
      some ⟨{w:=a.ty.w+b.ty.w},a.bits*2^b.ty.w+b.bits⟩ := by
  simp [Prim.evalComb,ha,hb]

theorem butterflyPassConcat_value (p : ButterflyP) (hc : p.coeffs = [0])
    (hb : p.biplex = true) (hn : 0 < p.nInputs) (hwi : 0 < p.inputBitWidth)
    (hbp : p.binPtIn ≤ p.inputBitWidth) (q o : ℤ)
    (ins : Array (Array (Option TV))) (T t : ℕ) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (ht : t ≤ T) (hwA : tyA.w = 2*p.nInputs*p.inputBitWidth)
    (hwB : tyB.w = 2*p.nInputs*p.inputBitWidth)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩) :
    ((butterflyRunConcat p q o butterflyPassTwSem ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=4*p.nInputs*(p.inputBitWidth+1)},
        butterflyPassConcatBits p x y t⟩ := by
  let vp (s : ℕ) := busAddsubOutput (busAddsubComplexLanes
    (busAddsubButterflyLanes p.nInputs p.inputBitWidth p.inputBitWidth p.binPtIn p.binPtIn false))
    (butterflyPassAddL p) x y s
  let vm (s : ℕ) := busAddsubOutput (busAddsubComplexLanes
    (busAddsubButterflyLanes p.nInputs p.inputBitWidth p.inputBitWidth p.binPtIn p.binPtIn true))
    (butterflyPassAddL p) x y s
  have hp (s : ℕ) : (vp s).ty.w = 2*p.nInputs*(p.inputBitWidth+1) :=
    butterflyPassAddOutput_width _ _ _ false _ x y s
  have hm (s : ℕ) : (vm s).ty.w = 2*p.nInputs*(p.inputBitWidth+1) :=
    butterflyPassAddOutput_width _ _ _ true _ x y s
  have hplus : ∀ s ≤ T,
      (butterflyRunAt (butterflyRunAdd p q o butterflyPassTwSem ins T false) T 0)[s]?.getD none =
      some (vp s) := by
    intro s hs
    simpa [butterflyRunAt,run_sample_default,vp] using
      butterflyPassAdd_value p hc hb hn hwi hbp q o false ins T s tyA tyB x y
        hs hwA hwB hx hy
  have hminus : ∀ s ≤ T,
      (butterflyRunAt (butterflyRunAdd p q o butterflyPassTwSem ins T true) T 0)[s]?.getD none =
      some (vm s) := by
    intro s hs
    simpa [butterflyRunAt,run_sample_default,vm] using
      butterflyPassAdd_value p hc hb hn hwi hbp q o true ins T s tyA tyB x y
        hs hwA hwB hx hy
  have hcomb : ∀ s ≤ T, Prim.evalComb (.concat 2) [vp s,vm s] =
      some ⟨{w:=4*p.nInputs*(p.inputBitWidth+1)},
        butterflyPassConcatBits p x y s⟩ := by
    intro s _
    have hcp : Prim.concatOk (vp s) = true := by rfl
    have hcm : Prim.concatOk (vm s) = true := by rfl
    rw [butterflyPassConcatComb _ _ hcp hcm]
    simp only [hp s,hm s,Option.some.injEq,TV.mk.injEq,Ty.mk.injEq]
    simp [butterflyPassConcatBits,vp,vm]
    ring
  unfold butterflyRunConcat
  simpa [butterflyRunPrims,Prim.latency,delayed] using
    (run_binary_delayed ins T (.concat 2)
      (butterflyRunAt (butterflyRunAdd p q o butterflyPassTwSem ins T false) T 0)
      (butterflyRunAt (butterflyRunAdd p q o butterflyPassTwSem ins T true) T 0)
      (by rfl) (by rfl) (by intro n h; cases h)
      vp vm {w:=4*p.nInputs*(p.inputBitWidth+1)}
      (butterflyPassConcatBits p x y) hplus hminus hcomb t ht)

/-- Bitgrowth keeps the add/sub width and binary point at the source converter. -/
theorem butterflyPassConvertPrim (p : ButterflyP) (hc : p.coeffs = [0])
    (hb : p.biplex = true) (hg : p.bitgrowth = true)
    (qc : BusConvertQuant) (ov : Ovf) :
    butterflyRunPrims p qc.code (BusConvertLane.overflowCode
      (busConvertOfButterflyLane (p.inputBitWidth+1) (p.inputBitWidth+1)
        p.binPtIn p.binPtIn qc ov)) butterflyPassTwSem .busConvert =
      .lib "casper_library_bus/bus_convert"
        [("n_bits_in",mat2str (List.replicate (2*p.nInputs) ((p.inputBitWidth+1 : ℕ) : ℤ))),
         ("bin_pt_in",mat2str (List.replicate (2*p.nInputs) p.binPtIn)),
         ("cmplx","on"),("n_bits_out",toString ((p.inputBitWidth+1 : ℕ) : ℤ)),
         ("bin_pt_out",toString p.binPtIn),
         ("quantization",toString qc.code),
         ("overflow",toString (BusConvertLane.overflowCode
           (busConvertOfButterflyLane (p.inputBitWidth+1) (p.inputBitWidth+1)
             p.binPtIn p.binPtIn qc ov))),
         ("misc","off"),("of","on"),("csp_latency",toString p.convLatency)] 1 2
        (Netlist.sem 64 (busConvert (busConvertOfButterflyParams p.nInputs
          (p.inputBitWidth+1) (p.inputBitWidth+1) p.binPtIn p.binPtIn qc ov p.convLatency))) := by
  simp [butterflyRunPrims,ButterflyP.twiddleType,hc,hb,hg,
    Prim.onOff,busConvertOfButterflyParams,busConvertOfButterflyLane]

theorem butterflyPassConvert_zeroLost (p : ButterflyP) (qc : BusConvertQuant) (ov : Ovf) :
    convertOfLost ((busConvertOfButterflyLane (p.inputBitWidth+1)
      (p.inputBitWidth+1) p.binPtIn p.binPtIn qc ov).convertOfParams p.convLatency) = 0 := by
  simp [convertOfLost,BusConvertLane.convertOfParams,busConvertOfButterflyLane]

theorem butterflyPassConvert_count (p : ButterflyP) (qc : BusConvertQuant) (ov : Ovf) :
    convertOfCount ((busConvertOfButterflyLane (p.inputBitWidth+1)
      (p.inputBitWidth+1) p.binPtIn p.binPtIn qc ov).convertOfParams p.convLatency) = 1 := by
  simp [convertOfCount,butterflyPassConvert_zeroLost]

/-- Both outputs of the actual source converter: signed per-component data and
the stock one-bit-per-component flag bus. -/
theorem butterflyPassConvert_values (p : ButterflyP) (hc : p.coeffs = [0])
    (hb : p.biplex = true) (hg : p.bitgrowth = true)
    (hn : 0 < p.nInputs) (hwi : 0 < p.inputBitWidth)
    (hbp : p.binPtIn ≤ p.inputBitWidth) (qc : BusConvertQuant) (ov : Ovf)
    (ins : Array (Array (Option TV))) (T t : ℕ) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (ht : t ≤ T) (hwA : tyA.w = 2*p.nInputs*p.inputBitWidth)
    (hwB : tyB.w = 2*p.nInputs*p.inputBitWidth)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩) :
    let oc := (busConvertOfButterflyLane (p.inputBitWidth+1) (p.inputBitWidth+1)
      p.binPtIn p.binPtIn qc ov).overflowCode
    let lanes := busConvertOfButterflyLanes p.nInputs (p.inputBitWidth+1)
      (p.inputBitWidth+1) p.binPtIn p.binPtIn qc ov
    ((butterflyRunConvert p qc.code oc butterflyPassTwSem ins T)[0]?.bind (·[t]?)).getD none =
      some (busConvertOutput lanes p.convLatency (butterflyPassConcatBits p x y) t) ∧
    ((butterflyRunConvert p qc.code oc butterflyPassTwSem ins T)[1]?.bind (·[t]?)).getD none =
      some (busConvertOfFlags lanes p.convLatency (butterflyPassConcatBits p x y) t) := by
  dsimp only
  let src := butterflyRunAt (butterflyRunConcat p qc.code
    (busConvertOfButterflyLane (p.inputBitWidth+1) (p.inputBitWidth+1)
      p.binPtIn p.binPtIn qc ov).overflowCode butterflyPassTwSem ins T) T 0
  have hs : ∀ s ≤ T, (#[src][0]?.bind (·[s]?)).getD none =
      some ⟨{w:=4*p.nInputs*(p.inputBitWidth+1)},butterflyPassConcatBits p x y s⟩ := by
    intro s hs
    simpa [src,butterflyRunAt,run_sample_default] using
      butterflyPassConcat_value p hc hb hn hwi hbp _ _ ins T s tyA tyB x y
        hs hwA hwB hx hy
  have hcount : convertOfCount ((busConvertOfButterflyLane (p.inputBitWidth+1)
      (p.inputBitWidth+1) p.binPtIn p.binPtIn qc ov).convertOfParams p.convLatency) ≤
      p.inputBitWidth+1 := by
    rw [butterflyPassConvert_count]
    omega
  have h := busConvertOfButterfly_sem_values p.nInputs (p.inputBitWidth+1)
    (p.inputBitWidth+1) hn (by omega) (by omega) p.binPtIn p.binPtIn
    (by omega) (by omega) qc ov p.convLatency hcount 64 T t #[src]
    {w:=4*p.nInputs*(p.inputBitWidth+1)} (butterflyPassConcatBits p x y)
    ht rfl hs
  unfold butterflyRunConvert
  simp only [hg, not_true_eq_false, false_and, ↓reduceIte]
  rw [butterflyPassConvertPrim p hc hb hg qc ov]
  constructor
  · rw [run_lib_sample ins T _ _ 1 2 _ [src] 0 t (by omega)]
    exact h.1
  · rw [run_lib_sample ins T _ _ 1 2 _ [src] 1 t (by omega)]
    exact h.2

private theorem bfp_concat_zero (vs : List TV) (h : ∀ v ∈ vs, v.bits = 0) :
    Casper.concat (vs.map fun v => (v.bits,v.ty.w)) = 0 := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have hv : v.bits = 0 := h v (by simp)
    have ht : ∀ x ∈ vs, x.bits = 0 := by intro x hx; exact h x (by simp [hx])
    simp [Casper.concat,hv,ih ht]

theorem butterflyPassConvertFlags_zero (p : ButterflyP) (qc : BusConvertQuant)
    (ov : Ovf) (x : ℕ → ℕ) (t : ℕ) :
    busConvertOfFlags (busConvertOfButterflyLanes p.nInputs
      (p.inputBitWidth+1) (p.inputBitWidth+1) p.binPtIn p.binPtIn qc ov)
      p.convLatency x t = ⟨{w:=4*p.nInputs},0⟩ := by
  let ls := busConvertOfButterflyLanes p.nInputs (p.inputBitWidth+1)
    (p.inputBitWidth+1) p.binPtIn p.binPtIn qc ov
  have hget (i : ℕ) (hi : i < 4*p.nInputs) : busConvertOfAt ls i =
      busConvertOfButterflyLane (p.inputBitWidth+1) (p.inputBitWidth+1)
        p.binPtIn p.binPtIn qc ov := by
    change ls.getD i busConvertOfDefault = _
    rw [List.getD_eq_getElem _ _ (by simpa [ls,busConvertOfButterflyLanes] using hi)]
    simp [ls,busConvertOfButterflyLanes]
  have hlanebits (i : ℕ) (hi : i < 4*p.nInputs) :
      (busConvertOfLaneFlag ls p.convLatency x t i).bits = 0 := by
    simp [busConvertOfLaneFlag,hget i hi,convertOfFlag,
      butterflyPassConvert_zeroLost,convertOfBool,delayed]
  let vs := (List.range ls.length).map (fun i => busConvertOfLaneFlag ls p.convLatency x t i)
  have hw : (vs.map (·.ty.w)).sum = 4*p.nInputs := by
    have hty (i : ℕ) : (busConvertOfLaneFlag ls p.convLatency x t i).ty.w = 1 := rfl
    simp only [vs,List.map_map,Function.comp_def,hty]
    simp [ls,busConvertOfButterflyLanes]
  have hz : ∀ v ∈ vs, v.bits = 0 := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    exact hlanebits i (by simpa [ls,busConvertOfButterflyLanes] using List.mem_range.mp hi)
  change (⟨{w:=(vs.map (·.ty.w)).sum},
    Casper.concat (vs.map fun v => (v.bits,v.ty.w))⟩ : TV) = _
  simp [hw,bfp_concat_zero vs hz]

end Casper.Blocks
