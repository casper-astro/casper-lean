/- Enclosing output contracts for the bitgrowth biplex pass-through butterfly. -/
import CasperLean.Blocks.ButterflyPassStageProofs
import CasperLean.Blocks.ButterflyRunProofs
import CasperLean.Blocks.ButterflyFlagRunValues
import CasperLean.Blocks.BusExpandEqualRunProofs
import CasperLean.Blocks.ButterflySyncProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed Casper.Convert

/-- Equal-mode generation uses only the first width/BP/type vector element. -/
private theorem bfp_expand_vector_eq (w : ℕ) :
    busExpand ⟨true,2,[(w : ℤ),w],[0,0],[0,0]⟩ =
      busExpand ⟨true,2,[(w : ℤ)],[0],[0]⟩ := by
  rfl

/-- The actual converter's second physical port is constantly zero in the
equal-format bitgrowth branch, for every current input prefix. -/
theorem butterflyPassConvert_flags_zero (p : ButterflyP) (hc : p.coeffs = [0])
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
    ((butterflyRunConvert p qc.code oc butterflyPassTwSem ins T)[1]?.bind (·[t]?)).getD none =
      some (⟨{w:=4*p.nInputs},0⟩ : TV) := by
  dsimp only
  rw [(butterflyPassConvert_values p hc hb hg hn hwi hbp qc ov ins T t tyA tyB
    x y ht hwA hwB hx hy).2]
  rw [butterflyPassConvertFlags_zero]

/-- The generated parent comparator receives a zero bus and emits zero after
its own actual register, including the first cycle. -/
theorem butterflyPassStreams_flags_zero (p : ButterflyP) (hc : p.coeffs = [0])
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
    ((butterflyRunStreams p qc.code oc butterflyPassTwSem ins T)[2]?.bind (·[t]?)).getD none =
      some (⟨{w:=p.nInputs},0⟩ : TV) := by
  dsimp only
  apply butterflyRunStreams_flags_zero p qc.code _ butterflyPassTwSem ins T hn t ht
  intro s hs
  exact butterflyPassConvert_flags_zero p hc hb hg hn hwi hbp qc ov ins T s
    tyA tyB x y hs hwA hwB hx hy

/-- The physical two-port splitter keeps the source's equal-mode mask and
its explicit two-element width vector. -/
private theorem bfp_expand_prim (p : ButterflyP) (hg : p.bitgrowth = true)
    (q o : ℤ) (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV))) :
    butterflyRunPrims p q o twSem .busExpand =
      .lib "casper_library_flow_control/bus_expand"
        [("mode","divisions of equal size"),("outputNum","2"),
         ("outputWidth",mat2str [((2*p.nInputs*(p.inputBitWidth+1) : ℕ) : ℤ),
           ((2*p.nInputs*(p.inputBitWidth+1) : ℕ) : ℤ)]),
         ("outputBinaryPt","[0,0]"),("outputArithmeticType","[0,0]")]
        1 2 (Netlist.sem 64 (busExpand ⟨true,2,
          [((2*p.nInputs*(p.inputBitWidth+1) : ℕ) : ℤ),
           ((2*p.nInputs*(p.inputBitWidth+1) : ℕ) : ℤ)],[0,0],[0,0]⟩)) := by
  simp [butterflyRunPrims,hg]
  ring_nf
  simp

private theorem bfp_convert_output_width (p : ButterflyP)
    (qc : BusConvertQuant) (ov : Ovf) (x : ℕ → ℕ) (t : ℕ) :
    (busConvertOutput (busConvertOfButterflyLanes p.nInputs
      (p.inputBitWidth+1) (p.inputBitWidth+1) p.binPtIn p.binPtIn qc ov)
      p.convLatency x t).ty.w = 4*p.nInputs*(p.inputBitWidth+1) := by
  rw [busConvertOutput_width,busConvertOfButterfly_output_widths]
  simp

/-- The actual two physical data outputs select the upper/lower halves of the
converted packed word. The child splitter sets both output types unsigned BP0. -/
theorem butterflyPassStreams_data_value (p : ButterflyP) (hc : p.coeffs = [0])
    (hb : p.biplex = true) (hg : p.bitgrowth = true)
    (hn : 0 < p.nInputs) (hwi : 0 < p.inputBitWidth)
    (hbp : p.binPtIn ≤ p.inputBitWidth) (qc : BusConvertQuant) (ov : Ovf)
    (ins : Array (Array (Option TV))) (T t k : ℕ) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hk : k < 2) (ht : t ≤ T) (hwA : tyA.w = 2*p.nInputs*p.inputBitWidth)
    (hwB : tyB.w = 2*p.nInputs*p.inputBitWidth)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩) :
    let oc := (busConvertOfButterflyLane (p.inputBitWidth+1) (p.inputBitWidth+1)
      p.binPtIn p.binPtIn qc ov).overflowCode
    let z := busConvertOutput (busConvertOfButterflyLanes p.nInputs
      (p.inputBitWidth+1) (p.inputBitWidth+1) p.binPtIn p.binPtIn qc ov)
      p.convLatency (butterflyPassConcatBits p x y) t
    ((butterflyRunStreams p qc.code oc butterflyPassTwSem ins T)[k]?.bind (·[t]?)).getD none =
      some ⟨{w:=2*p.nInputs*(p.inputBitWidth+1)},
        field [2*p.nInputs*(p.inputBitWidth+1),2*p.nInputs*(p.inputBitWidth+1)] z.bits k⟩ := by
  dsimp only
  let z := busConvertOutput (busConvertOfButterflyLanes p.nInputs
      (p.inputBitWidth+1) (p.inputBitWidth+1) p.binPtIn p.binPtIn qc ov)
      p.convLatency (butterflyPassConcatBits p x y) t
  have hz : (#[butterflyRunAt (butterflyRunConvert p qc.code
      (busConvertOfButterflyLane (p.inputBitWidth+1) (p.inputBitWidth+1)
        p.binPtIn p.binPtIn qc ov).overflowCode butterflyPassTwSem ins T) T 0][0]?.bind
      (·[t]?)).getD none = some z := by
    simpa [z,butterflyRunAt,run_sample_default] using
      (butterflyPassConvert_values p hc hb hg hn hwi hbp qc ov ins T t tyA tyB
        x y ht hwA hwB hx hy).1
  have hzw : z.ty.w = 2*(2*p.nInputs*(p.inputBitWidth+1)) := by
    rw [bfp_convert_output_width]
    ring
  have heq := bfp_expand_vector_eq (2*p.nInputs*(p.inputBitWidth+1))
  have hex := busExpandEqual_sem_value 2 (2*p.nInputs*(p.inputBitWidth+1)) 0 false
    (by omega) (by positivity) (by omega) k 64 T t hk ht _ z
    (by simpa using hzw) hz
  have hres : ((butterflyRunExpand p qc.code
      (busConvertOfButterflyLane (p.inputBitWidth+1) (p.inputBitWidth+1)
        p.binPtIn p.binPtIn qc ov).overflowCode butterflyPassTwSem ins T)[k]?.bind
      (·[t]?)).getD none =
      some ⟨{w:=2*p.nInputs*(p.inputBitWidth+1)},
        field [2*p.nInputs*(p.inputBitWidth+1),2*p.nInputs*(p.inputBitWidth+1)] z.bits k⟩ := by
    unfold butterflyRunExpand
    rw [bfp_expand_prim p hg]
    rw [run_lib_sample ins T _ _ 1 2 _ _ k t hk]
    rw [heq]
    simpa [z,BusExpandLane.ty] using hex
  interval_cases k <;>
    simpa [butterflyRunStreams,butterflyRunAt,run_sample_default,z] using hres

/-- Generated parent semantics use the exact original drawing, source popup
decoding, cleanup, optimized scheduler, and the actual pass-through child. -/
theorem butterflyPass_sem (p : ButterflyP) (ha : p.async = false)
    (hn : 0 < p.nInputs) (hf : 0 < p.FFTSize)
    (hc : p.coeffs = [0]) (hb : p.biplex = true)
    (qc : BusConvertQuant) (ov : Ovf)
    (hq : butterflyQuantCode p.quantization = .ok qc.code)
    (ho : butterflyOverflowCode p.overflow = .ok
      (busConvertOfButterflyLane (p.inputBitWidth+1) (p.inputBitWidth+1)
        p.binPtIn p.binPtIn qc ov).overflowCode)
    (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (butterfly p) ins T =
      butterflyRunStreams p qc.code
        (busConvertOfButterflyLane (p.inputBitWidth+1) (p.inputBitWidth+1)
          p.binPtIn p.binPtIn qc ov).overflowCode butterflyPassTwSem ins T := by
  rw [butterfly_pass_generate p ha hn hf hc hb _ _ hq ho]
  rw [butterflyRaw_clean]
  exact butterflyRaw_run p qc.code _ butterflyPassTwSem ins T

/-- Generated physical sum/difference data ports, with arbitrary configured
quantization and wrap/saturate choices. This follows the actual parent runner. -/
theorem butterflyPass_sem_data_value (p : ButterflyP) (ha : p.async = false)
    (hn : 0 < p.nInputs) (hf : 0 < p.FFTSize)
    (hc : p.coeffs = [0]) (hb : p.biplex = true) (hg : p.bitgrowth = true)
    (hwi : 0 < p.inputBitWidth)
    (hbp : 0 ≤ p.binPtIn ∧ p.binPtIn ≤ p.inputBitWidth)
    (qc : BusConvertQuant) (ov : Ovf)
    (hq : butterflyQuantCode p.quantization = .ok qc.code)
    (ho : butterflyOverflowCode p.overflow = .ok
      (busConvertOfButterflyLane (p.inputBitWidth+1) (p.inputBitWidth+1)
        p.binPtIn p.binPtIn qc ov).overflowCode)
    (fuel T t k : ℕ) (ins : Array (Array (Option TV))) (tyA tyB : Ty)
    (x y : ℕ → ℕ) (hk : k < 2) (ht : t ≤ T)
    (hwA : tyA.w = 2*p.nInputs*p.inputBitWidth)
    (hwB : tyB.w = 2*p.nInputs*p.inputBitWidth)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩) :
    let z := busConvertOutput (busConvertOfButterflyLanes p.nInputs
      (p.inputBitWidth+1) (p.inputBitWidth+1) p.binPtIn p.binPtIn qc ov)
      p.convLatency (butterflyPassConcatBits p x y) t
    ((Netlist.sem fuel (butterfly p) ins T)[k]?.bind (·[t]?)).getD none =
      some ⟨{w:=2*p.nInputs*(p.inputBitWidth+1)},
        field [2*p.nInputs*(p.inputBitWidth+1),2*p.nInputs*(p.inputBitWidth+1)] z.bits k⟩ := by
  dsimp only
  rw [butterflyPass_sem p ha hn hf hc hb qc ov hq ho]
  exact butterflyPassStreams_data_value p hc hb hg hn hwi hbp.2 qc ov ins T t k
    tyA tyB x y hk ht hwA hwB hx hy

/-- Physical overflow flag bus of the actual generated parent is zero for
this matching-format branch, regardless of input bits and quantization. -/
theorem butterflyPass_sem_flags_zero (p : ButterflyP) (ha : p.async = false)
    (hn : 0 < p.nInputs) (hf : 0 < p.FFTSize)
    (hc : p.coeffs = [0]) (hb : p.biplex = true) (hg : p.bitgrowth = true)
    (hwi : 0 < p.inputBitWidth)
    (hbp : 0 ≤ p.binPtIn ∧ p.binPtIn ≤ p.inputBitWidth)
    (qc : BusConvertQuant) (ov : Ovf)
    (hq : butterflyQuantCode p.quantization = .ok qc.code)
    (ho : butterflyOverflowCode p.overflow = .ok
      (busConvertOfButterflyLane (p.inputBitWidth+1) (p.inputBitWidth+1)
        p.binPtIn p.binPtIn qc ov).overflowCode)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (tyA tyB : Ty)
    (x y : ℕ → ℕ) (ht : t ≤ T)
    (hwA : tyA.w = 2*p.nInputs*p.inputBitWidth)
    (hwB : tyB.w = 2*p.nInputs*p.inputBitWidth)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩) :
    ((Netlist.sem fuel (butterfly p) ins T)[2]?.bind (·[t]?)).getD none =
      some (⟨{w:=p.nInputs},0⟩ : TV) := by
  rw [butterflyPass_sem p ha hn hf hc hb qc ov hq ho]
  exact butterflyPassStreams_flags_zero p hc hb hg hn hwi hbp.2 qc ov ins T t
    tyA tyB x y ht hwA hwB hx hy

/-- The fourth physical output is the source sync with exact add and convert
register latency; its current input type persists during startup. -/
theorem butterflyPass_sem_sync_value (p : ButterflyP) (ha : p.async = false)
    (hn : 0 < p.nInputs) (hf : 0 < p.FFTSize)
    (hc : p.coeffs = [0]) (hb : p.biplex = true) (hg : p.bitgrowth = true)
    (qc : BusConvertQuant) (ov : Ovf)
    (hq : butterflyQuantCode p.quantization = .ok qc.code)
    (ho : butterflyOverflowCode p.overflow = .ok
      (busConvertOfButterflyLane (p.inputBitWidth+1) (p.inputBitWidth+1)
        p.binPtIn p.binPtIn qc ov).overflowCode)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (tyS : Ty)
    (sync : ℕ → ℕ) (ht : t ≤ T)
    (hs : ∀ s ≤ T, (ins[2]?.bind (·[s]?)).getD none = some ⟨tyS,sync s⟩) :
    ((Netlist.sem fuel (butterfly p) ins T)[3]?.bind (·[t]?)).getD none =
      some ⟨tyS,delayed (butterflyPassAddL p + p.convLatency) 0 sync t⟩ := by
  have htw : ∀ s ≤ T,
      ((butterflyRunTwiddle p qc.code
        (busConvertOfButterflyLane (p.inputBitWidth+1) (p.inputBitWidth+1)
          p.binPtIn p.binPtIn qc ov).overflowCode butterflyPassTwSem ins T)[2]?.bind
        (·[s]?)).getD none = some ⟨tyS,sync s⟩ := by
    intro s hs'
    rw [butterflyPassTwiddle_sample p _ _ ins T s 2 (by omega) hs']
    exact hs s hs'
  rw [butterflyPass_sem p ha hn hf hc hb qc ov hq ho]
  have h := butterflyRunStreams_sync_value p qc.code _ butterflyPassTwSem ins T
    t ht tyS sync htw
  simpa [butterflySyncLatency,butterflyPassAddL,hg] using h

/-- Both generated data ports carry zero bits before the converter latency
elapses, even when the add/sub children have already produced a word. -/
theorem butterflyPass_sem_data_startup (p : ButterflyP) (ha : p.async = false)
    (hn : 0 < p.nInputs) (hf : 0 < p.FFTSize)
    (hc : p.coeffs = [0]) (hb : p.biplex = true) (hg : p.bitgrowth = true)
    (hwi : 0 < p.inputBitWidth)
    (hbp : 0 ≤ p.binPtIn ∧ p.binPtIn ≤ p.inputBitWidth)
    (qc : BusConvertQuant) (ov : Ovf)
    (hq : butterflyQuantCode p.quantization = .ok qc.code)
    (ho : butterflyOverflowCode p.overflow = .ok
      (busConvertOfButterflyLane (p.inputBitWidth+1) (p.inputBitWidth+1)
        p.binPtIn p.binPtIn qc ov).overflowCode)
    (fuel T t k : ℕ) (ins : Array (Array (Option TV))) (tyA tyB : Ty)
    (x y : ℕ → ℕ) (hk : k < 2) (ht : t ≤ T) (hstart : t < p.convLatency)
    (hwA : tyA.w = 2*p.nInputs*p.inputBitWidth)
    (hwB : tyB.w = 2*p.nInputs*p.inputBitWidth)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩) :
    ((Netlist.sem fuel (butterfly p) ins T)[k]?.bind (·[t]?)).getD none =
      some (⟨{w:=2*p.nInputs*(p.inputBitWidth+1)},0⟩ : TV) := by
  rw [butterflyPass_sem_data_value p ha hn hf hc hb hg hwi hbp qc ov hq ho
    fuel T t k ins tyA tyB x y hk ht hwA hwB hx hy]
  rw [busConvertOutput_startup _ _ _ t hstart]
  simp [Casper.field]

/-- The generated sync port starts with the current input type and zero bits. -/
theorem butterflyPass_sem_sync_startup (p : ButterflyP) (ha : p.async = false)
    (hn : 0 < p.nInputs) (hf : 0 < p.FFTSize)
    (hc : p.coeffs = [0]) (hb : p.biplex = true) (hg : p.bitgrowth = true)
    (qc : BusConvertQuant) (ov : Ovf)
    (hq : butterflyQuantCode p.quantization = .ok qc.code)
    (ho : butterflyOverflowCode p.overflow = .ok
      (busConvertOfButterflyLane (p.inputBitWidth+1) (p.inputBitWidth+1)
        p.binPtIn p.binPtIn qc ov).overflowCode)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (tyS : Ty)
    (sync : ℕ → ℕ) (ht : t ≤ T)
    (hstart : t < butterflyPassAddL p + p.convLatency)
    (hs : ∀ s ≤ T, (ins[2]?.bind (·[s]?)).getD none = some ⟨tyS,sync s⟩) :
    ((Netlist.sem fuel (butterfly p) ins T)[3]?.bind (·[t]?)).getD none =
      some (⟨tyS,0⟩ : TV) := by
  rw [butterflyPass_sem_sync_value p ha hn hf hc hb hg qc ov hq ho
    fuel T t ins tyS sync ht hs]
  simp [delayed,show ¬ butterflyPassAddL p + p.convLatency ≤ t by omega]

/-- Each signed component of the packed data seen by the two physical output
ports is the exact source converter's requantize, fit, and encode operation. -/
theorem butterflyPass_data_component (p : ButterflyP) (qc : BusConvertQuant)
    (ov : Ovf) (x y : ℕ → ℕ) (t i : ℕ) (hi : i < 4*p.nInputs) :
    let w := p.inputBitWidth+1
    let z := busConvertOutput (busConvertOfButterflyLanes p.nInputs w w
      p.binPtIn p.binPtIn qc ov) p.convLatency (butterflyPassConcatBits p x y) t
    field (List.replicate (4*p.nInputs) w) z.bits i =
      delayed p.convLatency 0 (fun s => toBits w (fit ov true w
        (requant qc.mode
          (ofBits true w (field (List.replicate (4*p.nInputs) w)
            (butterflyPassConcatBits p x y s) i)) p.binPtIn p.binPtIn))) t := by
  dsimp only
  let ls := busConvertOfButterflyLanes p.nInputs (p.inputBitWidth+1)
    (p.inputBitWidth+1) p.binPtIn p.binPtIn qc ov
  have hf := busConvertOutput_field ls p.convLatency
    (butterflyPassConcatBits p x y) t i (by simpa [ls,busConvertOfButterflyLanes] using hi)
  rw [busConvertOfButterfly_output_widths] at hf
  have hget : ls.getD i ⟨⟨0,0,false⟩,0,0,false,.truncate,.wrap⟩ =
      busConvertOfButterflyLane (p.inputBitWidth+1) (p.inputBitWidth+1)
        p.binPtIn p.binPtIn qc ov := by
    rw [List.getD_eq_getElem _ _ (by simpa [ls,busConvertOfButterflyLanes] using hi)]
    simp [ls,busConvertOfButterflyLanes]
  simp only [busConvertLaneWord,hget] at hf
  simpa [ls,busConvertInputWidths,busConvertInputs,
    busExpandWidths,busConvertOfButterflyLanes,busConvertOfButterflyLane,
    BusConvertLane.outputTy,BusConvertLane.overflowCode] using hf

/-- The optimized physical output API is the proved original parent runner,
with all four source output port numbers preserved. -/
theorem butterflyPass_out (p : ButterflyP) (ha : p.async = false)
    (hn : 0 < p.nInputs) (hf : 0 < p.FFTSize)
    (hc : p.coeffs = [0]) (hb : p.biplex = true)
    (qc : BusConvertQuant) (ov : Ovf)
    (hq : butterflyQuantCode p.quantization = .ok qc.code)
    (ho : butterflyOverflowCode p.overflow = .ok
      (busConvertOfButterflyLane (p.inputBitWidth+1) (p.inputBitWidth+1)
        p.binPtIn p.binPtIn qc ov).overflowCode)
    (nl : Netlist BF) (hgen : butterfly p = .ok nl)
    (inp : ℕ → ℕ → Option TV) (fuel port t : ℕ) :
    nl.out inp fuel port t =
      ((butterflyRunStreams p qc.code
        (busConvertOfButterflyLane (p.inputBitWidth+1) (p.inputBitWidth+1)
          p.binPtIn p.binPtIn qc ov).overflowCode butterflyPassTwSem
        (butterflyRunOutInputs inp t) t)[port-1]?.bind (·[t]?)).getD none := by
  have hg := butterfly_pass_generate p ha hn hf hc hb _ _ hq ho
  rw [butterflyRaw_clean] at hg
  rw [hg] at hgen
  cases Except.ok.inj hgen
  exact butterflyRaw_out p qc.code _ butterflyPassTwSem inp fuel port t

private theorem bfp_out_input (inp : ℕ → ℕ → Option TV) (T s k : ℕ)
    (hk : k < 4) (hs : s ≤ T) :
    ((butterflyRunOutInputs inp T)[k]?.bind (·[s]?)).getD none =
      inp (k+1) s := by
  simp [butterflyRunOutInputs,hk,show s < T+1 by omega]

/-- Exact optimized `out` value for either generated data port, after source
generation succeeds. -/
theorem butterflyPass_out_data_value (p : ButterflyP) (ha : p.async = false)
    (hn : 0 < p.nInputs) (hf : 0 < p.FFTSize)
    (hc : p.coeffs = [0]) (hb : p.biplex = true) (hg : p.bitgrowth = true)
    (hwi : 0 < p.inputBitWidth)
    (hbp : 0 ≤ p.binPtIn ∧ p.binPtIn ≤ p.inputBitWidth)
    (qc : BusConvertQuant) (ov : Ovf)
    (hq : butterflyQuantCode p.quantization = .ok qc.code)
    (ho : butterflyOverflowCode p.overflow = .ok
      (busConvertOfButterflyLane (p.inputBitWidth+1) (p.inputBitWidth+1)
        p.binPtIn p.binPtIn qc ov).overflowCode)
    (nl : Netlist BF) (hgen : butterfly p = .ok nl)
    (inp : ℕ → ℕ → Option TV) (fuel t k : ℕ) (hk : k < 2)
    (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w = 2*p.nInputs*p.inputBitWidth)
    (hwB : tyB.w = 2*p.nInputs*p.inputBitWidth)
    (hx : ∀ s ≤ t, inp 1 s = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ t, inp 2 s = some ⟨tyB,y s⟩) :
    let z := busConvertOutput (busConvertOfButterflyLanes p.nInputs
      (p.inputBitWidth+1) (p.inputBitWidth+1) p.binPtIn p.binPtIn qc ov)
      p.convLatency (butterflyPassConcatBits p x y) t
    nl.out inp fuel (k+1) t =
      some ⟨{w:=2*p.nInputs*(p.inputBitWidth+1)},
        field [2*p.nInputs*(p.inputBitWidth+1),2*p.nInputs*(p.inputBitWidth+1)] z.bits k⟩ := by
  dsimp only
  rw [butterflyPass_out p ha hn hf hc hb qc ov hq ho nl hgen inp fuel (k+1) t]
  simp only [Nat.add_sub_cancel_right]
  apply butterflyPassStreams_data_value p hc hb hg hn hwi hbp.2 qc ov
    (butterflyRunOutInputs inp t) t t k tyA tyB x y hk (by omega) hwA hwB
  · intro s hs
    rw [bfp_out_input inp t s 0 (by omega) hs]
    exact hx s hs
  · intro s hs
    rw [bfp_out_input inp t s 1 (by omega) hs]
    exact hy s hs

/-- Actual optimized flag output port is zero on the matching-format branch. -/
theorem butterflyPass_out_flags_zero (p : ButterflyP) (ha : p.async = false)
    (hn : 0 < p.nInputs) (hf : 0 < p.FFTSize)
    (hc : p.coeffs = [0]) (hb : p.biplex = true) (hg : p.bitgrowth = true)
    (hwi : 0 < p.inputBitWidth)
    (hbp : 0 ≤ p.binPtIn ∧ p.binPtIn ≤ p.inputBitWidth)
    (qc : BusConvertQuant) (ov : Ovf)
    (hq : butterflyQuantCode p.quantization = .ok qc.code)
    (ho : butterflyOverflowCode p.overflow = .ok
      (busConvertOfButterflyLane (p.inputBitWidth+1) (p.inputBitWidth+1)
        p.binPtIn p.binPtIn qc ov).overflowCode)
    (nl : Netlist BF) (hgen : butterfly p = .ok nl)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w = 2*p.nInputs*p.inputBitWidth)
    (hwB : tyB.w = 2*p.nInputs*p.inputBitWidth)
    (hx : ∀ s ≤ t, inp 1 s = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ t, inp 2 s = some ⟨tyB,y s⟩) :
    nl.out inp fuel 3 t = some (⟨{w:=p.nInputs},0⟩ : TV) := by
  rw [butterflyPass_out p ha hn hf hc hb qc ov hq ho nl hgen inp fuel 3 t]
  change ((butterflyRunStreams p qc.code _ butterflyPassTwSem
    (butterflyRunOutInputs inp t) t)[2]?.bind (·[t]?)).getD none = _
  apply butterflyPassStreams_flags_zero p hc hb hg hn hwi hbp.2 qc ov
    (butterflyRunOutInputs inp t) t t tyA tyB x y (by omega) hwA hwB
  · intro s hs
    rw [bfp_out_input inp t s 0 (by omega) hs]
    exact hx s hs
  · intro s hs
    rw [bfp_out_input inp t s 1 (by omega) hs]
    exact hy s hs

/-- Actual optimized sync port preserves its input type and has the exact
source adder plus converter delay. -/
theorem butterflyPass_out_sync_value (p : ButterflyP) (ha : p.async = false)
    (hn : 0 < p.nInputs) (hf : 0 < p.FFTSize)
    (hc : p.coeffs = [0]) (hb : p.biplex = true) (hg : p.bitgrowth = true)
    (qc : BusConvertQuant) (ov : Ovf)
    (hq : butterflyQuantCode p.quantization = .ok qc.code)
    (ho : butterflyOverflowCode p.overflow = .ok
      (busConvertOfButterflyLane (p.inputBitWidth+1) (p.inputBitWidth+1)
        p.binPtIn p.binPtIn qc ov).overflowCode)
    (nl : Netlist BF) (hgen : butterfly p = .ok nl)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) (tyS : Ty)
    (sync : ℕ → ℕ)
    (hs : ∀ s ≤ t, inp 3 s = some ⟨tyS,sync s⟩) :
    nl.out inp fuel 4 t =
      some ⟨tyS,delayed (butterflyPassAddL p + p.convLatency) 0 sync t⟩ := by
  rw [butterflyPass_out p ha hn hf hc hb qc ov hq ho nl hgen inp fuel 4 t]
  change ((butterflyRunStreams p qc.code _ butterflyPassTwSem
    (butterflyRunOutInputs inp t) t)[3]?.bind (·[t]?)).getD none = _
  have htw : ∀ s ≤ t,
      ((butterflyRunTwiddle p qc.code
        (busConvertOfButterflyLane (p.inputBitWidth+1) (p.inputBitWidth+1)
          p.binPtIn p.binPtIn qc ov).overflowCode butterflyPassTwSem
        (butterflyRunOutInputs inp t) t)[2]?.bind (·[s]?)).getD none =
          some ⟨tyS,sync s⟩ := by
    intro s hst
    rw [butterflyPassTwiddle_sample p _ _ _ t s 2 (by omega) hst]
    rw [bfp_out_input inp t s 2 (by omega) hst]
    exact hs s hst
  have h := butterflyRunStreams_sync_value p qc.code _ butterflyPassTwSem
    (butterflyRunOutInputs inp t) t t (by omega) tyS sync htw
  simpa [butterflySyncLatency,butterflyPassAddL,hg] using h

end Casper.Blocks
