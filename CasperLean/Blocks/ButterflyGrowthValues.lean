/- Actual bitgrowth conversion and physical outputs for every resolved twiddle child. -/
import CasperLean.Blocks.ButterflyArithmeticStages
import CasperLean.Blocks.ButterflyControlValues
import CasperLean.Blocks.BusExpandEqualRunProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed Casper.Convert

abbrev butterflyGrowthLane (p : ButterflyP) (q : BusConvertQuant) (o : Ovf) : BusConvertLane :=
  busConvertOfButterflyLane (butterflyArithmeticBWidth p+1) (p.inputBitWidth+1)
    p.binPtIn p.binPtIn q o

abbrev butterflyGrowthLanes (p : ButterflyP) (q : BusConvertQuant) (o : Ovf) : List BusConvertLane :=
  busConvertOfButterflyLanes p.nInputs (butterflyArithmeticBWidth p+1) (p.inputBitWidth+1)
    p.binPtIn p.binPtIn q o

def butterflyGrowthData (p : ButterflyP) (q : BusConvertQuant) (o : Ovf)
    (x y : ℕ → ℕ) (t : ℕ) : TV :=
  busConvertOutput (butterflyGrowthLanes p q o) p.convLatency (butterflyArithmeticConcat p x y) t

def butterflyGrowthFlags (p : ButterflyP) (q : BusConvertQuant) (o : Ovf)
    (x y : ℕ → ℕ) (t : ℕ) : TV :=
  busConvertOfFlags (butterflyGrowthLanes p q o) p.convLatency (butterflyArithmeticConcat p x y) t

/-- The source bitgrowth converter, including its enabled stock flag port. -/
theorem butterflyGrowthConvertPrim (p : ButterflyP) (hg : p.bitgrowth=true)
    (q : BusConvertQuant) (o : Ovf)
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV))) :
    butterflyRunPrims p q.code (butterflyGrowthLane p q o).overflowCode twSem .busConvert =
      .lib "casper_library_bus/bus_convert"
        [("n_bits_in",mat2str (List.replicate (2*p.nInputs) ((butterflyArithmeticBWidth p+1 : ℕ) : ℤ))),
         ("bin_pt_in",mat2str (List.replicate (2*p.nInputs) p.binPtIn)),
         ("cmplx","on"),("n_bits_out",toString ((p.inputBitWidth+1 : ℕ) : ℤ)),
         ("bin_pt_out",toString p.binPtIn),("quantization",toString q.code),
         ("overflow",toString (butterflyGrowthLane p q o).overflowCode),
         ("misc","off"),("of","on"),("csp_latency",toString p.convLatency)] 1 2
        (Netlist.sem 64 (busConvert (busConvertOfButterflyParams p.nInputs
          (butterflyArithmeticBWidth p+1) (p.inputBitWidth+1) p.binPtIn p.binPtIn q o p.convLatency))) := by
  have hi : (p.inputBitWidth : ℤ)+3-2 = p.inputBitWidth+1 := by omega
  by_cases ht : p.twiddleType = "twiddle_general"
  all_goals simp [butterflyRunPrims,hg,ht,butterflyArithmeticBWidth,hi,
    Prim.onOff,busConvertOfButterflyParams,butterflyGrowthLane,busConvertOfButterflyLane]

/-- General twiddle's extra B bit makes the final converter lose one integer bit;
the other bitgrowth branches retain the arithmetic width. -/
theorem butterflyGrowthConvert_lost (p : ButterflyP) (q : BusConvertQuant) (o : Ovf) :
    convertOfLost ((butterflyGrowthLane p q o).convertOfParams p.convLatency) =
      if p.twiddleType="twiddle_general" then 1 else 0 := by
  by_cases ht : p.twiddleType="twiddle_general"
  all_goals simp [convertOfLost,BusConvertLane.convertOfParams,butterflyGrowthLane,
    busConvertOfButterflyLane,butterflyArithmeticBWidth,ht]

theorem butterflyGrowthConvert_count (p : ButterflyP) (q : BusConvertQuant) (o : Ovf) :
    convertOfCount ((butterflyGrowthLane p q o).convertOfParams p.convLatency) ≤
      butterflyArithmeticBWidth p+1 := by
  rw [convertOfCount,butterflyGrowthConvert_lost]
  unfold butterflyArithmeticBWidth
  split <;> simp

/-- Both physical outputs of the actual growth converter, from actual twiddle prefixes. -/
theorem butterflyGrowthConvert_values (p : ButterflyP) (hg : p.bitgrowth=true)
    (hn : 0<p.nInputs) (hw : 0<p.inputBitWidth) (hbp : p.binPtIn ≤ p.inputBitWidth)
    (q : BusConvertQuant) (o : Ovf)
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))
    (ins : Array (Array (Option TV))) (T t : ℕ) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (H : ButterflyTwiddlePrefix p q.code (butterflyGrowthLane p q o).overflowCode twSem ins T tyA tyB x y)
    (ht : t≤T) :
    ((butterflyRunConvert p q.code (butterflyGrowthLane p q o).overflowCode twSem ins T)[0]?.bind
      (·[t]?)).getD none = some (butterflyGrowthData p q o x y t) ∧
    ((butterflyRunConvert p q.code (butterflyGrowthLane p q o).overflowCode twSem ins T)[1]?.bind
      (·[t]?)).getD none = some (butterflyGrowthFlags p q o x y t) := by
  let src := butterflyRunAt (butterflyRunConcat p q.code
    (butterflyGrowthLane p q o).overflowCode twSem ins T) T 0
  have hs : ∀ s≤T, (#[src][0]?.bind (·[s]?)).getD none =
      some ⟨{w:=4*p.nInputs*(butterflyArithmeticBWidth p+1)},butterflyArithmeticConcat p x y s⟩ := by
    intro s hs
    simpa [src,butterflyRunAt,run_sample_default] using
      butterflyArithmeticConcat_value p hn hw hbp _ _ twSem ins T s tyA tyB x y H hs
  have hwide := butterflyArithmeticBWidth_ge p
  have h := busConvertOfButterfly_sem_values p.nInputs (butterflyArithmeticBWidth p+1)
    (p.inputBitWidth+1) hn (by omega) (by omega) p.binPtIn p.binPtIn (by omega) (by omega)
    q o p.convLatency (butterflyGrowthConvert_count p q o) 64 T t #[src]
    {w:=4*p.nInputs*(butterflyArithmeticBWidth p+1)} (butterflyArithmeticConcat p x y) ht rfl hs
  unfold butterflyRunConvert
  simp only [hg,not_true_eq_false,false_and,↓reduceIte]
  rw [butterflyGrowthConvertPrim p hg q o twSem]
  constructor
  · rw [run_lib_sample ins T _ _ 1 2 _ [src] 0 t (by omega)]
    exact h.1
  · rw [run_lib_sample ins T _ _ 1 2 _ [src] 1 t (by omega)]
    exact h.2

theorem butterflyGrowthData_width (p : ButterflyP) (q : BusConvertQuant) (o : Ovf)
    (x y : ℕ → ℕ) (t : ℕ) :
    (butterflyGrowthData p q o x y t).ty.w = 4*p.nInputs*(p.inputBitWidth+1) := by
  rw [butterflyGrowthData,busConvertOutput_width,busConvertOfButterfly_output_widths]
  simp

theorem butterflyGrowthFlags_width (p : ButterflyP) (q : BusConvertQuant) (o : Ovf)
    (x y : ℕ → ℕ) (t : ℕ) :
    (butterflyGrowthFlags p q o x y t).ty.w = 4*p.nInputs := by
  simp [butterflyGrowthFlags,busConvertOfFlags,butterflyGrowthLanes,busConvertOfButterflyLanes,
    busConvertOfLaneFlag,convertOfBool,List.map_map,Function.comp_def]

private theorem bfg_expand_prim (p : ButterflyP) (hg : p.bitgrowth=true) (q o : ℤ)
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV))) :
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

/-- Both physical data ports after the actual growth converter and equal splitter. -/
theorem butterflyGrowthStreams_data_value (p : ButterflyP) (hg : p.bitgrowth=true)
    (hn : 0<p.nInputs) (hw : 0<p.inputBitWidth) (hbp : p.binPtIn ≤ p.inputBitWidth)
    (q : BusConvertQuant) (o : Ovf)
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))
    (ins : Array (Array (Option TV))) (T t k : ℕ) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (H : ButterflyTwiddlePrefix p q.code (butterflyGrowthLane p q o).overflowCode twSem ins T tyA tyB x y)
    (ht : t≤T) (hk : k<2) :
    ((butterflyRunStreams p q.code (butterflyGrowthLane p q o).overflowCode twSem ins T)[k]?.bind
      (·[t]?)).getD none = some ⟨{w:=2*p.nInputs*(p.inputBitWidth+1)},
        field [2*p.nInputs*(p.inputBitWidth+1),2*p.nInputs*(p.inputBitWidth+1)]
          (butterflyGrowthData p q o x y t).bits k⟩ := by
  let src := butterflyRunAt (butterflyRunConvert p q.code
    (butterflyGrowthLane p q o).overflowCode twSem ins T) T 0
  have hs : (#[src][0]?.bind (·[t]?)).getD none = some (butterflyGrowthData p q o x y t) := by
    simpa [src,butterflyRunAt,run_sample_default] using
      (butterflyGrowthConvert_values p hg hn hw hbp q o twSem ins T t tyA tyB x y H ht).1
  have hwidth : (butterflyGrowthData p q o x y t).ty.w = 2*(2*p.nInputs*(p.inputBitWidth+1)) := by
    rw [butterflyGrowthData_width]; ring
  have heq : busExpand ⟨true,2,
      [((2*p.nInputs*(p.inputBitWidth+1) : ℕ) : ℤ),((2*p.nInputs*(p.inputBitWidth+1) : ℕ) : ℤ)],
      [0,0],[0,0]⟩ = busExpand ⟨true,2,[((2*p.nInputs*(p.inputBitWidth+1) : ℕ) : ℤ)],[0],[0]⟩ := rfl
  have h := busExpandEqual_sem_value 2 (2*p.nInputs*(p.inputBitWidth+1)) 0 false
    (by omega) (by positivity) (by omega) k 64 T t hk ht #[src]
    (butterflyGrowthData p q o x y t) hwidth hs
  have he : ((butterflyRunExpand p q.code (butterflyGrowthLane p q o).overflowCode twSem ins T)[k]?.bind
      (·[t]?)).getD none = some ⟨{w:=2*p.nInputs*(p.inputBitWidth+1)},
        field [2*p.nInputs*(p.inputBitWidth+1),2*p.nInputs*(p.inputBitWidth+1)]
          (butterflyGrowthData p q o x y t).bits k⟩ := by
    unfold butterflyRunExpand
    rw [bfg_expand_prim p hg,run_lib_sample ins T _ _ 1 2 _ [src] k t hk,heq]
    simpa [BusExpandLane.ty] using h
  interval_cases k <;> simpa [butterflyRunStreams,butterflyRunAt,run_sample_default] using he

/-- Physical flags are the original registered tests of paired stock converter flags. -/
theorem butterflyGrowthStreams_flags_value (p : ButterflyP) (hg : p.bitgrowth=true)
    (hn : 0<p.nInputs) (hw : 0<p.inputBitWidth) (hbp : p.binPtIn ≤ p.inputBitWidth)
    (q : BusConvertQuant) (o : Ovf)
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))
    (ins : Array (Array (Option TV))) (T t : ℕ) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (H : ButterflyTwiddlePrefix p q.code (butterflyGrowthLane p q o).overflowCode twSem ins T tyA tyB x y)
    (ht : t≤T) :
    ((butterflyRunStreams p q.code (butterflyGrowthLane p q o).overflowCode twSem ins T)[2]?.bind
      (·[t]?)).getD none = some ⟨{w:=p.nInputs},Casper.concat ((List.range p.nInputs).map fun i =>
        (delayed 1 0 (fun s => if butterflyFlagPair p.nInputs (butterflyGrowthFlags p q o x y s).bits i ≠ 0
          then 1 else 0) t,1))⟩ := by
  apply butterflyRunStreams_flags_value p q.code (butterflyGrowthLane p q o).overflowCode
    twSem ins T hn t ht (butterflyGrowthFlags p q o x y)
  · intro s _
    exact butterflyGrowthFlags_width p q o x y s
  · intro s hs
    exact (butterflyGrowthConvert_values p hg hn hw hbp q o twSem ins T s tyA tyB x y H hs).2

section Generated

variable (p : ButterflyP) (ha : p.async=false) (hg : p.bitgrowth=true)
  (hn : 0<p.nInputs) (hw : 0<p.inputBitWidth) (hbp : p.binPtIn ≤ p.inputBitWidth)
  (hf : p.FFTSize≠0) (htt : p.twiddleType≠"twiddle_coeff_1")
  (q : BusConvertQuant) (o : Ovf)
  (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))
  (htw : subSem (twiddle p.twiddleType (butterflyTwiddleParams p)) = .ok twSem)
  (hq : butterflyQuantCode p.quantization = .ok q.code)
  (ho : butterflyOverflowCode p.overflow = .ok (butterflyGrowthLane p q o).overflowCode)
  (fuel T t : ℕ) (ins : Array (Array (Option TV))) (tyA tyB : Ty) (x y : ℕ → ℕ)
  (H : ButterflyTwiddlePrefix p q.code (butterflyGrowthLane p q o).overflowCode twSem ins T tyA tyB x y)
  (ht : t≤T)

include ha hg hn hw hbp hf htt htw hq ho H ht

/-- Generated parent data, with the twiddle's actual finite output prefix stated explicitly. -/
theorem butterflyGrowth_sem_data_value (k : ℕ) (hk : k<2) :
    ((Netlist.sem fuel (butterfly p) ins T)[k]?.bind (·[t]?)).getD none =
      some ⟨{w:=2*p.nInputs*(p.inputBitWidth+1)},
        field [2*p.nInputs*(p.inputBitWidth+1),2*p.nInputs*(p.inputBitWidth+1)]
          (butterflyGrowthData p q o x y t).bits k⟩ := by
  rw [butterfly_sem_resolved p ha (by omega) hf htt twSem htw q.code
    (butterflyGrowthLane p q o).overflowCode hq ho]
  exact butterflyGrowthStreams_data_value p hg hn hw hbp q o twSem ins T t k tyA tyB x y H ht hk

/-- Generated parent flags retain the source converter bit tests and comparison delay. -/
theorem butterflyGrowth_sem_flags_value :
    ((Netlist.sem fuel (butterfly p) ins T)[2]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.nInputs},Casper.concat ((List.range p.nInputs).map fun i =>
        (delayed 1 0 (fun s => if butterflyFlagPair p.nInputs (butterflyGrowthFlags p q o x y s).bits i ≠ 0
          then 1 else 0) t,1))⟩ := by
  rw [butterfly_sem_resolved p ha (by omega) hf htt twSem htw q.code
    (butterflyGrowthLane p q o).overflowCode hq ho]
  exact butterflyGrowthStreams_flags_value p hg hn hw hbp q o twSem ins T t tyA tyB x y H ht

end Generated
end Casper.Blocks
