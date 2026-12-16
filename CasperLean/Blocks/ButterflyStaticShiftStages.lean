/- Actual hardcoded-shift butterfly source and flagged converter, both static choices. -/
import CasperLean.Blocks.ButterflyArithmeticStages
import CasperLean.Blocks.BusScaleRunBroadcast
import CasperLean.Blocks.BusConvertOfButterflyValues

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed Casper.Convert

def butterflyStaticShiftBp (p : ButterflyP) : ℤ :=
  p.binPtIn + if p.downshift then 1 else 0

abbrev butterflyStaticShiftLane (p : ButterflyP) (q : BusConvertQuant) (o : Ovf) :
    BusConvertLane :=
  busConvertOfButterflyLane (butterflyArithmeticBWidth p+1) p.inputBitWidth
    (butterflyStaticShiftBp p) p.binPtIn q o

abbrev butterflyStaticShiftLanes (p : ButterflyP) (q : BusConvertQuant) (o : Ovf) :
    List BusConvertLane :=
  busConvertOfButterflyLanes p.nInputs (butterflyArithmeticBWidth p+1)
    p.inputBitWidth (butterflyStaticShiftBp p) p.binPtIn q o

/-- The scale child changes its internal binary point; its physical output
retains the low packed source bits and erases lane metadata. -/
def butterflyStaticShiftBits (p : ButterflyP) (x y : ℕ → ℕ) (t : ℕ) : ℕ :=
  if p.downshift then
    butterflyArithmeticConcat p x y t % 2^(4*p.nInputs*(butterflyArithmeticBWidth p+1))
  else butterflyArithmeticConcat p x y t

def butterflyStaticShiftData (p : ButterflyP) (q : BusConvertQuant) (o : Ovf)
    (x y : ℕ → ℕ) (t : ℕ) : TV :=
  busConvertOutput (butterflyStaticShiftLanes p q o) p.convLatency
    (butterflyStaticShiftBits p x y) t

def butterflyStaticShiftFlags (p : ButterflyP) (q : BusConvertQuant) (o : Ovf)
    (x y : ℕ → ℕ) (t : ℕ) : TV :=
  busConvertOfFlags (butterflyStaticShiftLanes p q o) p.convLatency
    (butterflyStaticShiftBits p x y) t

theorem butterflyStaticShiftScalePrim (p : ButterflyP) (q o : ℤ)
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV))) :
    butterflyRunPrims p q o twSem .busScale =
      .lib "casper_library_bus/bus_scale"
        [("n_bits_in",mat2str (List.replicate (2*p.nInputs)
            (((butterflyArithmeticBWidth p+1 : ℕ) : ℤ)))),
         ("bin_pt_in",toString p.binPtIn),("cmplx","on"),
         ("scale_factor","-1"),("misc","off")] 1 1
        (Netlist.sem 64 (busScale (busScaleButterflyParams p.nInputs
          (butterflyArithmeticBWidth p+1) p.binPtIn))) := by
  have hi : (p.inputBitWidth : ℤ)+3-2 = p.inputBitWidth+1 := by omega
  by_cases ht : p.twiddleType="twiddle_general"
  all_goals simp [butterflyRunPrims,butterflyArithmeticBWidth,ht,hi,
    busScaleButterflyParams]

theorem butterflyStaticShiftConvertPrim (p : ButterflyP)
    (hg : p.bitgrowth=false) (hh : p.hardcodeShifts=true)
    (q : BusConvertQuant) (o : Ovf)
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV))) :
    butterflyRunPrims p q.code (butterflyStaticShiftLane p q o).overflowCode
      twSem .busConvert =
      .lib "casper_library_bus/bus_convert"
        [("n_bits_in",mat2str (List.replicate (2*p.nInputs)
            (((butterflyArithmeticBWidth p+1 : ℕ) : ℤ)))),
         ("bin_pt_in",mat2str (List.replicate (2*p.nInputs)
            (butterflyStaticShiftBp p))),
         ("cmplx","on"),("n_bits_out",toString (p.inputBitWidth : ℤ)),
         ("bin_pt_out",toString p.binPtIn),("quantization",toString q.code),
         ("overflow",toString (butterflyStaticShiftLane p q o).overflowCode),
         ("misc","off"),("of","on"),("csp_latency",toString p.convLatency)] 1 2
        (Netlist.sem 64 (busConvert (busConvertOfButterflyParams p.nInputs
          (butterflyArithmeticBWidth p+1) p.inputBitWidth
          (butterflyStaticShiftBp p) p.binPtIn q o p.convLatency))) := by
  have hi : (p.inputBitWidth : ℤ)+3-2 = p.inputBitWidth+1 := by omega
  by_cases ht : p.twiddleType="twiddle_general"
  all_goals cases hd : p.downshift <;>
    simp [butterflyRunPrims,hg,hh,ht,hd,butterflyArithmeticBWidth,
      butterflyStaticShiftBp,butterflyStaticShiftLane,hi,
      Prim.onOff,busConvertOfButterflyParams,busConvertOfButterflyLane]

theorem butterflyStaticShiftCount (p : ButterflyP) (hw : 0<p.inputBitWidth)
    (q : BusConvertQuant) (o : Ovf) :
    convertOfCount ((butterflyStaticShiftLane p q o).convertOfParams p.convLatency) ≤
      butterflyArithmeticBWidth p+1 := by
  by_cases ht : p.twiddleType="twiddle_general"
  all_goals cases hd : p.downshift
  all_goals simp [convertOfCount,convertOfLost,BusConvertLane.convertOfParams,
    butterflyStaticShiftLane,busConvertOfButterflyLane,
    butterflyStaticShiftBp,butterflyArithmeticBWidth,ht,hd]
  all_goals omega

/-- Actual optional scale stage when downshift is selected. -/
theorem butterflyStaticShiftScale_value (p : ButterflyP)
    (hn : 0<p.nInputs) (hw : 0<p.inputBitWidth)
    (hbp : p.binPtIn≤p.inputBitWidth) (q o : ℤ)
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))
    (ins : Array (Array (Option TV))) (T t : ℕ) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (H : ButterflyTwiddlePrefix p q o twSem ins T tyA tyB x y)
    (ht : t≤T) :
    ((butterflyRunScale p q o twSem ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=4*p.nInputs*(butterflyArithmeticBWidth p+1)},
        butterflyArithmeticConcat p x y t %
          2^(4*p.nInputs*(butterflyArithmeticBWidth p+1))⟩ := by
  let src := butterflyRunAt (butterflyRunConcat p q o twSem ins T) T 0
  have hs : (#[src][0]?.bind (·[t]?)).getD none =
      some ⟨{w:=4*p.nInputs*(butterflyArithmeticBWidth p+1)},
        butterflyArithmeticConcat p x y t⟩ := by
    simpa [src,butterflyRunAt,run_sample_default] using
      butterflyArithmeticConcat_value p hn hw hbp q o twSem ins T t tyA tyB x y H ht
  have h := busScaleButterfly_sem_value p.nInputs (butterflyArithmeticBWidth p+1)
    hn (by omega) p.binPtIn (by
      have hbwide := butterflyArithmeticBWidth_ge p
      omega) 64 T t #[src]
    ⟨{w:=4*p.nInputs*(butterflyArithmeticBWidth p+1)},butterflyArithmeticConcat p x y t⟩
    ht rfl hs
  unfold butterflyRunScale
  rw [butterflyStaticShiftScalePrim p q o twSem,
    run_lib_sample ins T _ _ 1 1 _ [src] 0 t (by omega)]
  exact h

def butterflyStaticShiftSource (p : ButterflyP) (q o : ℤ)
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  butterflyRunAt (if p.downshift then butterflyRunScale p q o twSem ins T
    else butterflyRunConcat p q o twSem ins T) T 0

/-- The converter's actual current input, before its own register. -/
theorem butterflyStaticShiftSource_value (p : ButterflyP)
    (hn : 0<p.nInputs) (hw : 0<p.inputBitWidth)
    (hbp : p.binPtIn≤p.inputBitWidth) (q o : ℤ)
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))
    (ins : Array (Array (Option TV))) (T t : ℕ) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (H : ButterflyTwiddlePrefix p q o twSem ins T tyA tyB x y)
    (ht : t≤T) :
    (butterflyStaticShiftSource p q o twSem ins T)[t]?.getD none =
      some ⟨{w:=4*p.nInputs*(butterflyArithmeticBWidth p+1)},
        butterflyStaticShiftBits p x y t⟩ := by
  cases hd : p.downshift with
  | false =>
    have h := butterflyArithmeticConcat_value p hn hw hbp q o twSem ins T t tyA tyB x y H ht
    simpa [butterflyStaticShiftSource,butterflyStaticShiftBits,hd,
      butterflyRunAt,run_sample_default] using h
  | true =>
    have h := butterflyStaticShiftScale_value p hn hw hbp q o twSem ins T t tyA tyB x y H ht
    simpa [butterflyStaticShiftSource,butterflyStaticShiftBits,hd,
      butterflyRunAt,run_sample_default] using h

/-- The actual flagged converter sees the direct concat or the low packed
bits of bus_scale, then uses the source input binary point for downshift. -/
theorem butterflyStaticShiftConvert_values (p : ButterflyP)
    (hg : p.bitgrowth=false) (hh : p.hardcodeShifts=true)
    (hn : 0<p.nInputs) (hw : 0<p.inputBitWidth)
    (hbp : p.binPtIn≤p.inputBitWidth)
    (q : BusConvertQuant) (o : Ovf)
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))
    (ins : Array (Array (Option TV))) (T t : ℕ) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (H : ButterflyTwiddlePrefix p q.code (butterflyStaticShiftLane p q o).overflowCode
      twSem ins T tyA tyB x y) (ht : t≤T) :
    ((butterflyRunConvert p q.code (butterflyStaticShiftLane p q o).overflowCode
      twSem ins T)[0]?.bind (·[t]?)).getD none =
        some (butterflyStaticShiftData p q o x y t) ∧
    ((butterflyRunConvert p q.code (butterflyStaticShiftLane p q o).overflowCode
      twSem ins T)[1]?.bind (·[t]?)).getD none =
        some (butterflyStaticShiftFlags p q o x y t) := by
  let src := butterflyStaticShiftSource p q.code
    (butterflyStaticShiftLane p q o).overflowCode twSem ins T
  have hs : ∀ s≤T, (#[src][0]?.bind (·[s]?)).getD none =
      some ⟨{w:=4*p.nInputs*(butterflyArithmeticBWidth p+1)},
        butterflyStaticShiftBits p x y s⟩ := by
    intro s hst
    simpa [src] using
      butterflyStaticShiftSource_value p hn hw hbp q.code
        (butterflyStaticShiftLane p q o).overflowCode twSem ins T s tyA tyB x y H hst
  have hbwide := butterflyArithmeticBWidth_ge p
  have hbi : butterflyStaticShiftBp p ≤ butterflyArithmeticBWidth p+1 := by
    cases hd : p.downshift <;> simp [butterflyStaticShiftBp,hd] <;> omega
  have h := busConvertOfButterfly_sem_values p.nInputs
    (butterflyArithmeticBWidth p+1) p.inputBitWidth hn (by omega) hw
    (butterflyStaticShiftBp p) p.binPtIn hbi hbp q o p.convLatency
    (butterflyStaticShiftCount p hw q o) 64 T t #[src]
    {w:=4*p.nInputs*(butterflyArithmeticBWidth p+1)}
    (butterflyStaticShiftBits p x y) ht rfl hs
  have hsrc : butterflyRunAt
      (if ¬p.bitgrowth ∧ ¬p.hardcodeShifts then
        butterflyRunMux p q.code (butterflyStaticShiftLane p q o).overflowCode twSem ins T
       else if ¬p.bitgrowth ∧ p.downshift then
        butterflyRunScale p q.code (butterflyStaticShiftLane p q o).overflowCode twSem ins T
       else butterflyRunConcat p q.code (butterflyStaticShiftLane p q o).overflowCode twSem ins T)
      T 0 = src := by
    simp [src,butterflyStaticShiftSource,hg,hh]
  unfold butterflyRunConvert
  rw [hsrc,butterflyStaticShiftConvertPrim p hg hh q o twSem]
  constructor
  · rw [run_lib_sample ins T _ _ 1 2 _ [src] 0 t (by omega)]
    exact h.1
  · rw [run_lib_sample ins T _ _ 1 2 _ [src] 1 t (by omega)]
    exact h.2

end Casper.Blocks
