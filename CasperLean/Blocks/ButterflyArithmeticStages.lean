/- Actual add/sub and concatenation stages shared by all butterfly twiddle variants. -/
import CasperLean.Blocks.ButterflyPassStageProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- General twiddles produce one extra B component bit in the original initializer. -/
def butterflyArithmeticBWidth (p : ButterflyP) : ℕ :=
  if p.twiddleType = "twiddle_general" then p.inputBitWidth+1 else p.inputBitWidth

def butterflyArithmeticLanes (p : ButterflyP) (sub : Bool) : List BusAddsubLane :=
  busAddsubComplexLanes (busAddsubButterflyLanes p.nInputs p.inputBitWidth
    (butterflyArithmeticBWidth p) p.binPtIn p.binPtIn sub)

def butterflyArithmeticValue (p : ButterflyP) (sub : Bool) (x y : ℕ → ℕ) (t : ℕ) : TV :=
  busAddsubOutput (butterflyArithmeticLanes p sub) (butterflyPassAddL p) x y t

/-- Explicit premises about the actual twiddle child, with no ideal twiddle substituted. -/
structure ButterflyTwiddlePrefix (p : ButterflyP) (q o : ℤ)
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))
    (ins : Array (Array (Option TV))) (T : ℕ) (tyA tyB : Ty) (x y : ℕ → ℕ) : Prop where
  aWidth : tyA.w = 2*p.nInputs*p.inputBitWidth
  bWidth : tyB.w = 2*p.nInputs*butterflyArithmeticBWidth p
  aPresent : ∀ s≤T, ((butterflyRunTwiddle p q o twSem ins T)[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩
  bPresent : ∀ s≤T, ((butterflyRunTwiddle p q o twSem ins T)[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩

/-- All variants retain the original truncate/wrap arithmetic child masks. -/
theorem butterflyArithmeticPrim (p : ButterflyP) (q o : ℤ)
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV))) (sub : Bool) :
    butterflyRunPrims p q o twSem (if sub then .busSub else .busAdd) =
      .lib "casper_library_bus/bus_addsub"
        [("opmode",if sub then "1" else "0"),("csp_latency",toString (butterflyPassAddL p)),
         ("n_bits_a",mat2str (List.replicate p.nInputs (p.inputBitWidth : ℤ))),
         ("bin_pt_a",toString p.binPtIn),("type_a","1"),("misc","off"),
         ("n_bits_b",mat2str (List.replicate p.nInputs (butterflyArithmeticBWidth p : ℤ))),
         ("bin_pt_b",toString p.binPtIn),("type_b","1"),
         ("n_bits_out",toString ((butterflyArithmeticBWidth p : ℤ)+1)),
         ("bin_pt_out",toString p.binPtIn),("type_out","1"),("quantization","0"),("overflow","0")]
        2 1 (Netlist.sem 64 (busAddsub (busAddsubButterflyParams p.nInputs p.inputBitWidth
          (butterflyArithmeticBWidth p) p.binPtIn p.binPtIn sub (butterflyPassAddL p)))) := by
  have hi : (p.inputBitWidth : ℤ)+3-2 = p.inputBitWidth+1 := by omega
  by_cases hg : p.twiddleType = "twiddle_general"
  all_goals cases sub <;>
    simp [butterflyRunPrims,butterflyArithmeticBWidth,butterflyPassAddL,busAddsubButterflyParams,hg,hi]

theorem butterflyArithmeticBWidth_ge (p : ButterflyP) :
    p.inputBitWidth ≤ butterflyArithmeticBWidth p := by
  unfold butterflyArithmeticBWidth
  split <;> omega

/-- The actual arithmetic child, given finite prefixes of its actual twiddle inputs. -/
theorem butterflyArithmetic_value (p : ButterflyP) (hn : 0<p.nInputs)
    (hw : 0<p.inputBitWidth) (hbp : p.binPtIn ≤ p.inputBitWidth) (q o : ℤ)
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))
    (ins : Array (Array (Option TV))) (T t : ℕ) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (H : ButterflyTwiddlePrefix p q o twSem ins T tyA tyB x y) (ht : t≤T) (sub : Bool) :
    ((butterflyRunAdd p q o twSem ins T sub)[0]?.bind (·[t]?)).getD none =
      some (butterflyArithmeticValue p sub x y t) := by
  let srcs := #[butterflyRunAt (butterflyRunTwiddle p q o twSem ins T) T 0,
    butterflyRunAt (butterflyRunTwiddle p q o twSem ins T) T 1]
  have hwa : tyA.w = (busAddsubWidthsA (butterflyArithmeticLanes p sub)).sum := by
    simpa [butterflyArithmeticLanes,busAddsubWidthsA,busAddsubInputsA,busExpandWidths,
      busAddsubComplexLanes,busAddsubButterflyLanes,busAddsubButterflyLane,
      List.flatMap_replicate,List.map_replicate,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,
      show p.inputBitWidth+p.inputBitWidth=p.inputBitWidth*2 by omega] using H.aWidth
  have hwb : tyB.w = (busAddsubWidthsB (butterflyArithmeticLanes p sub)).sum := by
    simpa [butterflyArithmeticLanes,busAddsubWidthsB,busAddsubInputsB,busExpandWidths,
      busAddsubComplexLanes,busAddsubButterflyLanes,busAddsubButterflyLane,
      List.flatMap_replicate,List.map_replicate,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,
      show butterflyArithmeticBWidth p+butterflyArithmeticBWidth p=butterflyArithmeticBWidth p*2 by omega] using H.bWidth
  have ha : ∀ s≤T, (srcs[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩ := by
    intro s hs
    simpa [srcs,butterflyRunAt,run_sample_default] using H.aPresent s hs
  have hb : ∀ s≤T, (srcs[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩ := by
    intro s hs
    simpa [srcs,butterflyRunAt,run_sample_default] using H.bPresent s hs
  have hwide := butterflyArithmeticBWidth_ge p
  unfold butterflyRunAdd
  rw [butterflyArithmeticPrim p q o twSem sub,run_lib_sample ins T _ _ 2 1 _ _ 0 t (by omega)]
  exact busAddsubButterfly_sem_value p.nInputs p.inputBitWidth (butterflyArithmeticBWidth p)
    p.binPtIn p.binPtIn sub (butterflyPassAddL p) hn hw (by omega) hbp (by omega)
    64 T t srcs tyA tyB x y ht hwa hwb ha hb

theorem butterflyArithmeticValue_width (p : ButterflyP) (sub : Bool) (x y : ℕ → ℕ) (t : ℕ) :
    (butterflyArithmeticValue p sub x y t).ty.w = 2*p.nInputs*(butterflyArithmeticBWidth p+1) := by
  rw [butterflyArithmeticValue,busAddsubOutput_width]
  simp [butterflyArithmeticLanes,busAddsubOutputWidths,busAddsubComplexLanes,
    busAddsubButterflyLanes,busAddsubButterflyLane,List.flatMap_replicate,List.map_replicate]
  ring

/-- Sum is the high half and difference is the low half, exactly as in the source concat. -/
def butterflyArithmeticConcat (p : ButterflyP) (x y : ℕ → ℕ) (t : ℕ) : ℕ :=
  (butterflyArithmeticValue p false x y t).bits * 2^(2*p.nInputs*(butterflyArithmeticBWidth p+1)) +
    (butterflyArithmeticValue p true x y t).bits

/-- Concatenation of the actual two arithmetic child outputs, for every twiddle variant. -/
theorem butterflyArithmeticConcat_value (p : ButterflyP) (hn : 0<p.nInputs)
    (hw : 0<p.inputBitWidth) (hbp : p.binPtIn ≤ p.inputBitWidth) (q o : ℤ)
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))
    (ins : Array (Array (Option TV))) (T t : ℕ) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (H : ButterflyTwiddlePrefix p q o twSem ins T tyA tyB x y) (ht : t≤T) :
    ((butterflyRunConcat p q o twSem ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=4*p.nInputs*(butterflyArithmeticBWidth p+1)},butterflyArithmeticConcat p x y t⟩ := by
  let vp := butterflyArithmeticValue p false x y
  let vm := butterflyArithmeticValue p true x y
  have hplus : ∀ s≤T,
      (butterflyRunAt (butterflyRunAdd p q o twSem ins T false) T 0)[s]?.getD none = some (vp s) := by
    intro s hs
    simpa [butterflyRunAt,run_sample_default,vp] using
      butterflyArithmetic_value p hn hw hbp q o twSem ins T s tyA tyB x y H hs false
  have hminus : ∀ s≤T,
      (butterflyRunAt (butterflyRunAdd p q o twSem ins T true) T 0)[s]?.getD none = some (vm s) := by
    intro s hs
    simpa [butterflyRunAt,run_sample_default,vm] using
      butterflyArithmetic_value p hn hw hbp q o twSem ins T s tyA tyB x y H hs true
  have hcomb : ∀ s≤T, Prim.evalComb (.concat 2) [vp s,vm s] =
      some ⟨{w:=4*p.nInputs*(butterflyArithmeticBWidth p+1)},butterflyArithmeticConcat p x y s⟩ := by
    intro s _
    have hp : Prim.concatOk (vp s) = true := by rfl
    have hm : Prim.concatOk (vm s) = true := by rfl
    have hc : Prim.evalComb (.concat 2) [vp s,vm s] =
        some ⟨{w:=(vp s).ty.w+(vm s).ty.w},(vp s).bits*2^(vm s).ty.w+(vm s).bits⟩ := by
      simp [Prim.evalComb,hp,hm]
    rw [hc]
    simp only [vp,vm,butterflyArithmeticValue_width,Option.some.injEq,TV.mk.injEq,Ty.mk.injEq]
    simp [butterflyArithmeticConcat]
    ring
  unfold butterflyRunConcat
  simpa [butterflyRunPrims,Prim.latency,delayed] using
    run_binary_delayed ins T (.concat 2)
      (butterflyRunAt (butterflyRunAdd p q o twSem ins T false) T 0)
      (butterflyRunAt (butterflyRunAdd p q o twSem ins T true) T 0)
      rfl rfl (by intro n h; cases h) vp vm
      {w:=4*p.nInputs*(butterflyArithmeticBWidth p+1)}
      (butterflyArithmeticConcat p x y) hplus hminus hcomb t ht

end Casper.Blocks
