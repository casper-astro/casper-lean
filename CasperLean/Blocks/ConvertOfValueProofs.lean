/- Exact data and stock flag contracts of the actual generated convert_of runner. -/
import CasperLean.Blocks.ConvertOfRunProofs
import CasperLean.Blocks.ConvertOfStageValueProofs

namespace Casper.Convert
open Casper.HW Casper.HW.Netlist

/-- Actual generated data output, for the declared signed finite input prefix. -/
theorem convertOf_sem_data_value (p : ConvertOfP) (hi : p.bitWidthI ≠ 0) (ho : p.bitWidthO ≠ 0)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (x : ℕ → ℕ)
    (hx : ConvertOfInputPrefix p ins T x) (ht : t ≤ T) :
    ((Netlist.sem fuel (convertOfNl p) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨convertOfOutputTy p,delayed p.latency 0 (fun s => convertOfWord p (x s)) t⟩ := by
  rw [convertOf_sem p hi ho]
  simpa [convertOfRunStreams,convertOfRunAt,run_sample_default] using
    convertOfRunData_value p ins T x hx t ht

/-- Actual generated overflow output is exactly the registered stock bit test.
Valid inspected bit positions are required, but no ideal quantization-overflow claim is made. -/
theorem convertOf_sem_flag_value (p : ConvertOfP) (hi : p.bitWidthI ≠ 0) (ho : p.bitWidthO ≠ 0)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (x : ℕ → ℕ)
    (hx : ConvertOfInputPrefix p ins T x) (hcount : convertOfCount p ≤ p.bitWidthI.toNat)
    (ht : t ≤ T) :
    ((Netlist.sem fuel (convertOfNl p) ins T)[1]?.bind (·[t]?)).getD none =
      some (convertOfBool (delayed p.latency false (fun s => convertOfFlag p (x s)) t)) := by
  rw [convertOf_sem p hi ho]
  simpa [convertOfRunStreams,convertOfRunAt,run_sample_default] using
    convertOfRunFlag_value p ins T x hx hcount t ht

/-- The actual zero-lost-bit branch always emits false, even with missing input samples. -/
theorem convertOf_sem_zeroLost_flag (p : ConvertOfP) (hi : p.bitWidthI ≠ 0) (ho : p.bitWidthO ≠ 0)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (hz : convertOfLost p = 0) (ht : t ≤ T) :
    ((Netlist.sem fuel (convertOfNl p) ins T)[1]?.bind (·[t]?)).getD none =
      some (convertOfBool false) := by
  rw [convertOf_sem p hi ho]
  simpa [convertOfRunStreams,convertOfRunAt,run_sample_default] using
    convertOfRunFlag_zeroLost p ins T hz t ht

/-- Both actual outputs start at zero until the configured latency elapses. -/
theorem convertOf_sem_startup (p : ConvertOfP) (hi : p.bitWidthI ≠ 0) (ho : p.bitWidthO ≠ 0)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (x : ℕ → ℕ)
    (hx : ConvertOfInputPrefix p ins T x) (hcount : convertOfCount p ≤ p.bitWidthI.toNat)
    (ht : t ≤ T) (hstart : t < p.latency) :
    ((Netlist.sem fuel (convertOfNl p) ins T)[0]?.bind (·[t]?)).getD none =
        some ⟨convertOfOutputTy p,0⟩ ∧
      ((Netlist.sem fuel (convertOfNl p) ins T)[1]?.bind (·[t]?)).getD none =
        some (convertOfBool false) := by
  rw [convertOf_sem_data_value p hi ho fuel T t ins x hx ht,
    convertOf_sem_flag_value p hi ho fuel T t ins x hx hcount ht]
  simp [delayed,show ¬ p.latency ≤ t by omega]

/-- After startup, data conversion and the source bit-test flag refer to the same input cycle. -/
theorem convertOf_sem_after (p : ConvertOfP) (hi : p.bitWidthI ≠ 0) (ho : p.bitWidthO ≠ 0)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (x : ℕ → ℕ)
    (hx : ConvertOfInputPrefix p ins T x) (hcount : convertOfCount p ≤ p.bitWidthI.toNat)
    (ht : t ≤ T) (hfill : p.latency ≤ t) :
    ((Netlist.sem fuel (convertOfNl p) ins T)[0]?.bind (·[t]?)).getD none =
        some ⟨convertOfOutputTy p,convertOfWord p (x (t-p.latency))⟩ ∧
      ((Netlist.sem fuel (convertOfNl p) ins T)[1]?.bind (·[t]?)).getD none =
        some (convertOfBool (convertOfFlag p (x (t-p.latency)))) := by
  rw [convertOf_sem_data_value p hi ho fuel T t ins x hx ht,
    convertOf_sem_flag_value p hi ho fuel T t ins x hx hcount ht]
  simp [delayed,hfill]

/-- The physical output API materializes exactly the input prefix used by the runner. -/
def convertOfOutInputs (inp : ℕ → ℕ → Option TV) (T : ℕ) : Array (Array (Option TV)) :=
  #[(List.range (T+1)).toArray.map (inp 1)]

private theorem cofv_inputPorts (p : ConvertOfP) :
    (convertOfDrawing p).blocks.filterMap (fun x => match x.2 with
      | .inport n => some n | _ => none) = [1] := by
  let f : CO × Prim → Option ℕ := fun (_,q) => match q with
    | .inport n => some n | _ => none
  have hp : ((List.range (convertOfCount p)).flatMap fun j =>
      [((CO.slice (j+1)),Prim.sliceU 1 (-(j : ℤ)) true),
       ((CO.invert (j+1)),Prim.inverter 0)]).filterMap f = [] := by
    simp [List.filterMap_flatMap,f]
  by_cases hz : convertOfLost p = 0
  · simp [convertOfDrawing,hz]
  · simp only [convertOfDrawing,hz,↓reduceIte]
    change ([((CO.din),Prim.inport 1),((CO.dout),Prim.outport 1),((CO.of),Prim.outport 2),
        ((CO.convert),Prim.xconvert .signed p.bitWidthO.toNat p.binaryPointO p.q p.o p.latency)] ++
      ([((CO.all0),Prim.logical .nand (convertOfCount p) (p.latency-convertOfAndLatency p)),
        ((CO.all1),Prim.logical .nand (convertOfCount p) (p.latency-convertOfAndLatency p))] ++
      (List.range (convertOfCount p)).flatMap (fun j =>
        [((CO.slice (j+1)),Prim.sliceU 1 (-(j : ℤ)) true),
         ((CO.invert (j+1)),Prim.inverter 0)]) ++
      [((CO.and),Prim.logical .and 2 (convertOfAndLatency p))])).filterMap f = [1]
    simp only [List.filterMap_append,hp]
    simp [f]

/-- Every physical output of the unchanged drawing uses its actual optional-stream runner. -/
theorem convertOfDrawing_out (p : ConvertOfP) (inp : ℕ → ℕ → Option TV) (fuel n t : ℕ) :
    (convertOfDrawing p).out inp fuel n t =
      ((convertOfRunStreams p (convertOfOutInputs inp t) t)[n-1]?.bind (·[t]?)).getD none := by
  have h : (convertOfDrawing p).out inp fuel n t =
      (((convertOfDrawing p).run (convertOfOutInputs inp t) t)[n-1]?.bind (·[t]?)).getD none := by
    unfold Netlist.out
    apply congrArg (fun source => (((convertOfDrawing p).run source t)[n-1]?.bind (·[t]?)).getD none)
    change (List.range (((convertOfDrawing p).blocks.filterMap (fun x => match x.2 with
      | .inport m => some m | _ => none)).foldl max 0)).toArray.map
        (fun k => (List.range (t+1)).toArray.map (fun s => inp (k+1) s)) = _
    rw [cofv_inputPorts]
    simp [convertOfOutInputs,List.range_succ]

  rw [h,convertOfDrawing_run]

private theorem cofv_prefix (p : ConvertOfP) (inp : ℕ → ℕ → Option TV) (t : ℕ) (x : ℕ → ℕ)
    (hx : ∀ s ≤ t, inp 1 s = some ⟨convertOfInputTy p,x s⟩) :
    ConvertOfInputPrefix p (convertOfOutInputs inp t) t x := by
  intro s hs
  simpa [convertOfOutInputs,show s < t+1 by omega] using hx s hs

/-- Generated physical data output, using only the supplied finite input prefix. -/
theorem convertOf_out_data_value (p : ConvertOfP) (hi : p.bitWidthI ≠ 0) (ho : p.bitWidthO ≠ 0)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) (x : ℕ → ℕ)
    (hx : ∀ s ≤ t, inp 1 s = some ⟨convertOfInputTy p,x s⟩)
    (nl : Netlist CO) (hg : convertOfNl p = .ok nl) :
    nl.out inp fuel 1 t = some ⟨convertOfOutputTy p,
      delayed p.latency 0 (fun s => convertOfWord p (x s)) t⟩ := by
  rw [convertOf_eq p hi ho] at hg
  cases Except.ok.inj hg
  rw [convertOfDrawing_out]
  simpa [convertOfRunStreams,convertOfRunAt,run_sample_default] using
    convertOfRunData_value p _ t x (cofv_prefix p inp t x hx) t (Nat.le_refl t)

/-- Generated physical flag output, preserving the source's overflow-bit test. -/
theorem convertOf_out_flag_value (p : ConvertOfP) (hi : p.bitWidthI ≠ 0) (ho : p.bitWidthO ≠ 0)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) (x : ℕ → ℕ)
    (hx : ∀ s ≤ t, inp 1 s = some ⟨convertOfInputTy p,x s⟩)
    (hcount : convertOfCount p ≤ p.bitWidthI.toNat)
    (nl : Netlist CO) (hg : convertOfNl p = .ok nl) :
    nl.out inp fuel 2 t = some (convertOfBool
      (delayed p.latency false (fun s => convertOfFlag p (x s)) t)) := by
  rw [convertOf_eq p hi ho] at hg
  cases Except.ok.inj hg
  rw [convertOfDrawing_out]
  simpa [convertOfRunStreams,convertOfRunAt,run_sample_default] using
    convertOfRunFlag_value p _ t x (cofv_prefix p inp t x hx) hcount t (Nat.le_refl t)

end Casper.Convert
