/- Flag-value contracts for the actual stages of the enclosing butterfly runner. -/
import CasperLean.Blocks.ButterflyFlagProofs
import CasperLean.Blocks.ButterflyRunStreams

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

variable (p : ButterflyP) (q o : ℤ)
  (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))
  (ins : Array (Array (Option TV))) (T : ℕ)

/-- The original constant node generates zero independently of all input samples. -/
theorem butterflyRunConstant_value (t : ℕ) (ht : t≤T) :
    ((butterflyRunConstant p q o twSem ins T)[0]?.bind (·[t]?)).getD none =
      some (⟨{w:=4},0⟩ : TV) := by
  simp [butterflyRunConstant,butterflyRunPrims,runBlockStreams,Prim.stateful,
    Prim.latency,Prim.evalComb,show t < T+1 by omega]
  rfl

/-- The exact munge stage is linked to the converter's actual second output. -/
theorem butterflyRunMunge_value (hn : 0<p.nInputs) (t : ℕ) (ht : t≤T) (x : TV)
    (hw : x.ty.w = 4*p.nInputs)
    (hx : ((butterflyRunConvert p q o twSem ins T)[1]?.bind (·[t]?)).getD none = some x) :
    ((butterflyRunMunge p q o twSem ins T)[0]?.bind (·[t]?)).getD none =
      some (butterflyFlagMungeValue p.nInputs x.bits) := by
  have hi : (#[butterflyRunAt (butterflyRunConvert p q o twSem ins T) T 1][0]?.bind
      (·[t]?)).getD none = some x := by
    simpa [butterflyRunAt,run_sample_default] using hx
  unfold butterflyRunMunge
  dsimp only [butterflyRunPrims]
  rw [run_lib_sample ins T _ _ 1 1 _ _ 0 t (by omega)]
  exact butterflyFlagMunge_sem_value p.nInputs hn 64 T t _ x hw ht hi

/-- The actual comparator stage combines each sum/difference flag pair, with
the original extra register and finite-prefix presence/width requirements. -/
theorem butterflyRunFlags_value (hn : 0<p.nInputs) (t : ℕ) (ht : t≤T) (x : ℕ → TV)
    (hw : ∀ s≤T, (x s).ty.w = 4*p.nInputs)
    (hx : ∀ s≤T, ((butterflyRunConvert p q o twSem ins T)[1]?.bind (·[s]?)).getD none = some (x s)) :
    ((butterflyRunFlags p q o twSem ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.nInputs},Casper.concat ((List.range p.nInputs).map fun i =>
        (delayed 1 0 (fun s => if butterflyFlagPair p.nInputs (x s).bits i ≠ 0 then 1 else 0) t,1))⟩ := by
  let xs := #[butterflyRunAt (butterflyRunConstant p q o twSem ins T) T 0,
    butterflyRunAt (butterflyRunMunge p q o twSem ins T) T 0]
  have ha (s : ℕ) (hs : s≤T) : (xs[0]?.bind (·[s]?)).getD none =
      some (⟨{w:=4},0⟩ : TV) := by
    simpa [xs,butterflyRunAt,run_sample_default] using
      butterflyRunConstant_value p q o twSem ins T s hs
  have hb (s : ℕ) (hs : s≤T) : (xs[1]?.bind (·[s]?)).getD none =
      some (butterflyFlagMungeValue p.nInputs (x s).bits) := by
    simpa [xs,butterflyRunAt,run_sample_default] using
      butterflyRunMunge_value p q o twSem ins T hn s hs (x s) (hw s hs) (hx s hs)
  unfold butterflyRunFlags
  dsimp only [butterflyRunPrims]
  rw [run_lib_sample ins T _ _ 2 1 _ _ 0 t (by omega)]
  change ((Netlist.sem 64 (busRelational (busRelationalScalarUnsignedParams 4 p.nInputs .ne 1))
    xs T)[0]?.bind (·[t]?)).getD none = _
  rw [busRelationalButterfly_sem_value p.nInputs hn 64 T xs
    (fun _ => ⟨{w:=4},0⟩) (fun s => butterflyFlagMungeValue p.nInputs (x s).bits)
    (by intros; rfl) (by intros; simp [butterflyFlagMungeValue_width,Nat.mul_comm]) ha hb t ht]
  congr 2
  apply congrArg Casper.concat
  apply List.map_congr_left
  intro i hi
  have hi' : i < p.nInputs := List.mem_range.mp hi
  apply congrArg (fun f => (delayed 1 0 f t,1))
  funext s
  simp [butterflyFlagMungeValue_field p.nInputs (x s).bits i hi',ne_comm]

/-- Physical third output of the enclosing stream expression carries the staged flags. -/
theorem butterflyRunStreams_flags_value (hn : 0<p.nInputs) (t : ℕ) (ht : t≤T) (x : ℕ → TV)
    (hw : ∀ s≤T, (x s).ty.w = 4*p.nInputs)
    (hx : ∀ s≤T, ((butterflyRunConvert p q o twSem ins T)[1]?.bind (·[s]?)).getD none = some (x s)) :
    ((butterflyRunStreams p q o twSem ins T)[2]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.nInputs},Casper.concat ((List.range p.nInputs).map fun i =>
        (delayed 1 0 (fun s => if butterflyFlagPair p.nInputs (x s).bits i ≠ 0 then 1 else 0) t,1))⟩ := by
  simpa [butterflyRunStreams,butterflyRunAt,run_sample_default] using
    butterflyRunFlags_value p q o twSem ins T hn t ht x hw hx

/-- A converter that emits all-zero stock flags gives all-zero physical flags at every cycle. -/
theorem butterflyRunStreams_flags_zero (hn : 0<p.nInputs) (t : ℕ) (ht : t≤T)
    (hx : ∀ s≤T, ((butterflyRunConvert p q o twSem ins T)[1]?.bind (·[s]?)).getD none =
      some (⟨{w:=4*p.nInputs},0⟩ : TV)) :
    ((butterflyRunStreams p q o twSem ins T)[2]?.bind (·[t]?)).getD none =
      some (⟨{w:=p.nInputs},0⟩ : TV) := by
  rw [butterflyRunStreams_flags_value p q o twSem ins T hn t ht
    (fun _ => ⟨{w:=4*p.nInputs},0⟩) (by intros; rfl) hx]
  have hz (k : ℕ) : Casper.concat (List.replicate k (0,1)) = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ,Casper.concat,ih]
  simp [butterflyFlagPair,Casper.field,delayed,hz]

end Casper.Blocks
