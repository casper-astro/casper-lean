/- Actual multi-scan runner of the unchanged convert_of drawing. -/
import CasperLean.Blocks.ConvertOfRunStructure
import CasperLean.Blocks.ConvertOfRunLemmas
import CasperLean.Blocks.ConvertOfRunZero

namespace Casper.Convert
open Casper.HW Casper.HW.Netlist

private def corValue (p : ConvertOfP) (ins : Array (Array (Option TV))) (T i : ℕ) : Array (Array (Option TV)) :=
  if i < 6 then
    #[#[convertOfRunInput ins T],#[convertOfRunAt (convertOfRunData p ins T) T 0],
      #[convertOfRunAt (convertOfRunFlag p ins T) T 0],convertOfRunData p ins T,
      convertOfRunNand p ins T true,convertOfRunNand p ins T false][i]!
  else if i < 6+2*convertOfCount p then
    if (i-6)%2=0 then convertOfRunSlice ins T ((i-6)/2) else convertOfRunInvert ins T ((i-6)/2)
  else convertOfRunFlag p ins T

private def corTable (p : ConvertOfP) (ins : Array (Array (Option TV))) (T : ℕ) : CORTable :=
  (List.range (7+2*convertOfCount p)).toArray.map (corValue p ins T)

@[simp] private theorem corTable_size (p : ConvertOfP) (ins : Array (Array (Option TV))) (T : ℕ) :
    (corTable p ins T).size = 7+2*convertOfCount p := by simp [corTable]

@[simp] private theorem corTable_get (p : ConvertOfP) (ins : Array (Array (Option TV))) (T i : ℕ)
    (hi : i < 7+2*convertOfCount p) : (corTable p ins T)[i]? = some (corValue p ins T i) := by
  simp [corTable,hi]

@[simp] private theorem corValue_slice (p : ConvertOfP) (ins : Array (Array (Option TV))) (T j : ℕ)
    (hj : j < convertOfCount p) : corValue p ins T (6+2*j) = convertOfRunSlice ins T j := by
  simp [corValue,show ¬6+2*j<6 by omega,show 6+2*j<6+2*convertOfCount p by omega]

@[simp] private theorem corValue_invert (p : ConvertOfP) (ins : Array (Array (Option TV))) (T j : ℕ)
    (hj : j < convertOfCount p) : corValue p ins T (7+2*j) = convertOfRunInvert ins T j := by
  simp [corValue,show ¬7+2*j<6 by omega,show 7+2*j<6+2*convertOfCount p by omega,
    show (7+2*j-6)%2=1 by omega,show (7+2*j-6)/2=j by omega]

@[simp] private theorem corValue_and (p : ConvertOfP) (ins : Array (Array (Option TV))) (T : ℕ) :
    corValue p ins T (6+2*convertOfCount p) = convertOfRunFlag p ins T := by
  simp [corValue,show ¬6+2*convertOfCount p<6 by omega]

private def corRank (p : ConvertOfP) (i : ℕ) : ℕ :=
  if i=2 then 2 else if i=1 ∨ i=4 ∨ i=5 ∨ i=6+2*convertOfCount p then 1 else 0

@[simp] private theorem corRank_head (p : ConvertOfP) (i : ℕ) (hi : i < 6) :
    corRank p i = #[0,1,2,0,1,1][i]! := by
  have hn : 0 < convertOfCount p := by simp [convertOfCount]
  interval_cases i <;> simp [corRank] <;> omega

@[simp] private theorem corRank_slice (p : ConvertOfP) (j : ℕ) (hj : j < convertOfCount p) :
    corRank p (6+2*j) = 0 := by
  simp only [corRank]
  split_ifs <;> omega

@[simp] private theorem corRank_invert (p : ConvertOfP) (j : ℕ) (_hj : j < convertOfCount p) :
    corRank p (7+2*j) = 0 := by
  simp only [corRank]
  split_ifs <;> omega

@[simp] private theorem corRank_and (p : ConvertOfP) : corRank p (6+2*convertOfCount p) = 1 := by
  simp [corRank,show 6+2*convertOfCount p ≠ 2 by omega]

private theorem cor_mapM_some {α β : Type} (xs : List α) (f : α → Option β) (g : α → β)
    (h : ∀ x ∈ xs, f x = some (g x)) : xs.mapM f = some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [h x (by simp),ih (fun y hy => h y (by simp [hy]))]

private theorem cor_deps_bound (p : ConvertOfP) (hz : convertOfLost p ≠ 0) (i s : ℕ)
    (hi : i < 7+2*convertOfCount p) (hs : s ∈ corDeps p i) : s < 7+2*convertOfCount p := by
  rcases cor_index_cases p hz i (by simpa [cor_length p hz] using hi) with hh | ⟨j,hj,rfl|rfl⟩ | rfl
  · rw [corDeps_head p i hh] at hs
    interval_cases i <;> simp at hs
    all_goals omega
  · simp only [corDeps_slice p j hj,List.mem_singleton] at hs
    omega
  · simp only [corDeps_invert p j hj,List.mem_singleton] at hs
    omega
  · simp [corDeps_and] at hs
    omega

private theorem cor_equations (p : ConvertOfP) (hz : convertOfLost p ≠ 0)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    RunEquations (convertOfDrawing p) ins T (corTable p ins T) := by
  intro i hi
  have hi' : i < 7+2*convertOfCount p := by simpa [cor_length p hz] using hi
  have hin : runInputs (convertOfDrawing p) T ((corTable p ins T).map some) i =
      some ((corDeps p i).map fun s => convertOfRunAt (corValue p ins T s) T 0) := by
    rw [cor_inputs p hz T i _ (by simpa [cor_length p hz] using hi')]
    apply cor_mapM_some
    intro s hs
    have hsb := cor_deps_bound p hz i s hi' hs
    simp [corTable,hsb]
  refine ⟨_,hin,?_⟩
  have hval : (corTable p ins T)[i] = corValue p ins T i := by simp [corTable]
  rw [hval]
  rcases cor_index_cases p hz i (by simpa [cor_length p hz] using hi') with hh | ⟨j,hj,rfl|rfl⟩ | rfl
  · interval_cases i
    all_goals rw [cor_runPrim p _ _ _ (cor_get_head p hz _ (by omega))]
    · rfl
    · rfl
    · simp [corDeps,corValue]
      rfl
    · rfl
    · change convertOfRunNand p ins T true = runBlockStreams ins T _
        (((List.range (convertOfCount p)).map (fun j => 7+2*j)).map _)
      simp only [List.map_map,convertOfRunNand]
      congr 1
      apply List.map_congr_left
      intro j hj
      simp [corValue_invert p ins T j (List.mem_range.mp hj)]
    · change convertOfRunNand p ins T false = runBlockStreams ins T _
        (((List.range (convertOfCount p)).map (fun j => 6+2*j)).map _)
      simp only [List.map_map,convertOfRunNand]
      congr 1
      apply List.map_congr_left
      intro j hj
      simp [corValue_slice p ins T j (List.mem_range.mp hj)]
  · rw [cor_runPrim p _ _ _ (cor_get_slice p hz j hj),corValue_slice p ins T j hj,corDeps_slice p j hj]
    rfl
  · rw [cor_runPrim p _ _ _ (cor_get_invert p hz j hj),corValue_invert p ins T j hj,corDeps_invert p j hj]
    simp only [List.map_cons,List.map_nil,corValue_slice p ins T j hj]
    rfl
  · rw [cor_runPrim p _ _ _ (cor_get_and p hz),corValue_and,corDeps_and]
    simp [convertOfRunFlag,hz,corValue]

private theorem cor_dep_ready (p : ConvertOfP) (hz : convertOfLost p ≠ 0) (i s : ℕ)
    (hi : i < 7+2*convertOfCount p) (hs : s ∈ corDeps p i) :
    corReady (corRank p) (corRank p i) i s := by
  rcases cor_index_cases p hz i (by simpa [cor_length p hz] using hi) with hh | ⟨j,hj,rfl|rfl⟩ | rfl
  · rw [corDeps_head p i hh] at hs
    interval_cases i
    all_goals simp at hs
    · subst s
      simp [corReady]
    · subst s
      simp [corReady]
    · subst s
      simp [corReady]
    · obtain ⟨j,hj,rfl⟩ := hs
      simp [corReady,corRank_invert p j hj]
    · obtain ⟨j,hj,rfl⟩ := hs
      simp [corReady,corRank_slice p j hj]
  · simp only [corDeps_slice p j hj,List.mem_singleton] at hs
    subst s
    simp [corReady,corRank_slice p j hj]
  · simp only [corDeps_invert p j hj,List.mem_singleton] at hs
    subst s
    simp [corReady,corRank_slice p j hj,corRank_invert p j hj]
  · simp [corDeps_and] at hs
    rcases hs with rfl|rfl <;>
      simp [corReady,corRank_and] <;> omega

private theorem cor_ready_inputs (p : ConvertOfP) (hz : convertOfLost p ≠ 0)
    (ins : Array (Array (Option TV))) (T pass i : ℕ) (hi : i < (corTable p ins T).size)
    (hr : corRank p i = pass) :
    runInputs (convertOfDrawing p) T (corMask (corTable p ins T) (corRank p) pass i) i =
      runInputs (convertOfDrawing p) T ((corTable p ins T).map some) i := by
  have hi' : i < 7+2*convertOfCount p := by simpa [cor_length p hz] using hi
  rw [cor_inputs p hz T i _ (by simpa [cor_length p hz] using hi'),cor_inputs p hz T i _ (by simpa [cor_length p hz] using hi')]
  apply corMapM_congr
  intro s hs
  have hsb := cor_deps_bound p hz i s hi' hs
  have hsr := cor_dep_ready p hz i s hi' hs
  rw [hr] at hsr
  simp only [corMask_get,ite_eq_left hsr]
  simp [corTable,hsb]

private theorem cor_blocked_inputs (p : ConvertOfP) (hz : convertOfLost p ≠ 0)
    (ins : Array (Array (Option TV))) (T pass i : ℕ) (hi : i < (corTable p ins T).size)
    (hr : pass < corRank p i) :
    runInputs (convertOfDrawing p) T (corMask (corTable p ins T) (corRank p) pass i) i = none := by
  have hi' : i < 7+2*convertOfCount p := by simpa [cor_length p hz] using hi
  rw [cor_inputs p hz T i _ (by simpa [cor_length p hz] using hi')]
  rcases cor_index_cases p hz i (by simpa [cor_length p hz] using hi') with hh | ⟨j,hj,rfl|rfl⟩ | rfl
  · rw [corRank_head p i hh] at hr
    interval_cases i <;> simp at hr
    · have hp : pass = 0 := by omega
      subst pass
      simp [corDeps,corMask_get,corReady]
    · have hp : pass = 0 ∨ pass = 1 := by omega
      rcases hp with rfl|rfl <;> simp [corDeps,corMask_get,corReady,show 1 < 6+2*convertOfCount p by omega]
    · have hp : pass = 0 := by omega
      subst pass
      change ((List.range (convertOfCount p)).map _).mapM _ = none
      rw [List.mapM_map,show convertOfCount p = (convertOfLost p).toNat+1 from rfl,List.range_succ_eq_map,List.mapM_cons]
      simp [corMask_get,corReady,corRank_invert p 0 (by simp [convertOfCount])]
    · have hp : pass = 0 := by omega
      subst pass
      change ((List.range (convertOfCount p)).map _).mapM _ = none
      rw [List.mapM_map,show convertOfCount p = (convertOfLost p).toNat+1 from rfl,List.range_succ_eq_map,List.mapM_cons]
      simp [corMask_get,corReady,corRank_slice p 0 (by simp [convertOfCount])]
  · simp [corRank_slice p j hj] at hr
  · simp [corRank_invert p j hj] at hr
  · have hp : pass = 0 := by simpa using hr
    subst pass
    simp [corDeps_and,corMask_get,corReady]

private theorem corRank_lt_three (p : ConvertOfP) (i : ℕ) : corRank p i < 3 := by
  unfold corRank
  split_ifs <;> omega

private theorem cor_mask_full (p : ConvertOfP) (ins : Array (Array (Option TV))) (T : ℕ) :
    corMask (corTable p ins T) (corRank p) 3 0 = (corTable p ins T).map some := by
  apply Array.ext
  · simp
  · intro i hi hj
    simp [corMask,corReady,corRank_lt_three]

private theorem cor_schedule (p : ConvertOfP) (hz : convertOfLost p ≠ 0)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    runSchedule (convertOfDrawing p) ins T = (corTable p ins T).map some := by
  let states := fun pass => corMask (corTable p ins T) (corRank p) pass 0
  have hs := runSchedule_of_scans (convertOfDrawing p) ins T 3 states
    (by simp [cor_length p hz];omega)
    (by simp [states,corMask_zero,cor_length p hz])
    (by
      intro pass hp
      have hc : corChanged (corRank p) pass (corTable p ins T).size = true := by
        simp only [corChanged,decide_eq_true_eq]
        interval_cases pass
        · exact ⟨0,by simp,by simp⟩
        · exact ⟨1,by simp;omega,by simp⟩
        · exact ⟨2,by simp;omega,by simp⟩
      simpa only [states,hc] using corScan (convertOfDrawing p) ins T (corTable p ins T) (corRank p)
        pass (by simp [cor_length p hz]) (cor_equations p hz ins T)
        (cor_ready_inputs p hz ins T pass) (cor_blocked_inputs p hz ins T pass))
    (by simp [states,cor_length p hz])
    (by
      intro i hi
      have hit : i < (corTable p ins T).size := by simpa [cor_length p hz] using hi
      change ((corMask (corTable p ins T) (corRank p) 3 0)[i]!).isSome = true
      rw [cor_mask_full,getElem!_pos _ i (by simpa using hit)]
      simp)
  simpa [states,cor_mask_full] using hs

/-- The nonzero-lost drawing's actual three-pass scheduler, for arbitrary
optional input arrays and input formats at each cycle. -/
theorem convertOfDrawing_run_nonzero (p : ConvertOfP) (hz : convertOfLost p ≠ 0)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (convertOfDrawing p).run ins T = convertOfRunStreams p ins T := by
  rw [run_eq_schedule,cor_schedule p hz ins T,cor_collect p hz]
  simp [corTable,corValue,convertOfRunStreams,convertOfRunAt,
    show 1 < 7+2*convertOfCount p by omega,show 2 < 7+2*convertOfCount p by omega]

/-- Exact enclosing runner in both generator branches. No input presence,
format, fittedness, or slice-validity assumptions are imposed. -/
theorem convertOfDrawing_run (p : ConvertOfP) (ins : Array (Array (Option TV))) (T : ℕ) :
    (convertOfDrawing p).run ins T = convertOfRunStreams p ins T := by
  by_cases hz : convertOfLost p = 0
  · exact convertOfDrawing_run_zeroLost p hz ins T
  · exact convertOfDrawing_run_nonzero p hz ins T

/-- Actual generated hierarchical semantics after the proved cleanup. -/
theorem convertOf_sem (p : ConvertOfP) (hi : p.bitWidthI ≠ 0) (ho : p.bitWidthO ≠ 0)
    (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (convertOfNl p) ins T = convertOfRunStreams p ins T := by
  rw [convertOf_eq p hi ho]
  exact convertOfDrawing_run p ins T

end Casper.Convert
