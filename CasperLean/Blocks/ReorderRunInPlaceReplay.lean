import CasperLean.Blocks.ReorderRunInPlaceTrace
import CasperLean.Blocks.ReorderRunInPlaceCommit

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-- The exact final source table after its actual residual commit. -/
def reorderInPlaceFinished (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) : RunState :=
  sdrCommit (34+reorderInPlaceExtra bramMap)
    (runPrim (reorderSyncInPlaceRaw map ml bl fl bramMap))
    (runDrivers (reorderSyncInPlaceRaw map ml bl fl bramMap)) T
    (reorderInPlaceStart map ml bl fl bramMap ins T) (reorderInPlaceActive bramMap)
    (reorderInPlaceTrace map ml bl fl bramMap ins T (T+1))

/-- Source physical ports: sync and valid retain their original whole-stream
paths; data is the committed residual dout trace. Unresolved cells become missing. -/
def reorderInPlaceOutputs (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Option TV)) :=
  let st := reorderInPlaceStart map ml bl fl bramMap ins T
  let v := reorderInPlaceTrace map ml bl fl bramMap ins T (T+1)
  #[(st[13]!.bind (·[0]?)).getD (Array.replicate (T+1) none),
    (st[5]!.bind (·[0]?)).getD (Array.replicate (T+1) none),
    (((v[16]!).map (fun s => s.map (·.getD none)))[0]?).getD (Array.replicate (T+1) none)]

private theorem complete_of_map (st : RunState) (n : ℕ)
    (h : st.map Option.isSome = Array.replicate n true) :
    st.size=n ∧ ∀ i<n, (st[i]!).isSome=true := by
  have hs : st.size=n := by
    have hh := congrArg Array.size h
    simpa using hh
  refine ⟨hs,?_⟩
  intro i hi
  have hi' : i<st.size := by omega
  have hh := congrArg (fun a : Array Bool => a[i]?) h
  simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem hi',hi] at hh ⊢
  exact hh

private theorem forIn_three {α β : Type} (xs : List α) (s0 s1 sf : β)
    (f : β → Id (ForInStep β)) (hx : 3≤xs.length)
    (h0 : f s0 = .yield s1) (h1 : f s1 = .yield sf) (h2 : f sf = .done sf) :
    forIn xs s0 (fun _ s => f s) = (pure sf : Id β) := by
  cases xs with
  | nil => simp at hx
  | cons a xs =>
    cases xs with
    | nil => simp at hx
    | cons b xs =>
      cases xs with
      | nil => simp at hx
      | cons c xs =>
        simp [List.forIn_cons,h0,h1,h2,pure,bind,Bind.bind]


/-- Two original forward visits enter residual replay; committing it completes
all source table slots. No per-sample productivity or evaluator premise is needed. -/
theorem reorderInPlace_schedule (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    runSchedule (reorderSyncInPlaceRaw map ml bl fl bramMap) ins T =
      reorderInPlaceFinished map ml bl fl bramMap ins T := by
  let nl := reorderSyncInPlaceRaw map ml bl fl bramMap
  let n := 34+reorderInPlaceExtra bramMap
  let st := reorderInPlaceStart map ml bl fl bramMap ins T
  let final := reorderInPlaceFinished map ml bl fl bramMap ins T
  have hlen : nl.blocks.length=n := reorderSyncInPlaceRaw_length map ml bl fl bramMap
  have hm : final.map Option.isSome = Array.replicate n true :=
    reorderInPlaceCommit_complete map ml bl fl bramMap ins T _
  obtain ⟨hsize,hcomplete⟩ := complete_of_map final n hm
  have hscan : runScan nl ins T final = (final,false) := by
    apply runScan_complete
    simpa [hlen] using hcomplete
  have hres : runResidual nl ins T final = .done final := by
    apply runResidual_complete
    · simpa [hlen] using hsize
    · simpa [hlen] using hcomplete
  unfold runSchedule
  change (forIn (List.range (nl.blocks.length+2)) (Array.replicate nl.blocks.length none)
    (fun _ st =>
      let r := runScan nl ins T st
      if r.2 then (pure (.yield r.1) : Id (ForInStep RunState))
      else pure (runResidual nl ins T r.1)) : Id RunState) = pure final
  rw [hlen]
  apply forIn_three _ _ st final (fun st =>
    let r := runScan nl ins T st
    if r.2 then (pure (.yield r.1) : Id (ForInStep RunState))
    else pure (runResidual nl ins T r.1)) (by simp only [List.length_range]; dsimp [n]; omega)
  · rw [show runScan nl ins T (Array.replicate n none) = (st,true) from
      reorderInPlace_scan0 map ml bl fl bramMap ins T]
    rfl
  · rw [show runScan nl ins T st = (st,false) from
      reorderInPlace_scan1 map ml bl fl bramMap ins T]
    change runResidual nl ins T st = .yield final
    rw [show runResidual nl ins T st = _ from
      reorderInPlace_residual_start map ml bl fl bramMap ins T]
    dsimp only [final,reorderInPlaceFinished,st,n,nl]
    rw [reorderInPlaceReplay_trace]
  · simp [hscan,hres,pure]

/-- Actual optimized execution of the source drawing, for all latencies and
arbitrary optional/type-varying input streams. This is an execution recurrence,
not an ideal permutation or a claim that every feedback sample resolves. -/
theorem reorderSyncInPlaceRaw_run (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (reorderSyncInPlaceRaw map ml bl fl bramMap).run ins T =
      reorderInPlaceOutputs map ml bl fl bramMap ins T := by
  rw [run_eq_schedule,reorderInPlace_schedule]
  exact reorderInPlaceCommit_collect map ml bl fl bramMap ins T _

end Casper.Blocks
