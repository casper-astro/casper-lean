/- Zero map-latency startup boundary of the original in-place reorder runner.
The result concerns the transcribed scheduler and does not assert hardware behavior. -/
import CasperLean.Blocks.ReorderRunInPlacePrune

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem start_dead (map : List ℤ) (bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    let st := reorderInPlaceStart map 0 bl fl b ins T
    st[16]! = none ∧ st[17]! = none ∧ st[18]! = none ∧ st[19]! = none ∧
    st[26]! = none ∧ st[28]! = none ∧ st[29]! = none ∧
    st[32+reorderInPlaceExtra b]! = none ∧ st[33+reorderInPlaceExtra b]! = none := by
  cases b <;> simp [reorderInPlaceStart,reorderInPlaceExtra]

private theorem pass0 (map : List ℤ) (bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) :
    let nl := reorderSyncInPlaceRaw map 0 bl fl b
    let n := 34+reorderInPlaceExtra b
    let st := reorderInPlaceStart map 0 bl fl b ins 0
    let prim := runPrim nl
    let drv := runDrivers nl
    let v := sdrInitialTrace n prim 0
    sdrPass n prim drv 0 st (reorderInPlaceActive b) 0 v = (v,false) := by
  cases b with
  | false =>
    obtain ⟨_,h17,h18,h19,h26,h28,_,h32,h33⟩ := start_dead map bl fl false ins 0
    simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,reorderInPlaceExtra,
      Bool.false_eq_true, ite_false, Nat.add_zero] at *
    simp [sdrPass,sdrVisit,sdrInitialTrace,reorderSyncInPlaceRaw_prim,
      reorderSyncInPlaceRaw_drivers,reorderInPlacePrims,reorderInPlaceDrivers,
      reorderInPlaceExtra,reorderInPlaceActive,h17,h18,h19,h26,h28,h32,h33,
      Prim.arity,Prim.outPorts,Prim.initNeeds,Prim.initState,Prim.stateful,Prim.latency,
      List.range_succ,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
      Option.bind_assoc,pure,Id.run,bind,Bind.bind]
  | true =>
    obtain ⟨_,h17,h18,h19,h26,h28,_,h34,h35⟩ := start_dead map bl fl true ins 0
    simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,reorderInPlaceExtra,
      ite_true] at *
    simp [sdrPass,sdrVisit,sdrInitialTrace,reorderSyncInPlaceRaw_prim,
      reorderSyncInPlaceRaw_drivers,reorderInPlacePrims,reorderInPlaceDrivers,
      reorderInPlaceExtra,reorderInPlaceActive,h17,h18,h19,h26,h28,h34,h35,
      Prim.arity,Prim.outPorts,Prim.initNeeds,Prim.initState,Prim.stateful,Prim.latency,
      List.range_succ,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
      Option.bind_assoc,pure,Id.run,bind,Bind.bind]

private theorem replay0 (map : List ℤ) (bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) :
    let nl := reorderSyncInPlaceRaw map 0 bl fl b
    let n := 34+reorderInPlaceExtra b
    let st := reorderInPlaceStart map 0 bl fl b ins 0
    let prim := runPrim nl
    let drv := runDrivers nl
    let v := sdrInitialTrace n prim 0
    sdrReplay n prim drv 0 st (reorderInPlaceActive b) = v := by
  dsimp only
  rw [sdrReplayFactor_eq]
  unfold sdrReplayFactor
  dsimp only
  rw [List.range_succ_eq_map,List.forIn_cons]
  simp [pure,bind,Bind.bind]
  rw [List.range_succ_eq_map,List.forIn_cons]
  simp [pass0 map bl fl b ins,pure,bind,Bind.bind]
  rfl

private theorem commit0_dout (map : List ℤ) (bl fl : ℕ) (b : Bool)
    (st : RunState) (hs : st.size=34+reorderInPlaceExtra b) :
    let nl := reorderSyncInPlaceRaw map 0 bl fl b
    let n := 34+reorderInPlaceExtra b
    let prim := runPrim nl
    let drv := runDrivers nl
    let v := sdrInitialTrace n prim 0
    ((((sdrCommit n prim drv 0 st (reorderInPlaceActive b) v)[16]!).bind (·[0]?)).getD #[none])[0]?.getD none = none := by
  cases b <;> simp [sdrCommit,sdrInitialTrace,reorderInPlaceActive,reorderInPlaceExtra,
    reorderSyncInPlaceRaw_prim,reorderInPlacePrims,Prim.outPorts,List.range_succ,
    Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,hs,Id.run,pure,bind,Bind.bind]

private theorem commit0_complete (map : List ℤ) (bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) :
    let nl := reorderSyncInPlaceRaw map 0 bl fl b
    let n := 34+reorderInPlaceExtra b
    let st := reorderInPlaceStart map 0 bl fl b ins 0
    let prim := runPrim nl
    let drv := runDrivers nl
    let v := sdrInitialTrace n prim 0
    (sdrCommit n prim drv 0 st (reorderInPlaceActive b) v).map Option.isSome =
      Array.replicate n true := by
  cases b <;> simp [sdrCommit,sdrInitialTrace,reorderInPlaceActive,reorderInPlaceExtra,
    reorderSyncInPlaceRaw_prim,reorderInPlacePrims,reorderInPlaceStart,
    Prim.outPorts,List.range_succ,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    Id.run,pure,bind,Bind.bind]
  all_goals rfl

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

private theorem schedule0 (map : List ℤ) (bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) :
    let nl := reorderSyncInPlaceRaw map 0 bl fl b
    let n := 34+reorderInPlaceExtra b
    let st := reorderInPlaceStart map 0 bl fl b ins 0
    let prim := runPrim nl
    let drv := runDrivers nl
    let v := sdrInitialTrace n prim 0
    runSchedule nl ins 0 = sdrCommit n prim drv 0 st (reorderInPlaceActive b) v := by
  dsimp only
  let nl := reorderSyncInPlaceRaw map 0 bl fl b
  let n := 34+reorderInPlaceExtra b
  let st := reorderInPlaceStart map 0 bl fl b ins 0
  let final := sdrCommit n (runPrim nl) (runDrivers nl) 0 st (reorderInPlaceActive b)
    (sdrInitialTrace n (runPrim nl) 0)
  have hlen : nl.blocks.length=n := reorderSyncInPlaceRaw_length map 0 bl fl b
  have hm : final.map Option.isSome = Array.replicate n true := commit0_complete map bl fl b ins
  obtain ⟨hsize,hcomplete⟩ := complete_of_map final n hm
  have hscan : runScan nl ins 0 final = (final,false) := by
    apply runScan_complete
    simpa [hlen] using hcomplete
  have hres : runResidual nl ins 0 final = .done final := by
    apply runResidual_complete
    · simpa [hlen] using hsize
    · simpa [hlen] using hcomplete
  unfold runSchedule
  change (forIn (List.range (nl.blocks.length+2)) (Array.replicate nl.blocks.length none)
    (fun _ st =>
      let r := runScan nl ins 0 st
      if r.2 then (pure (.yield r.1) : Id (ForInStep RunState))
      else pure (runResidual nl ins 0 r.1)) : Id RunState) = pure final
  rw [hlen]
  apply forIn_three _ _ st final (fun st =>
    let r := runScan nl ins 0 st
    if r.2 then (pure (.yield r.1) : Id (ForInStep RunState))
    else pure (runResidual nl ins 0 r.1)) (by simp only [List.length_range]; dsimp [n]; omega)
  · rw [show runScan nl ins 0 (Array.replicate n none) = (st,true) from
      reorderInPlace_scan0 map 0 bl fl b ins 0]
    rfl
  · rw [show runScan nl ins 0 st = (st,false) from
      reorderInPlace_scan1 map 0 bl fl b ins 0]
    change runResidual nl ins 0 st = .yield final
    rw [show runResidual nl ins 0 st = _ from
      reorderInPlace_residual_start map 0 bl fl b ins 0]
    dsimp only [final,st,n,nl]
    rw [replay0 map bl fl b ins]
  · simp [hscan,hres,pure]

/-- In the generated in-place graph, zero map latency leaves the residual
current-map loop uncomputed at cycle zero. This is an exact model-runner
boundary, with arbitrary inputs and both source memory layouts. -/
theorem reorderInPlace_run_ml0_data_initial (map : List ℤ) (bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) :
    (((reorderSyncInPlaceRaw map 0 bl fl b).run ins 0)[2]?.bind (·[0]?)).getD none = none := by
  rw [run_eq_schedule,schedule0 map bl fl b ins,reorderInPlace_collect]
  have hs : (reorderInPlaceStart map 0 bl fl b ins 0).size = 34+reorderInPlaceExtra b := by
    cases b <;> simp [reorderInPlaceStart,reorderInPlaceExtra]
  simpa using commit0_dout map bl fl b (reorderInPlaceStart map 0 bl fl b ins 0) hs

/-- For every successful in-place source initializer at zero map latency, its
actual data output is absent at cycle zero in the transcribed scheduler. -/
theorem reorderInPlace_sem_ml0_data_initial (map : List ℤ) (bl fl : ℕ) (b : Bool)
    (order : ℕ) (hN : 2 ≤ map.length)
    (hpow : 2^(Nat.log2 (map.length-1)+1)=map.length)
    (horder : computeOrder (map.map Int.toNat)=some order) (ho : 2 < order)
    (fuel : ℕ) (ins : Array (Array (Option TV))) :
    ((Netlist.sem fuel (reorder (reorderSyncParams map 0 bl fl b)) ins 0)[2]?.bind (·[0]?)).getD none = none := by
  rw [reorderSyncInPlace_generate map 0 bl fl b order hN hpow horder ho]
  exact reorderInPlace_run_ml0_data_initial map bl fl b ins

/-- The same initial boundary at the physical source data outport. -/
theorem reorderInPlace_out_ml0_data_initial (map : List ℤ) (bl fl : ℕ) (b : Bool)
    (order : ℕ) (hN : 2 ≤ map.length)
    (hpow : 2^(Nat.log2 (map.length-1)+1)=map.length)
    (horder : computeOrder (map.map Int.toNat)=some order) (ho : 2 < order)
    (inp : ℕ → ℕ → Option TV) (fuel : ℕ) (nl : Netlist ReorderV)
    (hg : reorder (reorderSyncParams map 0 bl fl b)=.ok nl) : nl.out inp fuel 3 0=none := by
  rw [reorderSyncInPlace_generate map 0 bl fl b order hN hpow horder ho] at hg
  cases Except.ok.inj hg
  exact reorderInPlace_run_ml0_data_initial map bl fl b _

private def cb (i : ℕ) (_ : Unit) (s : ℕ × ℕ × ℕ) : Id (ForInStep (ℕ × ℕ × ℕ)) :=
  if s.1 ≠ i ∧ s.2.2 > 0 then
    pure (.yield (([0,2,3,1] : List ℕ).getD s.1 0,s.2.1+1,s.2.2-1))
  else pure (.done (s.1,s.2.1,s.2.2))
private theorem cb_unroll (i : ℕ) (s : ℕ × ℕ × ℕ) :
    (forIn ({} : Lean.Loop) s (cb i) : Id (ℕ × ℕ × ℕ)) =
      if s.1 ≠ i ∧ s.2.2 > 0 then
        forIn ({} : Lean.Loop) (([0,2,3,1] : List ℕ).getD s.1 0,s.2.1+1,s.2.2-1) (cb i)
      else s := by
  change Lean.Loop.forIn _ _ _ = _
  rw [Lean.Loop.forIn_eq_of_monadTail]
  simp [cb,pure,bind,Bind.bind]
  split_ifs <;> rfl
private theorem cycles0 : (forIn ({} : Lean.Loop) (0,1,4) (cb 0) : Id (ℕ × ℕ × ℕ)) = (0,1,4) := by
  simp [cb_unroll]
private theorem cycles1 : (forIn ({} : Lean.Loop) (2,1,4) (cb 1) : Id (ℕ × ℕ × ℕ)) = (1,3,2) := by
  simp [cb_unroll, List.getD]
private theorem cycles2 : (forIn ({} : Lean.Loop) (3,1,4) (cb 2) : Id (ℕ × ℕ × ℕ)) = (2,3,2) := by
  simp [cb_unroll, List.getD]
private theorem cycles3 : (forIn ({} : Lean.Loop) (1,1,4) (cb 3) : Id (ℕ × ℕ × ℕ)) = (3,3,2) := by
  simp [cb_unroll, List.getD]
private def ob (i : ℕ) (s : Option (Option ℕ) × ℕ) : Id (ForInStep (Option (Option ℕ) × ℕ)) := do
  let r ← forIn ({} : Lean.Loop) (([0,2,3,1] : List ℕ).getD i 0,1,4) (cb i)
  if r.1 ≠ i then return .done (some none,s.2)
  return .yield (none,Nat.lcm s.2 r.2.1)
private theorem outer :
    (forIn [0,1,2,3] (none,1) ob : Id (Option (Option ℕ) × ℕ)) = (none,3) := by
  simp [List.forIn_cons,ob,cycles0,cycles1,cycles2,cycles3,pure,bind,Bind.bind,
    List.getD,Nat.lcm]

private theorem concrete_order : computeOrder (([0,2,3,1] : List ℤ).map Int.toNat) = some 3 := by
  have h := outer
  unfold ob cb at h
  unfold computeOrder
  dsimp only
  simp only [List.map, Int.toNat, List.length, show List.range 4=[0,1,2,3] by decide]
  rw [h]
  rfl

/-- The concrete four-entry, order-three source mask requested for this
boundary is an instance of the general actual-runner result. -/
theorem reorderInPlace_ml0_four_sem_initial (fuel : ℕ)
    (ins : Array (Array (Option TV))) :
    ((Netlist.sem fuel (reorder {map:=[0,2,3,1],mapLatency:=0,bramMap:=false})
      ins 0)[2]?.bind (·[0]?)).getD none=none := by
  exact reorderInPlace_sem_ml0_data_initial [0,2,3,1] 1 0 false 3
    (by decide) (by decide) concrete_order (by decide) fuel ins

end Casper.Blocks
