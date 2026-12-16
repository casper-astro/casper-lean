/- Actual cycle-zero residual progress for the original in-place graph. -/
import CasperLean.Blocks.ReorderRunInPlaceTrace
import CasperLean.Blocks.ReorderRunInPlacePositiveTrace
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem start_dead (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    let st := reorderInPlaceStart map ml bl fl b ins T
    st[16]! = none ∧ st[17]! = none ∧ st[18]! = none ∧ st[19]! = none ∧
    st[26]! = none ∧ st[28]! = none ∧ st[29]! = none ∧
    st[32+reorderInPlaceExtra b]! = none ∧ st[33+reorderInPlaceExtra b]! = none := by
  cases b <;> simp [reorderInPlaceStart,reorderInPlaceExtra]

/-- Literal first-cycle table after the ROM and its following register seed the loop. -/
def reorderInPlaceSeed (map : List ℤ) (ml bl fl : ℕ) (b : Bool) (T : ℕ) : SDRTrace :=
  let v := sdrInitialTrace (34+reorderInPlaceExtra b)
    (runPrim (reorderSyncInPlaceRaw map ml bl fl b)) T
  let z : Option TV := some ⟨{w:=Nat.log2 (map.length-1)+1},0⟩
  let row := #[(Array.replicate (T+1) (none : Option (Option TV))).set! 0 (some z)]
  (v.set! (32+reorderInPlaceExtra b) row).set! (33+reorderInPlaceExtra b) row

theorem reorderInPlacePass_seed (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) (hml : 0 < ml) :
    reorderInPlacePass map ml bl fl b ins T 0
      (sdrInitialTrace (34+reorderInPlaceExtra b)
        (runPrim (reorderSyncInPlaceRaw map ml bl fl b)) T) =
      (reorderInPlaceSeed map ml bl fl b T,true) := by
  cases b with
  | false =>
    obtain ⟨_,h17,h18,h19,h26,h28,_,h32,h33⟩ := start_dead map ml bl fl false ins T
    simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,reorderInPlaceExtra,
      Bool.false_eq_true, ite_false, Nat.add_zero] at *
    simp [reorderInPlacePass,reorderInPlaceActiveNodes,sdrVisit,sdrInitialTrace,
      reorderSyncInPlaceRaw_prim,reorderInPlacePrims,
      reorderInPlaceDrivers,reorderInPlaceExtra,reorderInPlaceActive,
      reorderInPlaceSeed,h17,h18,h19,h26,h28,h32,h33,hml,
      Prim.arity,Prim.outPorts,Prim.initNeeds,Prim.initState,Prim.stateful,Prim.latency,
      List.range_succ,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
      Option.bind_assoc,pure,Id.run,bind,Bind.bind]
  | true =>
    obtain ⟨_,h17,h18,h19,h26,h28,_,h34,h35⟩ := start_dead map ml bl fl true ins T
    simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,reorderInPlaceExtra,
      ite_true] at *
    simp [reorderInPlacePass,reorderInPlaceActiveNodes,sdrVisit,sdrInitialTrace,
      reorderSyncInPlaceRaw_prim,reorderInPlacePrims,
      reorderInPlaceDrivers,reorderInPlaceExtra,reorderInPlaceActive,
      reorderInPlaceSeed,h17,h18,h19,h26,h28,h34,h35,hml,
      Prim.arity,Prim.outPorts,Prim.initNeeds,Prim.initState,Prim.stateful,Prim.latency,
      List.range_succ,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
      Option.bind_assoc,pure,Id.run,bind,Bind.bind]



/-- The second source pass resolves both current-map ports and its Terminator. -/
def reorderInPlaceSeedMap (map : List ℤ) (ml bl fl : ℕ) (b : Bool) (T : ℕ) : SDRTrace :=
  let z : Option TV := some ⟨{w:=Nat.log2 (map.length-1)+1},0⟩
  let row := (Array.replicate (T+1) (none : Option (Option TV))).set! 0 (some z)
  let term := (Array.replicate (T+1) (none : Option (Option TV))).set! 0 (some none)
  ((reorderInPlaceSeed map ml bl fl b T).set! 28 #[row,row]).set! 29 #[term]

private theorem ripRepTwo {α : Type} (x : α) : Array.replicate 2 x = #[x,x] := rfl

private theorem ripRam_zero (init : List ℕ) (ty : Ty) (ml fan : ℕ)
    (ins : Array (Array (Option TV))) (hml : 0 < ml) :
    busDpramSem init ty ml fan ins 0 = #[#[some ⟨ty,0⟩],#[some ⟨ty,0⟩]] := by
  simp [busDpramSem,Array.range_succ,show Array.range 0 = (#[] : Array ℕ) from rfl,hml]

theorem reorderInPlacePass_seedMap (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) (hml : 0 < ml) :
    reorderInPlacePass map ml bl fl b ins T 0 (reorderInPlaceSeed map ml bl fl b T) =
      (reorderInPlaceSeedMap map ml bl fl b T,true) := by
  cases b <;>
    simp [reorderInPlacePass,reorderInPlaceActiveNodes,sdrVisit,sdrInitialTrace,
      reorderSyncInPlaceRaw_prim,reorderInPlacePrims,reorderInPlaceDrivers,
      reorderInPlaceExtra,reorderInPlaceActive,reorderInPlaceSeedMap,
      reorderInPlaceSeed,reorderInPlaceStart,ripRam_zero,ripRepTwo,hml,
      Prim.arity,Prim.outPorts,Prim.initNeeds,Prim.initState,Prim.stateful,Prim.latency,
      List.range_succ,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
      pure,Id.run,bind,Bind.bind]



def reorderInPlaceSeedMuxValue (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) : Option TV :=
  (reorderInPlaceComb (.mux 2 1)
    [reorderInPlaceSourceSample map ml bl fl b ins T 25 1 0,
     reorderInPlaceSourceSample map ml bl fl b ins T (31+reorderInPlaceExtra b) 1 0,
     some ⟨{w:=Nat.log2 (map.length-1)+1},0⟩]).map (fun v => {v with bits:=0})

def reorderInPlaceSeedMux (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) : SDRTrace :=
  (reorderInPlaceSeedMap map ml bl fl b T).set! 26
    #[(Array.replicate (T+1) (none : Option (Option TV))).set! 0
      (some (reorderInPlaceSeedMuxValue map ml bl fl b ins T))]

theorem reorderInPlacePass_seedMux (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    reorderInPlacePass map ml bl fl b ins T 0 (reorderInPlaceSeedMap map ml bl fl b T) =
      (reorderInPlaceSeedMux map ml bl fl b ins T,true) := by
  cases b <;>
    simp [reorderInPlacePass,reorderInPlaceActiveNodes,sdrVisit,sdrInitialTrace,
      reorderSyncInPlaceRaw_prim,reorderInPlacePrims,reorderInPlaceDrivers,
      reorderInPlaceExtra,reorderInPlaceActive,reorderInPlaceSeedMap,
      reorderInPlaceSeed,reorderInPlaceStart,reorderInPlaceSeedMux,reorderInPlaceSeedMuxValue,
      reorderInPlaceComb,reorderInPlaceSourceSample,reorderInPlacePort,ripRepTwo,
      Prim.arity,Prim.outPorts,Prim.initNeeds,Prim.initState,Prim.stateful,Prim.latency,
      List.range_succ,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
      Option.bind_assoc,pure,Id.run,bind,Bind.bind]
  all_goals simp only [Option.map_eq_bind,Function.comp_def]



def reorderInPlaceSeedRepValue (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) : Option TV :=
  reorderInPlaceChildSample (Netlist.sem 64 (busReplicate ⟨1,0,false,false⟩)
    #[#[reorderInPlaceSeedMuxValue map ml bl fl b ins T]] 0) 0 0

def reorderInPlaceSeedExpandValue (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) : Option TV :=
  let w := Nat.log2 (map.length-1)+1
  reorderInPlaceChildSample (Netlist.sem 64 (busExpand ⟨true,1,[w],[0],[0]⟩)
    #[#[reorderInPlaceSeedRepValue map ml bl fl b ins T]] 0) 0 0

def reorderInPlaceSeedBufferValue (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) : Option TV :=
  let w := Nat.log2 (map.length-1)+1
  reorderInPlaceChildSample (spramInitSem (2^w) (bl+fl) (spramDefaultInit (2^w))
    #[#[reorderInPlaceSeedExpandValue map ml bl fl b ins T],
      #[reorderInPlaceSourceSample map ml bl fl b ins T 15 1 0],
      #[reorderInPlaceSourceSample map ml bl fl b ins T 7 1 0]] 0) 0 0

def reorderInPlaceSeedData (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) : SDRTrace :=
  let row (v : Option TV) := #[(Array.replicate (T+1) (none : Option (Option TV))).set! 0 (some v)]
  (((reorderInPlaceSeedMux map ml bl fl b ins T).set! 17
    (row (reorderInPlaceSeedRepValue map ml bl fl b ins T))).set! 18
    (row (reorderInPlaceSeedExpandValue map ml bl fl b ins T))).set! 19
    (row (reorderInPlaceSeedBufferValue map ml bl fl b ins T))

theorem reorderInPlacePass_seedData (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    reorderInPlacePass map ml bl fl b ins T 0 (reorderInPlaceSeedMux map ml bl fl b ins T) =
      (reorderInPlaceSeedData map ml bl fl b ins T,true) := by
  cases b <;>
    simp [reorderInPlacePass,reorderInPlaceActiveNodes,sdrVisit,sdrInitialTrace,
      reorderSyncInPlaceRaw_prim,reorderInPlacePrims,reorderInPlaceDrivers,
      reorderInPlaceExtra,reorderInPlaceActive,reorderInPlaceSeedMap,
      reorderInPlaceSeed,reorderInPlaceStart,reorderInPlaceSeedMux,reorderInPlaceSeedMuxValue,
      reorderInPlaceSeedData,reorderInPlaceSeedRepValue,reorderInPlaceSeedExpandValue,
      reorderInPlaceSeedBufferValue,reorderInPlaceChildSample,
      reorderInPlaceComb,reorderInPlaceSourceSample,reorderInPlacePort,ripRepTwo,
      Prim.arity,Prim.outPorts,Prim.initNeeds,Prim.initState,Prim.stateful,Prim.latency,
      List.range_succ,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
      Option.bind_assoc,pure,Id.run,bind,Bind.bind]



def reorderInPlaceSeedFinal (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) : SDRTrace :=
  (reorderInPlaceSeedData map ml bl fl b ins T).set! 16
    #[(Array.replicate (T+1) (none : Option (Option TV))).set! 0
      (some (reorderInPlaceSeedBufferValue map ml bl fl b ins T))]

theorem reorderInPlacePass_seedFinal (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    reorderInPlacePass map ml bl fl b ins T 0 (reorderInPlaceSeedData map ml bl fl b ins T) =
      (reorderInPlaceSeedFinal map ml bl fl b ins T,true) := by
  cases b <;>
    simp [reorderInPlacePass,reorderInPlaceActiveNodes,sdrVisit,sdrInitialTrace,
      reorderSyncInPlaceRaw_prim,reorderInPlacePrims,reorderInPlaceDrivers,
      reorderInPlaceExtra,reorderInPlaceActive,reorderInPlaceSeedMap,
      reorderInPlaceSeed,reorderInPlaceStart,reorderInPlaceSeedMux,
      reorderInPlaceSeedData,reorderInPlaceSeedFinal,ripRepTwo,
      Prim.arity,Prim.outPorts,Prim.initNeeds,Prim.initState,Prim.stateful,Prim.latency,
      List.range_succ,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
      pure,Id.run,bind,Bind.bind]

theorem reorderInPlacePass_seedStop (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    reorderInPlacePass map ml bl fl b ins T 0 (reorderInPlaceSeedFinal map ml bl fl b ins T) =
      (reorderInPlaceSeedFinal map ml bl fl b ins T,false) := by
  cases b <;>
    simp [reorderInPlacePass,reorderInPlaceActiveNodes,sdrVisit,sdrInitialTrace,
      reorderSyncInPlaceRaw_prim,reorderInPlacePrims,reorderInPlaceDrivers,
      reorderInPlaceExtra,reorderInPlaceActive,reorderInPlaceSeedMap,
      reorderInPlaceSeed,reorderInPlaceStart,reorderInPlaceSeedMux,
      reorderInPlaceSeedData,reorderInPlaceSeedFinal,ripRepTwo,
      Prim.arity,Prim.outPorts,Prim.initNeeds,Prim.initState,Prim.stateful,Prim.latency,
      List.range_succ,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
      pure,Id.run,bind,Bind.bind]

/-- At cycle zero positive map latency makes exactly five productive source
passes possible, followed by the terminating inert pass. -/
theorem reorderInPlaceTick_seed (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) (hml : 0 < ml) :
    reorderInPlaceTick map ml bl fl b ins T 0
      (sdrInitialTrace (34+reorderInPlaceExtra b)
        (runPrim (reorderSyncInPlaceRaw map ml bl fl b)) T) =
      reorderInPlaceSeedFinal map ml bl fl b ins T := by
  unfold reorderInPlaceTick
  have h1 := reorderInPlacePass_seed map ml bl fl b ins T hml
  have h2 := reorderInPlacePass_seedMap map ml bl fl b ins T hml
  have h3 := reorderInPlacePass_seedMux map ml bl fl b ins T
  have h4 := reorderInPlacePass_seedData map ml bl fl b ins T
  have h5 := reorderInPlacePass_seedFinal map ml bl fl b ins T
  have h6 := reorderInPlacePass_seedStop map ml bl fl b ins T
  cases b <;> simp only [reorderInPlaceExtra, Bool.false_eq_true, ite_false, ite_true, Nat.add_zero] at h1 ⊢ <;>
    simp [List.range_succ,List.forIn_cons,h1,h2,h3,h4,h5,h6,pure,bind,Bind.bind]

end Casper.Blocks
