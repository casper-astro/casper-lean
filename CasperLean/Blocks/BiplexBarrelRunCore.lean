/- The original barrel drawing's three scheduling scans, including optional samples. -/
import CasperLean.Blocks.BiplexBarrelRunStreams

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

def bcbDrivers (async : Bool) : Array (Array (Option (ℕ × ℕ))) :=
  #[#[],#[],#[some (3,1)],#[some (1,1)],#[],#[some (6,1)],
    #[some (10,1),some (4,1),some (7,1)],#[],#[some (9,1)],
    #[some (10,1),some (7,1),some (4,1)],#[some (0,1)]] ++
  if async then #[#[],#[some (13,1)],#[some (11,1)]] else #[]

set_option maxRecDepth 10000 in
theorem bcbDrivers_eq (async : Bool) :
    runDrivers (biplexBarrelRaw async)=bcbDrivers async := by
  cases async <;> simp [runDrivers,biplexBarrelRaw,Netlist.driver,Prim.arity,
    List.findIdx?_cons,List.range_succ,bcbDrivers]

def bcbPrims (async : Bool) : Array Prim :=
  #[.inport 1,.inport 2,.outport 1,.delay 1 true,.inport 3,.outport 2,
    .mux 2 1,.inport 4,.outport 3,.mux 2 1,.sliceU 1 0 false] ++
  if async then #[.inport 5,.outport 4,.delay 1 true] else #[]

theorem bcbPrim_eq (async : Bool) (i : ℕ) :
    runPrim (biplexBarrelRaw async) i=(bcbPrims async)[i]?.getD (.inport 0) := by
  cases async <;> simp [runPrim,biplexBarrelRaw,bcbPrims]

theorem bcbRaw_length (async : Bool) :
    (biplexBarrelRaw async).blocks.length=(if async then 14 else 11) := by
  cases async <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem bcbScan_first (async : Bool) (ins : Array BcbStream) (T : ℕ) :
    runScan (biplexBarrelRaw async) ins T (bcbScanInitial async)=
      (bcbScanOne async ins T,true) := by
  cases async <;> rw [runScan_eq_foldl,bcbRaw_length]
  all_goals simp [runStep,runInputs,bcbPrim_eq,bcbDrivers_eq,bcbPrims,bcbDrivers,
    Prim.arity,List.range_succ,bcbScanInitial,bcbScanOne,
    bcbInput,bcbSlice,bcbSyncDelay,bcbValidDelay,bcbAt,
    Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.replicate_succ]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem bcbScan_second (async : Bool) (ins : Array BcbStream) (T : ℕ) :
    runScan (biplexBarrelRaw async) ins T (bcbScanOne async ins T)=
      (bcbScanTwo async ins T,true) := by
  cases async <;> rw [runScan_eq_foldl,bcbRaw_length]
  all_goals simp [runStep,runInputs,bcbPrim_eq,bcbDrivers_eq,bcbPrims,bcbDrivers,
    Prim.arity,List.range_succ,bcbScanOne,bcbScanTwo,bcbMux,bcbOut,bcbAt,
    Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem bcbScan_third (async : Bool) (ins : Array BcbStream) (T : ℕ) :
    runScan (biplexBarrelRaw async) ins T (bcbScanTwo async ins T)=
      (bcbScanThree async ins T,true) := by
  cases async <;> rw [runScan_eq_foldl,bcbRaw_length]
  all_goals simp [runStep,runInputs,bcbPrim_eq,bcbDrivers_eq,bcbPrims,bcbDrivers,
    Prim.arity,List.range_succ,bcbScanTwo,bcbScanThree,bcbOut,bcbAt,
    Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]

end Casper.Blocks
