/- Actual one-scan runner and physical output collection for synchronous biplex. -/
import CasperLean.Blocks.BiplexCoreRunEquations

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

private theorem bcs_fold_max_zero (n : ℕ) :
    (List.replicate n 0).foldl max 0=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [List.replicate_succ,List.foldl_cons,Nat.max_self] using ih

private theorem bcs_find_false (xs : List ℕ) :
    xs.findIdx? (fun _ => false)=none := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.findIdx?_cons,ih]

theorem bcsRaw_collect (p : BiplexCoreP) (children : ℕ → Netlist FSN)
    (T : ℕ) (st : RunState) :
    runCollect (bcsRaw p children) T st =
      #[(st[8+p.FFTSize]!.bind (·[0]?)).getD (Array.replicate (T+1) none),
        (st[5+p.FFTSize]!.bind (·[0]?)).getD (Array.replicate (T+1) none),
        (st[6+p.FFTSize]!.bind (·[0]?)).getD (Array.replicate (T+1) none),
        (st[7+p.FFTSize]!.bind (·[0]?)).getD (Array.replicate (T+1) none)] := by
  simp [runCollect,bcsRaw,bcsKeys,bcsPrim,List.findIdx?_cons,Function.comp_def,
    bcs_fold_max_zero,bcs_find_false,Array.range_succ,
    show Array.range 0=(#[] : Array ℕ) from rfl,
    Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

theorem bcsRaw_schedule (p : BiplexCoreP)
    (children : ℕ → Netlist FSN) (ha : p.async=false)
    (hf : 1≤p.FFTSize) (ins : Array BcsStream) (T : ℕ) :
    runSchedule (bcsRaw p children) ins T=(bcsTable p children ins T).map some := by
  let table := bcsTable p children ins T
  let states : ℕ → RunState := fun k =>
    if k=0 then Array.replicate (bcsRaw p children).blocks.length none else table.map some
  have hsize : table.size=(bcsRaw p children).blocks.length :=
    bcsTable_raw_size p children ins T
  have hn : 0<(bcsRaw p children).blocks.length := by simp [bcsRaw]
  have h := runSchedule_of_scans (bcsRaw p children) ins T 1 states (by omega)
    (by simp [states])
    (by intro k hk
        have hz : k=0 := by omega
        subst k
        simpa [states] using runScan_of_topological (bcsRaw p children) ins T table hsize
          (bcsRaw_topological p children ha hf)
          (bcsRaw_equations p children ha hf ins T) hn)
    (by simp [states,hsize])
    (by intro i hi
        change ((table.map some)[i]!).isSome=true
        rw [getElem!_pos _ i (by simpa [hsize] using hi)]
        simp)
  simpa [states,table] using h

theorem bcsRaw_run (p : BiplexCoreP)
    (children : ℕ → Netlist FSN) (ha : p.async=false)
    (hf : 1≤p.FFTSize) (ins : Array BcsStream) (T : ℕ) :
    (bcsRaw p children).run ins T =
      #[bcsAt (bcsStageOutputs p children ins T p.FFTSize) T 3,
        bcsAt (bcsStageOutputs p children ins T p.FFTSize) T 0,
        bcsAt (bcsStageOutputs p children ins T p.FFTSize) T 1,
        bcsAt (bcsStageOutputs p children ins T p.FFTSize) T 2] := by
  rw [run_eq_schedule,bcsRaw_schedule p children ha hf ins T,
    bcsRaw_collect]
  have hget (key : BiplexNode) (hk : key ∈ bcsKeys p) :
      (bcsTable p children ins T)[bcsIndex p key]! =
        bcsValue p children ins T key := by
    have h := bcsTable_get p children ins T key hk
    have hi : bcsIndex p key < (bcsTable p children ins T).size := by
      obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp (bcsKeys_index_get p key hk)
      simpa [bcsTable] using hi
    rw [Array.getElem?_eq_some_getElem! _ _ hi] at h
    exact Option.some.inj h
  have hsync : (bcsTable p children ins T)[8+p.FFTSize]! =
      #[bcsAt (bcsStageOutputs p children ins T p.FFTSize) T 3] := by
    simpa [bcsIndex,bcsValue,bcsPrim,runBlockStreams] using
      hget .syncOut (by simp [bcsKeys])
  have hout1 : (bcsTable p children ins T)[5+p.FFTSize]! =
      #[bcsAt (bcsStageOutputs p children ins T p.FFTSize) T 0] := by
    simpa [bcsIndex,bcsValue,bcsPrim,runBlockStreams] using
      hget .out1 (by simp [bcsKeys])
  have hout2 : (bcsTable p children ins T)[6+p.FFTSize]! =
      #[bcsAt (bcsStageOutputs p children ins T p.FFTSize) T 1] := by
    simpa [bcsIndex,bcsValue,bcsPrim,runBlockStreams] using
      hget .out2 (by simp [bcsKeys])
  have hof : (bcsTable p children ins T)[7+p.FFTSize]! =
      #[bcsAt (bcsStageOutputs p children ins T p.FFTSize) T 2] := by
    simpa [bcsIndex,bcsValue,bcsPrim,runBlockStreams] using
      hget .ofOut (by simp [bcsKeys])
  have hi0 : 8+p.FFTSize < (bcsTable p children ins T).size := by simp
  have hi1 : 5+p.FFTSize < (bcsTable p children ins T).size := by simp
  have hi2 : 6+p.FFTSize < (bcsTable p children ins T).size := by simp
  have hi3 : 7+p.FFTSize < (bcsTable p children ins T).size := by simp
  rw [getElem!_pos (bcsTable p children ins T) (8+p.FFTSize) hi0] at hsync
  rw [getElem!_pos (bcsTable p children ins T) (5+p.FFTSize) hi1] at hout1
  rw [getElem!_pos (bcsTable p children ins T) (6+p.FFTSize) hi2] at hout2
  rw [getElem!_pos (bcsTable p children ins T) (7+p.FFTSize) hi3] at hof
  simp [hsync,hout1,hout2,hof,bcsAt]

/-- Exact enclosing run of the uncleaned source graph with bound child runners. -/
theorem biplexCore_bound_run (p : BiplexCoreP)
    (children : ℕ → Netlist FSN) (ha : p.async=false)
    (hf : 1≤p.FFTSize) (ins : Array BcsStream) (T : ℕ) :
    (biplexCoreRaw p (biplexCoreBoundStages p children)).run ins T =
      #[bcsAt (bcsStageOutputs p children ins T p.FFTSize) T 3,
        bcsAt (bcsStageOutputs p children ins T p.FFTSize) T 0,
        bcsAt (bcsStageOutputs p children ins T p.FFTSize) T 1,
        bcsAt (bcsStageOutputs p children ins T p.FFTSize) T 2] := by
  rw [← bcsRaw_eq p children ha]
  exact bcsRaw_run p children ha hf ins T

/-- The library meaning executes the successful original generator and its real
children; no equality between `eval` and the optimized runner is assumed. -/
theorem biplexCore_sem (p : BiplexCoreP)
    (children : ℕ → Netlist FSN)
    (hn : 0 < p.nInputs) (hf : 2≤p.FFTSize) (ha : p.async=false)
    (hshift : (p.hardcodeShifts && p.shiftSchedule.length < p.FFTSize) = false)
    (hmult : (List.range p.FFTSize).all
      (fun j => biplexCoreMultCode p (j+1) ≤ 2) = true)
    (hbram : biplexCoreBramTextValid p = true)
    (hchild : ∀ j, j < p.FFTSize →
      fftStageN (biplexCoreStageParams p (j+1)) = .ok (children (j+1)))
    (fuel : ℕ) (ins : Array BcsStream) (T : ℕ) :
    Netlist.sem fuel (biplexCore p) ins T =
      #[bcsAt (bcsStageOutputs p children ins T p.FFTSize) T 3,
        bcsAt (bcsStageOutputs p children ins T p.FFTSize) T 0,
        bcsAt (bcsStageOutputs p children ins T p.FFTSize) T 1,
        bcsAt (bcsStageOutputs p children ins T p.FFTSize) T 2] := by
  rw [biplexCore_generate_clean p children hn hf hshift hmult hbram hchild]
  exact biplexCore_bound_run p children ha (by omega) ins T

end Casper.Blocks
