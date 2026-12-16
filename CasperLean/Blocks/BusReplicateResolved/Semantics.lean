import CasperLean.Blocks.BusReplicateResolved.RunProofs
import CasperLean.Blocks.BusReplicateResolved.Word
import CasperLean.Blocks.BusCreateComplete

namespace Casper.Blocks.BusReplicateResolved
open Casper.HW Casper.HW.Netlist

theorem input_at (ins : Array (Array (Option TV))) (T q t : ℕ) (ht : t ≤ T) :
    (brtInput ins T q)[t]?.getD none = inputSample ins q t := by
  simp [brtInput,inputSample,show t < T+1 by omega]

theorem delay_at (ins : Array (Array (Option TV))) (T L t : ℕ)
    (src : Array (Option TV)) (ht : t ≤ T) :
    (brtDelay ins T L src)[t]?.getD none =
      oneDelay L (fun u => src[u]?.getD none) t := by
  simp [brtDelay,runBlockStreams,oneDelay,show t < T+1 by omega]

/-- Every stage and every lane of the actual generated data tree has the
independent history semantics. Parent modulo routing is discharged internally. -/
theorem stage_at (p : P) (ins : Array (Array (Option TV))) (T s i t : ℕ)
    (ht : t ≤ T) :
    (brtStage p ins T s i)[t]?.getD none =
      chainSample (s+1) (inputSample ins 0) t := by
  induction s generalizing i t with
  | zero =>
      rw [brtStage,delay_at ins T 1 t _ ht]
      simp only [chainSample,oneDelay]
      rw [input_at ins T 0 t ht,input_at ins T 0 (t-1) (by omega)]
  | succ s ih =>
      rw [brtStage,delay_at ins T 1 t _ ht]
      simp only [chainSample,oneDelay]
      rw [ih _ t ht,ih _ (t-1) (by omega)]
      rfl

theorem misc_at (p : P) (ins : Array (Array (Option TV))) (T t : ℕ)
    (ht : t ≤ T) :
    (brtMiscStream p ins T)[t]?.getD none = miscSpec p.latency (inputSample ins 1) t := by
  rw [brtMiscStream,delay_at ins T p.latency t _ ht]
  simp only [miscSpec,oneDelay]
  rw [input_at ins T 1 t ht,input_at ins T 1 (t-p.latency) (by omega)]

/-- A missing first lane is rejected by the actual child interpreter, rather
than assumed away as a child correctness hypothesis. -/
theorem child_missing (R : ℕ) (hR : 0 < R) (fuel T t : ℕ)
    (ins : Array (Array (Option TV))) (ht : t ≤ T)
    (hm : inputSample ins 0 t = none) :
    inputSample (Netlist.sem fuel (busCreate R) ins T) 0 t = none := by
  rw [busCreate_sem R (by omega) fuel T ins]
  unfold busCreateRunStreams
  split
  · change ((«prefix» T (fun u => do
        (Prim.reinterpret .unsigned 0).evalComb
          (← [(«prefix» T (inputSample ins 0))[u]?.getD none].mapM id)))[t]?.getD none) = none
    rw [prefix_at T t _ ht,prefix_at T t _ ht,hm]
    rfl
  · change ((«prefix» T (fun u => do
        (Prim.concat R).evalComb
          (← ((List.range R).map fun q =>
            («prefix» T (fun v => do
              (Prim.reinterpret .unsigned 0).evalComb
                (← [(«prefix» T (inputSample ins q))[v]?.getD none].mapM id)))[u]?.getD none).mapM id)))[t]?.getD none) = none
    rw [prefix_at T t _ ht]
    cases R with
    | zero => omega
    | succ R =>
        rw [List.range_succ_eq_map]
        simp only [List.map_cons,List.mapM_cons]
        rw [prefix_at T t _ ht,prefix_at T t _ ht,hm]
        rfl

/-- Full optional child-composition theorem for repeated samples. -/
theorem child_sample (R : ℕ) (hR : 0 < R) (fuel T t : ℕ)
    (ins : Array (Array (Option TV))) (sample : Option TV) (ht : t ≤ T)
    (hs : ∀ q < R, inputSample ins q t = sample) :
    inputSample (Netlist.sem fuel (busCreate R) ins T) 0 t = packedSample R sample := by
  cases sample with
  | none => exact child_missing R hR fuel T t ins ht (hs 0 hR)
  | some v =>
      have h := busCreate_sem_value R (by omega) fuel T t ins (fun _ => v) ht hs
      simpa [inputSample,packedSample,packedWord,← replicatedBits_eq_sum,
        Casper.Blocks.replicatedBits,List.map_const'] using h

theorem packed_at (p : P) (hv : p.TreeValid)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t ≤ T) :
    (brtPackedStream p ins T)[t]?.getD none =
      dataSpec p.replication p.latency (inputSample ins 0) t := by
  let srcs := ((List.range p.replication).map fun i =>
    brtStage p ins T (p.latency-1) i).toArray
  have hlast : p.latency-1+1 = p.latency := by have := hv.2.1; omega
  have hs : ∀ q < p.replication, inputSample srcs q t =
      chainSample p.latency (inputSample ins 0) t := by
    intro q hq
    simpa [inputSample,srcs,hq,hlast] using stage_at p ins T (p.latency-1) q t ht
  have h := child_sample p.replication hv.1 64 T t srcs
    (chainSample p.latency (inputSample ins 0) t) ht hs
  obtain ⟨stream,hstream,hsize⟩ := busCreate_output_shape p.replication hv.1 64 T srcs
  rw [hstream] at h
  simpa [inputSample,brtPackedStream,brtPack,runBlockStreams,srcs,hstream,dataSpec] using h

theorem packed_size (p : P) (hv : p.TreeValid)
    (ins : Array (Array (Option TV))) (T : ℕ) : (brtPackedStream p ins T).size = T+1 := by
  let srcs := ((List.range p.replication).map fun i =>
    brtStage p ins T (p.latency-1) i).toArray
  obtain ⟨stream,hstream,hsize⟩ := busCreate_output_shape p.replication hv.1 64 T srcs
  simpa [brtPackedStream,brtPack,runBlockStreams,srcs,hstream] using hsize

theorem misc_size (p : P) (ins : Array (Array (Option TV))) (T : ℕ) :
    (brtMiscStream p ins T).size = T+1 := by
  simp [brtMiscStream,brtDelay,runBlockStreams]

def outputSpec (p : P) (ins : Array (Array (Option TV))) (T : ℕ) :
    Array (Array (Option TV)) :=
  if p.misc then
    #[«prefix» T (dataSpec p.replication p.latency (inputSample ins 0)),
      «prefix» T (miscSpec p.latency (inputSample ins 1))]
  else #[«prefix» T (dataSpec p.replication p.latency (inputSample ins 0))]

theorem tree_data_stream (p : P) (hv : p.TreeValid)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    busReplicateTreeDataStream p ins T =
      «prefix» T (dataSpec p.replication p.latency (inputSample ins 0)) := by
  apply Array.ext
  · exact (packed_size p hv ins T).trans (prefix_size T _).symm
  · intro i hi hj
    have hit : i ≤ T := by rw [prefix_size] at hj; omega
    have h := packed_at p hv ins T i hit
    have hi' : i < (brtPackedStream p ins T).size := hi
    rw [Array.getElem?_eq_getElem hi'] at h
    simpa [busReplicateTreeDataStream,
      «prefix», show i < T+1 by omega] using h

theorem tree_misc_stream (p : P) (ins : Array (Array (Option TV))) (T : ℕ) :
    busReplicateTreeMiscStream p ins T = «prefix» T (miscSpec p.latency (inputSample ins 1)) := by
  apply Array.ext
  · exact (misc_size p ins T).trans (prefix_size T _).symm
  · intro i hi hj
    have hit : i ≤ T := by rw [prefix_size] at hj; omega
    have h := misc_at p ins T i hit
    have hi' : i < (brtMiscStream p ins T).size := hi
    rw [Array.getElem?_eq_getElem hi'] at h
    simpa [busReplicateTreeMiscStream,
      «prefix», show i < T+1 by omega] using h

/-- Actual optimized hierarchical execution equals an independent complete
two-stream history specification, for all optional arrays and all horizons. -/
theorem tree_sem_spec (p : P) (hv : p.TreeValid) (fuel T : ℕ)
    (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (generate p) ins T = outputSpec p ins T := by
  rw [busReplicate_tree_sem p hv fuel T ins,tree_data_stream p hv ins T,
    tree_misc_stream p ins T]
  rfl

/-- Child output shape and every optional sample are proved together. -/
theorem child_stream (R : ℕ) (hR : 0 < R) (fuel T : ℕ)
    (ins : Array (Array (Option TV))) (x : History)
    (hs : ∀ q < R, ∀ t ≤ T, inputSample ins q t = x t) :
    Netlist.sem fuel (busCreate R) ins T = #[«prefix» T (fun t => packedSample R (x t))] := by
  obtain ⟨stream,hstream,hsize⟩ := busCreate_output_shape R hR fuel T ins
  have he : stream = «prefix» T (fun t => packedSample R (x t)) := by
    apply Array.ext
    · exact hsize.trans (prefix_size T _).symm
    · intro i hi hj
      have hit : i ≤ T := by rw [prefix_size] at hj; omega
      have h := child_sample R hR fuel T i ins (x i) hit (fun q hq => hs q hq i hit)
      rw [hstream] at h
      simpa [inputSample,«prefix»,hi,show i < T+1 by omega] using h
  rw [hstream,he]

theorem zero_data_stream (R : ℕ) (hR : 0 < R) (misc behavioral : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    Casper.Blocks.busReplicateShallowDataStream R 0 misc behavioral ins T =
      «prefix» T (dataSpec R 0 (inputSample ins 0)) := by
  have hs := child_stream R hR 64 T (Array.replicate R («prefix» T (inputSample ins 0)))
    (inputSample ins 0) (by
      intro q hq t ht
      simp [inputSample,hq,«prefix»,show t < T+1 by omega])
  have hd : Casper.Blocks.busReplicateShallowDataStream R 0 misc behavioral ins T =
      (Netlist.sem 64 (busCreate R) (Array.replicate R («prefix» T (inputSample ins 0))) T)[0]?.getD
        (Array.replicate (T+1) none) := by cases misc <;> rfl
  rw [hd,hs]
  rfl

theorem zero_misc_stream (ins : Array (Array (Option TV))) (T : ℕ) :
    Casper.Blocks.busReplicateShallowMiscStream 0 ins T =
      «prefix» T (miscSpec 0 (inputSample ins 1)) := by
  calc
    Casper.Blocks.busReplicateShallowMiscStream 0 ins T = «prefix» T (inputSample ins 1) := rfl
    _ = «prefix» T (miscSpec 0 (inputSample ins 1)) :=
      congrArg («prefix» T) (oneDelay_zero (inputSample ins 1)).symm

/-- Nonpositive signed latency normalizes to this exact no-register runner. -/
theorem zero_sem_spec (p : P) (hR : 0 < p.replication) (hL : p.latency = 0)
    (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (generate p) ins T = outputSpec p ins T := by
  rw [generate_shallow_toLegacy p (by omega)]
  rw [Casper.Blocks.busReplicate_shallow_sem (toLegacy p) hR (by simp [toLegacy,hL]) fuel T ins]
  simp only [toLegacy]
  rw [hL,zero_data_stream p.replication hR p.misc p.behavioral ins T,zero_misc_stream ins T]
  unfold outputSpec
  rw [hL]
  rfl

end Casper.Blocks.BusReplicateResolved
