import CasperLean.Blocks.BusReplicateTreeStructure
import CasperLean.Core.AcyclicRunLemmas
import CasperLean.Core.RunScheduleLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

private def brtPrefixLen {α : Type} (f : ℕ → List α) (n : ℕ) : ℕ :=
  ((List.range n).flatMap f).length
private theorem brtPrefixLen_succ {α : Type} (f : ℕ → List α) (n : ℕ) :
    brtPrefixLen f (n+1) = brtPrefixLen f n + (f n).length := by
  simp [brtPrefixLen,List.range_succ,List.flatMap_append]
private theorem brtPrefixLen_mono {α : Type} (f : ℕ → List α) :
    Monotone (brtPrefixLen f) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [brtPrefixLen_succ]
  omega
private theorem brtFlat_get {α : Type} (f : ℕ → List α) (n q j : ℕ)
    (hq : q < n) (hj : j < (f q).length) :
    ((List.range n).flatMap f)[brtPrefixLen f q+j]? = (f q)[j]? := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    by_cases hqn : q<n
    · rw [List.getElem?_append_left (by
        have hp := brtPrefixLen_mono f (show q+1 ≤ n by omega)
        rw [brtPrefixLen_succ] at hp
        change brtPrefixLen f q + j < brtPrefixLen f n
        omega)]
      exact ih hqn
    · have heq : q=n := by omega
      subst q
      rw [List.getElem?_append_right (by change brtPrefixLen f n ≤ _; omega)]
      change (f n)[brtPrefixLen f n+j - brtPrefixLen f n]? = _
      simp

private def brtExtra (m : Bool) : ℕ := if m then 1 else 0
private def brtStart (p : BusReplicateP) (s : ℕ) : ℕ :=
  1 + brtExtra p.misc + brtPrefixLen (busReplicateTreeStageBlocks p) s
private def brtMiscIdx (p : BusReplicateP) : ℕ :=
  brtStart p p.latency
private def brtPackIdx (p : BusReplicateP) : ℕ :=
  brtMiscIdx p + brtExtra p.misc
private def brtOutIdx (p : BusReplicateP) : ℕ := brtPackIdx p + 1
private def brtMiscoIdx (p : BusReplicateP) : ℕ := brtOutIdx p + 1

private theorem brt_stage_length (p : BusReplicateP) (s : ℕ) :
    (busReplicateTreeStageBlocks p s).length = busReplicateTreeCount p (s+1) := by
  simp [busReplicateTreeStageBlocks]

private theorem brt_stage_get (p : BusReplicateP) (s i : ℕ)
    (hi : i < busReplicateTreeCount p (s+1)) :
    (busReplicateTreeStageBlocks p s)[i]? = some
      (.din s i,.delay 1
        (if busReplicateTreeCount p (s+1) = p.replication ∧ s ≠ p.latency-1
          then true else p.behavioral)) := by
  simp [busReplicateTreeStageBlocks,hi]

private theorem brt_blocks_get (p : BusReplicateP) (s i : ℕ)
    (hs : s < p.latency) (hi : i < busReplicateTreeCount p (s+1)) :
    (busReplicateTreeDrawing p).blocks[brtStart p s+i]? =
      (busReplicateTreeStageBlocks p s)[i]? := by
  have hflat := brtFlat_get (busReplicateTreeStageBlocks p) p.latency s i hs
    (by simpa [brt_stage_length] using hi)
  have hbound : brtPrefixLen (busReplicateTreeStageBlocks p) s+i <
      brtPrefixLen (busReplicateTreeStageBlocks p) p.latency := by
    have hp := brtPrefixLen_mono (busReplicateTreeStageBlocks p)
      (show s+1 ≤ p.latency by omega)
    rw [brtPrefixLen_succ] at hp
    rw [brt_stage_length] at hp
    omega
  cases hm : p.misc
  · have he : brtStart p s+i = brtPrefixLen (busReplicateTreeStageBlocks p) s+i+1 := by
      simp [brtStart,brtExtra,hm]; omega
    rw [he]
    simp only [busReplicateTreeDrawing,hm,Bool.false_eq_true,ite_false,List.nil_append,List.cons_append,
      List.getElem?_cons_succ]
    simp only [List.append_nil]
    rw [List.getElem?_append_left (by simpa [brtPrefixLen] using hbound)]
    exact hflat
  · have he : brtStart p s+i = brtPrefixLen (busReplicateTreeStageBlocks p) s+i+2 := by
      simp [brtStart,brtExtra,hm]; omega
    rw [he]
    simp only [busReplicateTreeDrawing,hm,ite_true,List.nil_append,List.cons_append,
      List.getElem?_cons_succ]
    simp only [List.append_assoc]
    rw [List.getElem?_append_left (by simpa [brtPrefixLen] using hbound)]
    exact hflat

private def brtStageIDs (p : BusReplicateP) (s : ℕ) : List BR :=
  (busReplicateTreeStageBlocks p s).map Prod.fst
private theorem brtStageIDs_mem (p : BusReplicateP) (s : ℕ) (v : BR) :
    v ∈ brtStageIDs p s ↔ ∃ i < busReplicateTreeCount p (s+1), v = .din s i := by
  simp [brtStageIDs,busReplicateTreeStageBlocks,List.map_map,Function.comp_def,
    List.mem_map,List.mem_range,eq_comm]
private theorem brtStageIDs_nodup (p : BusReplicateP) (s : ℕ) :
    (brtStageIDs p s).Nodup := by
  simp [brtStageIDs,busReplicateTreeStageBlocks,List.map_map,Function.comp_def]
  exact List.Nodup.map (fun i j h => by cases BR.din.inj h; assumption) List.nodup_range
private theorem brtAllIDs_nodup (p : BusReplicateP) :
    ((List.range p.latency).flatMap (brtStageIDs p)).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro s hs; exact brtStageIDs_nodup p s
  · apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro s t hs ht hne
    apply List.disjoint_left.mpr
    intro v hvs hvt
    rcases (brtStageIDs_mem p s v).mp hvs with ⟨i,hi,rfl⟩
    rcases (brtStageIDs_mem p t (.din s i)).mp hvt with ⟨j,hj,he⟩
    have hs' := (BR.din.inj he).1
    exact hne hs'
private theorem brtDrawing_nodup (p : BusReplicateP) :
    ((busReplicateTreeDrawing p).blocks.map Prod.fst).Nodup := by
  cases hm : p.misc
  · have h : ((.inp :: ((List.range p.latency).flatMap (brtStageIDs p) ++
        [.bussify,.out])) : List BR).Nodup := by
      simp [List.nodup_append,brtAllIDs_nodup,List.mem_flatMap,brtStageIDs_mem]
      intro a s hs i hi he
      subst a
      simp
    change (BR.inp :: ((List.range p.latency).flatMap
      (fun a => (busReplicateTreeStageBlocks p a).map Prod.fst) ++
        [.bussify,.out])).Nodup at h
    simpa only [busReplicateTreeDrawing,hm,Bool.false_eq_true,ite_false,
      List.map_append,List.map_flatMap,List.map_cons,List.map_nil,
      Function.comp_def,List.append_assoc,List.nil_append,List.append_nil,
      List.cons_append] using h
  · have h : ((.inp :: .misci :: ((List.range p.latency).flatMap (brtStageIDs p) ++
        [.dmisc,.bussify,.out,.misco])) : List BR).Nodup := by
      simp [List.nodup_append,brtAllIDs_nodup,List.mem_flatMap,brtStageIDs_mem]
      intro a s hs i hi he
      subst a
      simp
    change (BR.inp :: BR.misci :: ((List.range p.latency).flatMap
      (fun a => (busReplicateTreeStageBlocks p a).map Prod.fst) ++
        [.dmisc,.bussify,.out,.misco])).Nodup at h
    simpa only [busReplicateTreeDrawing,hm,ite_true,
      List.map_append,List.map_flatMap,List.map_cons,List.map_nil,
      Function.comp_def,List.append_assoc,List.nil_append,List.append_nil,
      List.cons_append] using h

private theorem brtBlocks_find (p : BusReplicateP) (i : ℕ) (v : BR × Prim)
    (hget : (busReplicateTreeDrawing p).blocks[i]? = some v) :
    (busReplicateTreeDrawing p).blocks.toArray.findIdx? (fun b => b.1 = v.1) = some i := by
  obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp hget
  apply Array.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨by simpa using hi, ?_, ?_⟩
  · simp [List.getElem_toArray,he]
  · intro j hj hjmatch
    have hj' : j < (busReplicateTreeDrawing p).blocks.length := by omega
    have hjEq : ((busReplicateTreeDrawing p).blocks[j]'hj').1 = v.1 := by
      simpa [List.getElem_toArray] using hjmatch
    have hids : (((busReplicateTreeDrawing p).blocks.map Prod.fst)[j]'(by simpa using hj')) =
        (((busReplicateTreeDrawing p).blocks.map Prod.fst)[i]'(by simpa using hi)) := by
      simpa [List.getElem_map,he] using hjEq
    have : j = i := (brtDrawing_nodup p).getElem_inj_iff.mp hids
    omega

private theorem brt_get_inp (p : BusReplicateP) :
    (busReplicateTreeDrawing p).blocks[0]? = some (.inp,.inport 1) := by
  simp [busReplicateTreeDrawing]

private theorem brt_get_misci (p : BusReplicateP) (hm : p.misc = true) :
    (busReplicateTreeDrawing p).blocks[1]? = some (.misci,.inport 2) := by
  simp [busReplicateTreeDrawing,hm]

private theorem brt_get_din (p : BusReplicateP) (s i : ℕ)
    (hs : s < p.latency) (hi : i < busReplicateTreeCount p (s+1)) :
    (busReplicateTreeDrawing p).blocks[brtStart p s+i]? = some
      (.din s i,.delay 1
        (if busReplicateTreeCount p (s+1) = p.replication ∧ s ≠ p.latency-1
          then true else p.behavioral)) := by
  rw [brt_blocks_get p s i hs hi]
  exact brt_stage_get p s i hi

private theorem brt_find_inp (p : BusReplicateP) :
    (busReplicateTreeDrawing p).blocks.toArray.findIdx? (fun b => b.1 = .inp) = some 0 :=
  brtBlocks_find p 0 _ (brt_get_inp p)
private theorem brt_find_misci (p : BusReplicateP) (hm : p.misc = true) :
    (busReplicateTreeDrawing p).blocks.toArray.findIdx? (fun b => b.1 = .misci) = some 1 :=
  brtBlocks_find p 1 _ (brt_get_misci p hm)
private theorem brt_find_din (p : BusReplicateP) (s i : ℕ)
    (hs : s < p.latency) (hi : i < busReplicateTreeCount p (s+1)) :
    (busReplicateTreeDrawing p).blocks.toArray.findIdx? (fun b => b.1 = .din s i) =
      some (brtStart p s+i) :=
  brtBlocks_find p _ _ (brt_get_din p s i hs hi)

private theorem brt_get_dmisc (p : BusReplicateP) (hm : p.misc = true) :
    (busReplicateTreeDrawing p).blocks[brtMiscIdx p]? =
      some (.dmisc,.delay p.latency true) := by
  let B := (List.range p.latency).flatMap (busReplicateTreeStageBlocks p)
  simp only [busReplicateTreeDrawing,brtMiscIdx,brtStart,brtExtra,hm,ite_true,
    List.nil_append,List.cons_append]
  rw [show 1+1+brtPrefixLen (busReplicateTreeStageBlocks p) p.latency = B.length+2 by
    dsimp [B,brtPrefixLen]; omega]
  simp
  change (B ++ _)[B.length]? = _
  simp

private theorem brt_get_pack (p : BusReplicateP) :
    (busReplicateTreeDrawing p).blocks[brtPackIdx p]? =
      some (.bussify,brtPack p.replication) := by
  let B := (List.range p.latency).flatMap (busReplicateTreeStageBlocks p)
  cases hm : p.misc
  · simp only [busReplicateTreeDrawing,brtPackIdx,brtMiscIdx,brtStart,brtExtra,
      hm,Bool.false_eq_true,ite_false,List.nil_append,List.cons_append]
    rw [show 1+0+brtPrefixLen (busReplicateTreeStageBlocks p) p.latency+0 =
      B.length+1 by dsimp [B,brtPrefixLen]; omega]
    simp
    change (B ++ _)[B.length]? = _
    simp
  · simp only [busReplicateTreeDrawing,brtPackIdx,brtMiscIdx,brtStart,brtExtra,
      hm,ite_true,List.nil_append,List.cons_append]
    rw [show 1+1+brtPrefixLen (busReplicateTreeStageBlocks p) p.latency+1 =
      B.length+3 by dsimp [B,brtPrefixLen]; omega]
    simp
    change (B ++ _)[B.length+1]? = _
    simp

private theorem brt_get_out (p : BusReplicateP) :
    (busReplicateTreeDrawing p).blocks[brtOutIdx p]? = some (.out,.outport 1) := by
  let B := (List.range p.latency).flatMap (busReplicateTreeStageBlocks p)
  cases hm : p.misc
  · simp only [busReplicateTreeDrawing,brtOutIdx,brtPackIdx,brtMiscIdx,brtStart,
      brtExtra,hm,Bool.false_eq_true,ite_false,List.nil_append,List.cons_append]
    rw [show 1+0+brtPrefixLen (busReplicateTreeStageBlocks p) p.latency+0+1 =
      B.length+2 by dsimp [B,brtPrefixLen]; omega]
    simp
    change (B ++ _)[B.length+1]? = _
    simp
  · simp only [busReplicateTreeDrawing,brtOutIdx,brtPackIdx,brtMiscIdx,brtStart,
      brtExtra,hm,ite_true,List.nil_append,List.cons_append]
    rw [show 1+1+brtPrefixLen (busReplicateTreeStageBlocks p) p.latency+1+1 =
      B.length+4 by dsimp [B,brtPrefixLen]; omega]
    simp
    change (B ++ _)[B.length+2]? = _
    simp

private theorem brt_get_misco (p : BusReplicateP) (hm : p.misc = true) :
    (busReplicateTreeDrawing p).blocks[brtMiscoIdx p]? = some (.misco,.outport 2) := by
  let B := (List.range p.latency).flatMap (busReplicateTreeStageBlocks p)
  simp only [busReplicateTreeDrawing,brtMiscoIdx,brtOutIdx,brtPackIdx,
    brtMiscIdx,brtStart,brtExtra,hm,ite_true,List.nil_append,List.cons_append]
  rw [show 1+1+brtPrefixLen (busReplicateTreeStageBlocks p) p.latency+1+1+1 =
    B.length+5 by dsimp [B,brtPrefixLen]; omega]
  simp
  change (B ++ _)[B.length+3]? = _
  simp

private theorem brt_find_dmisc (p : BusReplicateP) (hm : p.misc = true) :
    (busReplicateTreeDrawing p).blocks.toArray.findIdx? (fun b => b.1 = .dmisc) =
      some (brtMiscIdx p) :=
  brtBlocks_find p _ _ (brt_get_dmisc p hm)
private theorem brt_find_pack (p : BusReplicateP) :
    (busReplicateTreeDrawing p).blocks.toArray.findIdx? (fun b => b.1 = .bussify) =
      some (brtPackIdx p) :=
  brtBlocks_find p _ _ (brt_get_pack p)
private theorem brt_find_out (p : BusReplicateP) :
    (busReplicateTreeDrawing p).blocks.toArray.findIdx? (fun b => b.1 = .out) =
      some (brtOutIdx p) :=
  brtBlocks_find p _ _ (brt_get_out p)
private theorem brt_find_misco (p : BusReplicateP) (hm : p.misc = true) :
    (busReplicateTreeDrawing p).blocks.toArray.findIdx? (fun b => b.1 = .misco) =
      some (brtMiscoIdx p) :=
  brtBlocks_find p _ _ (brt_get_misco p hm)

private theorem brt_driver_din (p : BusReplicateP) (s i : ℕ)
    (hs : s < p.latency) (hi : i < busReplicateTreeCount p (s+1)) :
    (busReplicateTreeDrawing p).driver (.din s i) 1 =
      some (if s = 0 then .inp else
        .din (s-1) (i % busReplicateTreeCount p s),1) := by
  apply Netlist.driver_of_unique
  · by_cases hs0 : s = 0 <;>
      simpa [hs0] using (brt_mem_wires p _).mpr (Or.inl ⟨s,hs,i,hi,rfl⟩)
  · intro w hw hdst hdp
    rcases (brt_mem_wires p w).mp hw with
      ⟨u,hu,k,hk,rfl⟩ | ⟨hm,rfl⟩ | ⟨k,hk,rfl⟩ | rfl | ⟨hm,rfl⟩
    · by_cases hu0 : u = 0 <;> simp [hu0] at hdst ⊢ <;> grind
    · simp at hdst
    · simp at hdst
    · simp at hdst
    · simp at hdst

private theorem brt_driver_dmisc (p : BusReplicateP) (hm : p.misc = true) :
    (busReplicateTreeDrawing p).driver .dmisc 1 = some (.misci,1) := by
  apply Netlist.driver_of_unique
  · exact (brt_mem_wires p _).mpr (Or.inr (Or.inl ⟨hm,rfl⟩))
  · intro w hw hdst hdp
    rcases (brt_mem_wires p w).mp hw with
      ⟨s,hs,i,hi,rfl⟩ | ⟨hm',rfl⟩ | ⟨i,hi,rfl⟩ | rfl | ⟨hm',rfl⟩
    · split_ifs at hdst
    all_goals simp at hdst ⊢

private theorem brt_driver_pack (p : BusReplicateP) (i : ℕ)
    (hi : i < p.replication) :
    (busReplicateTreeDrawing p).driver .bussify (i+1) =
      some (.din (p.latency-1) i,1) := by
  apply Netlist.driver_of_unique
  · exact (brt_mem_wires p _).mpr (Or.inr (Or.inr (Or.inl ⟨i,hi,rfl⟩)))
  · intro w hw hdst hdp
    rcases (brt_mem_wires p w).mp hw with
      ⟨s,hs,j,hj,rfl⟩ | ⟨hm,rfl⟩ | ⟨j,hj,rfl⟩ | rfl | ⟨hm,rfl⟩
    · split_ifs at hdst
    · simp at hdst
    · simp at hdp ⊢
      omega
    · simp at hdst
    · simp at hdst

private theorem brt_driver_out (p : BusReplicateP) :
    (busReplicateTreeDrawing p).driver .out 1 = some (.bussify,1) := by
  apply Netlist.driver_of_unique
  · exact (brt_mem_wires p _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · intro w hw hdst hdp
    rcases (brt_mem_wires p w).mp hw with
      ⟨s,hs,i,hi,rfl⟩ | ⟨hm,rfl⟩ | ⟨i,hi,rfl⟩ | rfl | ⟨hm,rfl⟩
    · split_ifs at hdst
    all_goals simp at hdst ⊢

private theorem brt_driver_misco (p : BusReplicateP) (hm : p.misc = true) :
    (busReplicateTreeDrawing p).driver .misco 1 = some (.dmisc,1) := by
  apply Netlist.driver_of_unique
  · exact (brt_mem_wires p _).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hm,rfl⟩))))
  · intro w hw hdst hdp
    rcases (brt_mem_wires p w).mp hw with
      ⟨s,hs,i,hi,rfl⟩ | ⟨hm',rfl⟩ | ⟨i,hi,rfl⟩ | rfl | ⟨hm',rfl⟩
    · split_ifs at hdst
    all_goals simp at hdst ⊢

private theorem brt_runPrim_inp (p : BusReplicateP) :
    runPrim (busReplicateTreeDrawing p) 0 = .inport 1 := by
  simp [runPrim,brt_get_inp]
private theorem brt_runPrim_misci (p : BusReplicateP) (hm : p.misc = true) :
    runPrim (busReplicateTreeDrawing p) 1 = .inport 2 := by
  simp [runPrim,brt_get_misci p hm]
private theorem brt_runPrim_din (p : BusReplicateP) (s i : ℕ)
    (hs : s < p.latency) (hi : i < busReplicateTreeCount p (s+1)) :
    runPrim (busReplicateTreeDrawing p) (brtStart p s+i) =
      .delay 1 (if busReplicateTreeCount p (s+1) = p.replication ∧
        s ≠ p.latency-1 then true else p.behavioral) := by
  simp [runPrim,brt_get_din p s i hs hi]
private theorem brt_runPrim_dmisc (p : BusReplicateP) (hm : p.misc = true) :
    runPrim (busReplicateTreeDrawing p) (brtMiscIdx p) = .delay p.latency true := by
  simp [runPrim,brt_get_dmisc p hm]
private theorem brt_runPrim_pack (p : BusReplicateP) :
    runPrim (busReplicateTreeDrawing p) (brtPackIdx p) = brtPack p.replication := by
  simp [runPrim,brt_get_pack p]
private theorem brt_runPrim_out (p : BusReplicateP) :
    runPrim (busReplicateTreeDrawing p) (brtOutIdx p) = .outport 1 := by
  simp [runPrim,brt_get_out p]
private theorem brt_runPrim_misco (p : BusReplicateP) (hm : p.misc = true) :
    runPrim (busReplicateTreeDrawing p) (brtMiscoIdx p) = .outport 2 := by
  simp [runPrim,brt_get_misco p hm]

private theorem brt_runDrivers_inp (p : BusReplicateP) :
    (runDrivers (busReplicateTreeDrawing p))[0]? = some #[] := by
  simp [runDrivers,brt_get_inp,Prim.arity]
private theorem brt_runDrivers_misci (p : BusReplicateP) (hm : p.misc = true) :
    (runDrivers (busReplicateTreeDrawing p))[1]? = some #[] := by
  simp [runDrivers,brt_get_misci p hm,Prim.arity]

private theorem brt_runDrivers_din0 (p : BusReplicateP) (i : ℕ)
    (hL : 0 < p.latency) (hi : i < busReplicateTreeCount p 1) :
    (runDrivers (busReplicateTreeDrawing p))[brtStart p 0+i]? =
      some #[some (0,1)] := by
  have hget : (busReplicateTreeDrawing p).blocks.toArray[brtStart p 0+i]? =
      some (.din 0 i,.delay 1
        (if busReplicateTreeCount p 1 = p.replication ∧ 0 ≠ p.latency-1
          then true else p.behavioral)) := by
    simpa using brt_get_din p 0 i hL hi
  unfold runDrivers
  rw [Array.getElem?_map,hget]
  have hd := brt_driver_din p 0 i hL hi
  have hf : (busReplicateTreeDrawing p).blocks.findIdx? (fun b => b.1 = .inp) =
      some 0 := by simpa using brt_find_inp p
  simp [Prim.arity,hd,hf]

private theorem brt_runDrivers_dinSucc (p : BusReplicateP) (s i : ℕ)
    (hv : p.TreeValid) (hs : s+1 < p.latency)
    (hi : i < busReplicateTreeCount p (s+2)) :
    (runDrivers (busReplicateTreeDrawing p))[brtStart p (s+1)+i]? =
      some #[some (brtStart p s + i % busReplicateTreeCount p (s+1),1)] := by
  have hget : (busReplicateTreeDrawing p).blocks.toArray[brtStart p (s+1)+i]? =
      some (.din (s+1) i,.delay 1
        (if busReplicateTreeCount p (s+2) = p.replication ∧
          s+1 ≠ p.latency-1 then true else p.behavioral)) := by
    simpa using brt_get_din p (s+1) i hs hi
  have hprev : 0 < busReplicateTreeCount p (s+1) := hv.2.2 s (by omega)
  have hf := brt_find_din p s (i % busReplicateTreeCount p (s+1))
    (by omega) (Nat.mod_lt _ hprev)
  have hd := brt_driver_din p (s+1) i hs hi
  unfold runDrivers
  rw [Array.getElem?_map,hget]
  have hf' : (busReplicateTreeDrawing p).blocks.findIdx?
      (fun b => b.1 = .din s (i % busReplicateTreeCount p (s+1))) =
        some (brtStart p s + i % busReplicateTreeCount p (s+1)) := by
    simpa using hf
  simp [Prim.arity,hd,hf']

private theorem brt_runDrivers_dmisc (p : BusReplicateP) (hm : p.misc = true) :
    (runDrivers (busReplicateTreeDrawing p))[brtMiscIdx p]? =
      some #[some (1,1)] := by
  have hget : (busReplicateTreeDrawing p).blocks.toArray[brtMiscIdx p]? =
      some (.dmisc,.delay p.latency true) := by simpa using brt_get_dmisc p hm
  unfold runDrivers
  rw [Array.getElem?_map,hget]
  have hf : (busReplicateTreeDrawing p).blocks.findIdx? (fun b => b.1 = .misci) =
      some 1 := by simpa using brt_find_misci p hm
  simp [Prim.arity,brt_driver_dmisc p hm,hf]

private theorem brt_runDrivers_out (p : BusReplicateP) :
    (runDrivers (busReplicateTreeDrawing p))[brtOutIdx p]? =
      some #[some (brtPackIdx p,1)] := by
  have hget : (busReplicateTreeDrawing p).blocks.toArray[brtOutIdx p]? =
      some (.out,.outport 1) := by simpa using brt_get_out p
  unfold runDrivers
  rw [Array.getElem?_map,hget]
  have hf : (busReplicateTreeDrawing p).blocks.findIdx? (fun b => b.1 = .bussify) =
      some (brtPackIdx p) := by simpa using brt_find_pack p
  simp [Prim.arity,brt_driver_out p,hf]

private theorem brt_runDrivers_misco (p : BusReplicateP) (hm : p.misc = true) :
    (runDrivers (busReplicateTreeDrawing p))[brtMiscoIdx p]? =
      some #[some (brtMiscIdx p,1)] := by
  have hget : (busReplicateTreeDrawing p).blocks.toArray[brtMiscoIdx p]? =
      some (.misco,.outport 2) := by simpa using brt_get_misco p hm
  unfold runDrivers
  rw [Array.getElem?_map,hget]
  have hf : (busReplicateTreeDrawing p).blocks.findIdx? (fun b => b.1 = .dmisc) =
      some (brtMiscIdx p) := by simpa using brt_find_dmisc p hm
  simp [Prim.arity,brt_driver_misco p hm,hf]

private theorem brt_runDrivers_pack (p : BusReplicateP) (hL : 0 < p.latency) :
    (runDrivers (busReplicateTreeDrawing p))[brtPackIdx p]? =
      some (((List.range p.replication).map fun i =>
        some (brtStart p (p.latency-1)+i,1)).toArray) := by
  have hget : (busReplicateTreeDrawing p).blocks.toArray[brtPackIdx p]? =
      some (.bussify,brtPack p.replication) := by simpa using brt_get_pack p
  unfold runDrivers
  rw [Array.getElem?_map,hget]
  simp only [Option.map_some]
  change some (((List.range (brtPack p.replication).arity).map fun i => do
    let (s,q) ← (busReplicateTreeDrawing p).driver .bussify (i+1)
    let k ← (busReplicateTreeDrawing p).blocks.toArray.findIdx?
      (fun x : BR × Prim => x.1 = s)
    pure (k,q)).toArray) = _
  have hmap : ((List.range p.replication).map fun i => do
      let (s,q) ← (busReplicateTreeDrawing p).driver .bussify (i+1)
      let k ← (busReplicateTreeDrawing p).blocks.toArray.findIdx?
        (fun x : BR × Prim => x.1 = s)
      pure (k,q)) = (List.range p.replication).map fun i =>
        some (brtStart p (p.latency-1)+i,1) := by
    apply List.map_congr_left
    intro i hi
    have hiR : i < p.replication := List.mem_range.mp hi
    have hs : p.latency-1 < p.latency := by omega
    have hcnt : busReplicateTreeCount p ((p.latency-1)+1) = p.replication := by
      rw [show p.latency-1+1 = p.latency by omega]
      exact busReplicateTree_final_count p hL
    have hf : (busReplicateTreeDrawing p).blocks.findIdx?
        (fun b => b.1 = .din (p.latency-1) i) =
          some (brtStart p (p.latency-1)+i) := by
      simpa using brt_find_din p (p.latency-1) i hs (by simpa [hcnt] using hiR)
    simp [brt_driver_pack p i hiR,hf]
  simpa [brtPack,Prim.arity] using congrArg (fun x => some x.toArray) hmap

private def brtInput (ins : Array (Array (Option TV))) (T q : ℕ) :
    Array (Option TV) :=
  (List.range (T+1)).toArray.map fun t => (ins[q]?.bind (·[t]?)).getD none

private def brtDelay (ins : Array (Array (Option TV))) (T L : ℕ)
    (x : Array (Option TV)) : Array (Option TV) :=
  (runBlockStreams ins T (.delay L true) [x])[0]!

private def brtStage (p : BusReplicateP) (ins : Array (Array (Option TV))) (T : ℕ) :
    ℕ → ℕ → Array (Option TV)
  | 0, _ => brtDelay ins T 1 (brtInput ins T 0)
  | s+1, i => brtDelay ins T 1
      (brtStage p ins T s (i % busReplicateTreeCount p (s+1)))

private def brtMiscStream (p : BusReplicateP) (ins : Array (Array (Option TV)))
    (T : ℕ) : Array (Option TV) :=
  brtDelay ins T p.latency (brtInput ins T 1)

private def brtPackedStream (p : BusReplicateP) (ins : Array (Array (Option TV)))
    (T : ℕ) : Array (Option TV) :=
  (runBlockStreams ins T (brtPack p.replication)
    ((List.range p.replication).map fun i =>
      brtStage p ins T (p.latency-1) i))[0]!

private def brtNode (p : BusReplicateP) (ins : Array (Array (Option TV)))
    (T : ℕ) : BR → Array (Array (Option TV))
  | .inp => #[brtInput ins T 0]
  | .misci => #[brtInput ins T 1]
  | .din s i => #[brtStage p ins T s i]
  | .dmisc => #[brtMiscStream p ins T]
  | .bussify => #[brtPackedStream p ins T]
  | .out => #[brtPackedStream p ins T]
  | .misco => #[brtMiscStream p ins T]

private def brtTable (p : BusReplicateP) (ins : Array (Array (Option TV)))
    (T : ℕ) : Array (Array (Array (Option TV))) :=
  (busReplicateTreeDrawing p).blocks.toArray.map fun b => brtNode p ins T b.1

private def brtState (p : BusReplicateP) (ins : Array (Array (Option TV)))
    (T : ℕ) : RunState := (brtTable p ins T).map some

private theorem brtTable_get (p : BusReplicateP)
    (ins : Array (Array (Option TV))) (T i : ℕ) (v : BR × Prim)
    (hget : (busReplicateTreeDrawing p).blocks[i]? = some v) :
    (brtTable p ins T)[i]? = some (brtNode p ins T v.1) := by
  simp [brtTable,hget]

private theorem brtState_get (p : BusReplicateP)
    (ins : Array (Array (Option TV))) (T i : ℕ) (v : BR × Prim)
    (hget : (busReplicateTreeDrawing p).blocks[i]? = some v) :
    (brtState p ins T)[i]! = some (brtNode p ins T v.1) := by
  simp [brtState,Array.getElem!_eq_getD,Array.getElem?_map,
    brtTable_get p ins T i v hget]

private theorem brt_runInputs_inp (p : BusReplicateP)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    runInputs (busReplicateTreeDrawing p) T (brtState p ins T) 0 = some [] := by
  simp [runInputs,brt_runPrim_inp,Prim.arity]
private theorem brt_runInputs_misci (p : BusReplicateP)
    (ins : Array (Array (Option TV))) (T : ℕ) (hm : p.misc = true) :
    runInputs (busReplicateTreeDrawing p) T (brtState p ins T) 1 = some [] := by
  simp [runInputs,brt_runPrim_misci p hm,Prim.arity]

private theorem brt_runInputs_din0 (p : BusReplicateP)
    (ins : Array (Array (Option TV))) (T i : ℕ)
    (hL : 0 < p.latency) (hi : i < busReplicateTreeCount p 1) :
    runInputs (busReplicateTreeDrawing p) T (brtState p ins T)
      (brtStart p 0+i) = some [brtInput ins T 0] := by
  have hst := brtState_get p ins T 0 (.inp,.inport 1) (brt_get_inp p)
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?] at hst
  simp [runInputs,brt_runPrim_din p 0 i hL hi,Prim.arity,
    brt_runDrivers_din0 p i hL hi,hst,brtNode,
    Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]

private theorem brt_runInputs_dinSucc (p : BusReplicateP)
    (ins : Array (Array (Option TV))) (T s i : ℕ)
    (hv : p.TreeValid) (hs : s+1 < p.latency)
    (hi : i < busReplicateTreeCount p (s+2)) :
    runInputs (busReplicateTreeDrawing p) T (brtState p ins T)
      (brtStart p (s+1)+i) =
      some [brtStage p ins T s (i % busReplicateTreeCount p (s+1))] := by
  have hprev : 0 < busReplicateTreeCount p (s+1) := hv.2.2 s (by omega)
  have hget := brt_get_din p s (i % busReplicateTreeCount p (s+1))
    (by omega) (Nat.mod_lt _ hprev)
  have hst := brtState_get p ins T _ _ hget
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?] at hst
  simp [runInputs,brt_runPrim_din p (s+1) i hs hi,Prim.arity,
    brt_runDrivers_dinSucc p s i hv hs hi,hst,brtNode,
    Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]

private theorem brt_runInputs_dmisc (p : BusReplicateP)
    (ins : Array (Array (Option TV))) (T : ℕ) (hm : p.misc = true) :
    runInputs (busReplicateTreeDrawing p) T (brtState p ins T)
      (brtMiscIdx p) = some [brtInput ins T 1] := by
  have hst := brtState_get p ins T 1 (.misci,.inport 2) (brt_get_misci p hm)
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?] at hst
  simp [runInputs,brt_runPrim_dmisc p hm,Prim.arity,
    brt_runDrivers_dmisc p hm,hst,brtNode,
    Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]

private theorem brt_runInputs_out (p : BusReplicateP)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    runInputs (busReplicateTreeDrawing p) T (brtState p ins T)
      (brtOutIdx p) = some [brtPackedStream p ins T] := by
  have hst := brtState_get p ins T _ _ (brt_get_pack p)
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?] at hst
  simp [runInputs,brt_runPrim_out p,Prim.arity,
    brt_runDrivers_out p,hst,brtNode,
    Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]

private theorem brt_runInputs_misco (p : BusReplicateP)
    (ins : Array (Array (Option TV))) (T : ℕ) (hm : p.misc = true) :
    runInputs (busReplicateTreeDrawing p) T (brtState p ins T)
      (brtMiscoIdx p) = some [brtMiscStream p ins T] := by
  have hst := brtState_get p ins T _ _ (brt_get_dmisc p hm)
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?] at hst
  simp [runInputs,brt_runPrim_misco p hm,Prim.arity,
    brt_runDrivers_misco p hm,hst,brtNode,
    Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]

private theorem brt_mapM_eq {α β : Type} (xs : List α)
    (f : α → Option β) (g : α → β)
    (h : ∀ x ∈ xs, f x = some (g x)) :
    xs.mapM f = some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons,h x (by simp),ih (fun y hy => h y (by simp [hy]))]
    rfl

private theorem brt_runInputs_pack (p : BusReplicateP)
    (ins : Array (Array (Option TV))) (T : ℕ) (hL : 0 < p.latency) :
    runInputs (busReplicateTreeDrawing p) T (brtState p ins T)
      (brtPackIdx p) =
      some ((List.range p.replication).map fun i =>
        brtStage p ins T (p.latency-1) i) := by
  simp [runInputs,brt_runPrim_pack p,brtPack,Prim.arity,
    brt_runDrivers_pack p hL,Array.getElem!_eq_getD,
    Array.getD_eq_getD_getElem?]
  apply brt_mapM_eq
  intro i hi
  have hiR : i < p.replication := List.mem_range.mp hi
  have hs : p.latency-1 < p.latency := by omega
  have hcnt : busReplicateTreeCount p ((p.latency-1)+1) = p.replication := by
    rw [show p.latency-1+1 = p.latency by omega]
    exact busReplicateTree_final_count p hL
  have hst := brtState_get p ins T _ _
    (brt_get_din p (p.latency-1) i hs (by simpa [hcnt] using hiR))
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?] at hst
  simp [hiR,hst,brtNode]

private theorem brtTable_val (p : BusReplicateP)
    (ins : Array (Array (Option TV))) (T i : ℕ) (v : BR × Prim)
    (hi : i < (brtTable p ins T).size)
    (hget : (busReplicateTreeDrawing p).blocks[i]? = some v) :
    (brtTable p ins T)[i] = brtNode p ins T v.1 := by
  obtain ⟨h,he⟩ := Array.getElem?_eq_some_iff.mp (brtTable_get p ins T i v hget)
  exact he

private theorem brt_block_inp (ins : Array (Array (Option TV))) (T : ℕ) :
    #[brtInput ins T 0] = runBlockStreams ins T (.inport 1) [] := by
  rfl
private theorem brt_block_misci (ins : Array (Array (Option TV))) (T : ℕ) :
    #[brtInput ins T 1] = runBlockStreams ins T (.inport 2) [] := by
  rfl
private theorem brt_block_din0 (p : BusReplicateP)
    (ins : Array (Array (Option TV))) (T i : ℕ) :
    #[brtStage p ins T 0 i] =
      runBlockStreams ins T (.delay 1
        (if busReplicateTreeCount p 1 = p.replication ∧ 0 ≠ p.latency-1
          then true else p.behavioral)) [brtInput ins T 0] := by
  rfl
private theorem brt_block_dinSucc (p : BusReplicateP)
    (ins : Array (Array (Option TV))) (T s i : ℕ) :
    #[brtStage p ins T (s+1) i] =
      runBlockStreams ins T (.delay 1
        (if busReplicateTreeCount p (s+2) = p.replication ∧
          s+1 ≠ p.latency-1 then true else p.behavioral))
        [brtStage p ins T s (i % busReplicateTreeCount p (s+1))] := by
  rfl
private theorem brt_block_dmisc (p : BusReplicateP)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    #[brtMiscStream p ins T] =
      runBlockStreams ins T (.delay p.latency true) [brtInput ins T 1] := by
  rfl
private theorem brt_block_pack (p : BusReplicateP)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    #[brtPackedStream p ins T] =
      runBlockStreams ins T (brtPack p.replication)
        ((List.range p.replication).map fun i =>
          brtStage p ins T (p.latency-1) i) := by
  simp [runBlockStreams,brtPack,brtPackedStream]
private theorem brt_block_out (p : BusReplicateP)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    #[brtPackedStream p ins T] =
      runBlockStreams ins T (.outport 1) [brtPackedStream p ins T] := by
  rfl
private theorem brt_block_misco (p : BusReplicateP)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    #[brtMiscStream p ins T] =
      runBlockStreams ins T (.outport 2) [brtMiscStream p ins T] := by
  rfl

private theorem brt_index_of_get (p : BusReplicateP) (i j : ℕ)
    (v : BR × Prim)
    (hget : (busReplicateTreeDrawing p).blocks[i]? = some v)
    (hfind : (busReplicateTreeDrawing p).blocks.toArray.findIdx?
      (fun b => b.1 = v.1) = some j) : i = j := by
  have h := brtBlocks_find p i v hget
  rw [hfind] at h
  exact (Option.some.inj h).symm

private theorem brtStart_succ (p : BusReplicateP) (s : ℕ) :
    brtStart p (s+1) = brtStart p s + busReplicateTreeCount p (s+1) := by
  simp [brtStart,brtPrefixLen_succ,brt_stage_length]
  omega

private theorem brtTable_size (p : BusReplicateP)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (brtTable p ins T).size = (busReplicateTreeDrawing p).blocks.length := by
  simp [brtTable]

private theorem brt_equations (p : BusReplicateP) (hv : p.TreeValid)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (busReplicateTreeDrawing p).RunEquations ins T (brtTable p ins T) := by
  intro k hk
  have hkb : k < (busReplicateTreeDrawing p).blocks.length := by
    simpa [brtTable_size] using hk
  obtain ⟨v,hget⟩ : ∃ v, (busReplicateTreeDrawing p).blocks[k]? = some v :=
    ⟨(busReplicateTreeDrawing p).blocks[k]'hkb,List.getElem?_eq_getElem hkb⟩
  have hmem : v ∈ (busReplicateTreeDrawing p).blocks := by
    obtain ⟨hb,he⟩ := List.getElem?_eq_some_iff.mp hget
    rw [← he]
    exact List.getElem_mem hb
  have hval := brtTable_val p ins T k v hk hget
  rcases (brt_mem_blocks p v).mp hmem with h | ⟨hm,h⟩ | ⟨s,hs,i,hi,h⟩ |
    ⟨hm,h⟩ | h | h | ⟨hm,h⟩
  · subst v
    have hk0 := brt_index_of_get p k 0 _ hget (brt_find_inp p)
    subst k
    refine ⟨[],by simpa [brtState] using brt_runInputs_inp p ins T,?_⟩
    simpa [hval,brtNode,brt_runPrim_inp] using brt_block_inp ins T
  · subst v
    have hk1 := brt_index_of_get p k 1 _ hget (brt_find_misci p hm)
    subst k
    refine ⟨[],by simpa [brtState] using brt_runInputs_misci p ins T hm,?_⟩
    simpa [hval,brtNode,brt_runPrim_misci p hm] using brt_block_misci ins T
  · subst v
    have hkidx := brt_index_of_get p k (brtStart p s+i) _ hget
      (brt_find_din p s i hs hi)
    subst k
    cases s with
    | zero =>
      refine ⟨[brtInput ins T 0],?_,?_⟩
      · simpa [brtState] using brt_runInputs_din0 p ins T i hv.2.1 hi
      · simpa [hval,brtNode,brt_runPrim_din p 0 i hs hi] using
          brt_block_din0 p ins T i
    | succ s =>
      refine ⟨[brtStage p ins T s (i % busReplicateTreeCount p (s+1))],?_,?_⟩
      · simpa [brtState] using brt_runInputs_dinSucc p ins T s i hv hs hi
      · simpa [hval,brtNode,brt_runPrim_din p (s+1) i hs hi] using
          brt_block_dinSucc p ins T s i
  · subst v
    have hkidx := brt_index_of_get p k (brtMiscIdx p) _ hget (brt_find_dmisc p hm)
    subst k
    refine ⟨[brtInput ins T 1],?_,?_⟩
    · simpa [brtState] using brt_runInputs_dmisc p ins T hm
    · simpa [hval,brtNode,brt_runPrim_dmisc p hm] using brt_block_dmisc p ins T
  · subst v
    have hkidx := brt_index_of_get p k (brtPackIdx p) _ hget (brt_find_pack p)
    subst k
    refine ⟨((List.range p.replication).map fun i =>
      brtStage p ins T (p.latency-1) i),?_,?_⟩
    · simpa [brtState] using brt_runInputs_pack p ins T hv.2.1
    · simpa [hval,brtNode,brt_runPrim_pack p] using brt_block_pack p ins T
  · subst v
    have hkidx := brt_index_of_get p k (brtOutIdx p) _ hget (brt_find_out p)
    subst k
    refine ⟨[brtPackedStream p ins T],?_,?_⟩
    · simpa [brtState] using brt_runInputs_out p ins T
    · simpa [hval,brtNode,brt_runPrim_out p] using brt_block_out p ins T
  · subst v
    have hkidx := brt_index_of_get p k (brtMiscoIdx p) _ hget (brt_find_misco p hm)
    subst k
    refine ⟨[brtMiscStream p ins T],?_,?_⟩
    · simpa [brtState] using brt_runInputs_misco p ins T hm
    · simpa [hval,brtNode,brt_runPrim_misco p hm] using brt_block_misco p ins T

private theorem brt_topology (p : BusReplicateP) (hv : p.TreeValid) :
    RunTopological (busReplicateTreeDrawing p) := by
  intro k hk j hj src port hd
  obtain ⟨v,hget⟩ : ∃ v, (busReplicateTreeDrawing p).blocks[k]? = some v :=
    ⟨(busReplicateTreeDrawing p).blocks[k]'hk,List.getElem?_eq_getElem hk⟩
  have hmem : v ∈ (busReplicateTreeDrawing p).blocks := by
    obtain ⟨hb,he⟩ := List.getElem?_eq_some_iff.mp hget
    rw [← he]
    exact List.getElem_mem hb
  rcases (brt_mem_blocks p v).mp hmem with h | ⟨hm,h⟩ | ⟨s,hs,i,hi,h⟩ |
    ⟨hm,h⟩ | h | h | ⟨hm,h⟩
  · subst v
    have hk0 := brt_index_of_get p k 0 _ hget (brt_find_inp p)
    subst k
    simp [brt_runPrim_inp,Prim.arity] at hj
  · subst v
    have hk1 := brt_index_of_get p k 1 _ hget (brt_find_misci p hm)
    subst k
    simp [brt_runPrim_misci p hm,Prim.arity] at hj
  · subst v
    have hkidx := brt_index_of_get p k (brtStart p s+i) _ hget (brt_find_din p s i hs hi)
    subst k
    have hj0 : j = 0 := by simpa [brt_runPrim_din p s i hs hi,Prim.arity] using hj
    subst j
    cases s with
    | zero =>
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,brt_runDrivers_din0 p i hv.2.1 hi] at hd
      rcases hd with ⟨rfl,rfl⟩
      simp [brtStart]
    | succ s =>
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,brt_runDrivers_dinSucc p s i hv hs hi] at hd
      rcases hd with ⟨rfl,rfl⟩
      have hmod := Nat.mod_lt i (hv.2.2 s (by omega))
      rw [brtStart_succ]
      omega
  · subst v
    have hkidx := brt_index_of_get p k (brtMiscIdx p) _ hget (brt_find_dmisc p hm)
    subst k
    have hj0 : j = 0 := by simpa [brt_runPrim_dmisc p hm,Prim.arity] using hj
    subst j
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,brt_runDrivers_dmisc p hm] at hd
    rcases hd with ⟨rfl,rfl⟩
    simp [brtMiscIdx,brtStart,brtExtra,hm]
    omega
  · subst v
    have hkidx := brt_index_of_get p k (brtPackIdx p) _ hget (brt_find_pack p)
    subst k
    have hjR : j < p.replication := by simpa [brt_runPrim_pack,brtPack,Prim.arity] using hj
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,brt_runDrivers_pack p hv.2.1,hjR] at hd
    rcases hd with ⟨rfl,rfl⟩
    have he : p.latency-1+1 = p.latency := by have := hv.2.1; omega
    have hstart := brtStart_succ p (p.latency-1)
    rw [he,busReplicateTree_final_count p hv.2.1] at hstart
    dsimp [brtPackIdx,brtMiscIdx]
    omega
  · subst v
    have hkidx := brt_index_of_get p k (brtOutIdx p) _ hget (brt_find_out p)
    subst k
    have hj0 : j = 0 := by simpa [brt_runPrim_out,Prim.arity] using hj
    subst j
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,brt_runDrivers_out p] at hd
    rcases hd with ⟨rfl,rfl⟩
    simp [brtOutIdx]
  · subst v
    have hkidx := brt_index_of_get p k (brtMiscoIdx p) _ hget (brt_find_misco p hm)
    subst k
    have hj0 : j = 0 := by simpa [brt_runPrim_misco p hm,Prim.arity] using hj
    subst j
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,brt_runDrivers_misco p hm] at hd
    rcases hd with ⟨rfl,rfl⟩
    simp [brtMiscoIdx,brtOutIdx,brtPackIdx]
    omega


private def brtOutNum : Prim → ℕ
  | .outport k => k
  | .tap b _ _ nin _ => b + nin - 1
  | _ => 0

private theorem brtStage_outNum_zero (p : BusReplicateP) (v : BR × Prim)
    (hv : v ∈ (List.range p.latency).flatMap (busReplicateTreeStageBlocks p)) :
    brtOutNum v.2 = 0 := by
  simp only [List.mem_flatMap] at hv
  rcases hv with ⟨s,hs,hmem⟩
  simp [busReplicateTreeStageBlocks,List.mem_map,List.mem_range] at hmem
  rcases hmem with ⟨i,hi,rfl⟩
  simp [brtOutNum]

private theorem brtFold_zero {α : Type} (xs : List α) (f : α → ℕ)
    (h : ∀ x ∈ xs, f x = 0) (z : ℕ) :
    (xs.map f).foldl max z = z := by
  induction xs generalizing z with
  | nil => rfl
  | cons x xs ih =>
    simp [h x (by simp)]
    exact ih (fun y hy => h y (by simp [hy])) z

private theorem brt_outNum_count (p : BusReplicateP) :
    (((busReplicateTreeDrawing p).blocks.toArray.map Prod.snd).toList.map brtOutNum).foldl max 0 =
      if p.misc then 2 else 1 := by
  have hz : ∀ z,
      (((List.range p.latency).flatMap (busReplicateTreeStageBlocks p)).map
        (fun v => brtOutNum v.2)).foldl max z = z := by
    intro z
    exact brtFold_zero _ _ (brtStage_outNum_zero p) z
  have hz' : ∀ z,
      (((List.range p.latency).flatMap (busReplicateTreeStageBlocks p)).map
        (brtOutNum ∘ Prod.snd)).foldl max z = z := by
    intro z
    simpa [Function.comp_def] using hz z
  cases hm : p.misc
  · simp [busReplicateTreeDrawing,hm,List.map_append,List.foldl_append,
      brtOutNum,brtPack,hz']
  · simp [busReplicateTreeDrawing,hm,List.map_append,List.foldl_append,
      brtOutNum,brtPack,hz']

private def brtIsOut (k : ℕ) : Prim → Bool
  | .outport m => m = k
  | _ => false

private theorem brtPrim_find_unique (p : BusReplicateP) (i : ℕ)
    (v : BR × Prim) (f : Prim → Bool)
    (hget : (busReplicateTreeDrawing p).blocks[i]? = some v)
    (hf : f v.2 = true)
    (hu : ∀ b ∈ (busReplicateTreeDrawing p).blocks,
      f b.2 = true → b.1 = v.1) :
    ((busReplicateTreeDrawing p).blocks.toArray.map Prod.snd).findIdx? f = some i := by
  obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp hget
  apply Array.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨by simpa using hi, ?_, ?_⟩
  · simpa [List.getElem_toArray,he] using hf
  · intro j hj hjmatch
    have hj' : j < (busReplicateTreeDrawing p).blocks.length := by omega
    have hfj : f (((busReplicateTreeDrawing p).blocks[j]'hj').2) = true := by
      simpa [List.getElem_toArray,Array.getElem_map] using hjmatch
    have hsame : (((busReplicateTreeDrawing p).blocks[j]'hj').1) = v.1 :=
      hu _ (List.getElem_mem hj') hfj
    have hids : (((busReplicateTreeDrawing p).blocks.map Prod.fst)[j]'(by simpa using hj')) =
        (((busReplicateTreeDrawing p).blocks.map Prod.fst)[i]'(by simpa using hi)) := by
      simpa [List.getElem_map,he] using hsame
    have : j = i := (brtDrawing_nodup p).getElem_inj_iff.mp hids
    omega

private theorem brt_find_outprim (p : BusReplicateP) :
    ((busReplicateTreeDrawing p).blocks.toArray.map Prod.snd).findIdx?
      (brtIsOut 1) = some (brtOutIdx p) := by
  apply brtPrim_find_unique p _ _ _ (brt_get_out p) (by rfl)
  intro b hb hf
  rcases (brt_mem_blocks p b).mp hb with h | ⟨hm,h⟩ | ⟨s,hs,i,hi,h⟩ |
    ⟨hm,h⟩ | h | h | ⟨hm,h⟩ <;> subst b <;>
    simp [brtIsOut,brtPack] at hf ⊢

private theorem brt_find_miscoprim (p : BusReplicateP) (hm : p.misc = true) :
    ((busReplicateTreeDrawing p).blocks.toArray.map Prod.snd).findIdx?
      (brtIsOut 2) = some (brtMiscoIdx p) := by
  apply brtPrim_find_unique p _ _ _ (brt_get_misco p hm) (by rfl)
  intro b hb hf
  rcases (brt_mem_blocks p b).mp hb with h | ⟨hm',h⟩ | ⟨s,hs,i,hi,h⟩ |
    ⟨hm',h⟩ | h | h | ⟨hm',h⟩ <;> subst b <;>
    simp [brtIsOut,brtPack] at hf ⊢


private theorem brt_collect (p : BusReplicateP)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    runCollect (busReplicateTreeDrawing p) T (brtState p ins T) =
      if p.misc then #[brtPackedStream p ins T,brtMiscStream p ins T]
      else #[brtPackedStream p ins T] := by
  have hs1 : (brtState p ins T)[brtOutIdx p]! =
      some #[brtPackedStream p ins T] := by
    simpa [brtNode] using brtState_get p ins T _ _ (brt_get_out p)
  have hs2 : p.misc = true →
      (brtState p ins T)[brtMiscoIdx p]! = some #[brtMiscStream p ins T] := by
    intro hm
    simpa [brtNode] using brtState_get p ins T _ _ (brt_get_misco p hm)
  unfold runCollect
  change (List.range ((((busReplicateTreeDrawing p).blocks.toArray.map Prod.snd).toList.map
    brtOutNum).foldl max 0)).toArray.map _ = _
  rw [brt_outNum_count]
  cases hm : p.misc
  · simp only [Bool.false_eq_true, ↓reduceIte,
      show (List.range 1).toArray = #[0] from rfl,Array.map_singleton]
    change #[(match ((busReplicateTreeDrawing p).blocks.toArray.map Prod.snd).findIdx?
      (brtIsOut 1) with
      | some i => ((brtState p ins T)[i]!.bind (·[0]?)).getD (Array.replicate (T+1) none)
      | none => _)] = _
    rw [brt_find_outprim]
    simp [hs1]
  · simp only [↓reduceIte,show (List.range 2).toArray = #[0] ++ #[1] from rfl,
      Array.map_append,Array.map_singleton]
    change #[(match ((busReplicateTreeDrawing p).blocks.toArray.map Prod.snd).findIdx?
      (brtIsOut 1) with
      | some i => ((brtState p ins T)[i]!.bind (·[0]?)).getD (Array.replicate (T+1) none)
      | none => _),
      (match ((busReplicateTreeDrawing p).blocks.toArray.map Prod.snd).findIdx?
      (brtIsOut 2) with
      | some i => ((brtState p ins T)[i]!.bind (·[0]?)).getD (Array.replicate (T+1) none)
      | none => _)] = _
    rw [brt_find_outprim,brt_find_miscoprim p hm]
    simp [hs1,hs2 hm]


private theorem brt_schedule (p : BusReplicateP) (hv : p.TreeValid)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (busReplicateTreeDrawing p).runSchedule ins T = brtState p ins T := by
  let nl := busReplicateTreeDrawing p
  let initial : RunState := Array.replicate nl.blocks.length none
  let states : ℕ → RunState := fun k => if k = 0 then initial else brtState p ins T
  have hn : 0 < nl.blocks.length := by simp [nl,busReplicateTreeDrawing]
  have hsize : (brtTable p ins T).size = nl.blocks.length := by
    simpa [nl] using brtTable_size p ins T
  have hscan : nl.runScan ins T initial = (brtState p ins T,true) :=
    runScan_of_topological nl ins T (brtTable p ins T) hsize
      (brt_topology p hv) (brt_equations p hv ins T) hn
  have hc : ∀ i < nl.blocks.length, ((brtState p ins T)[i]!).isSome = true := by
    intro i hi
    have hiT : i < (brtTable p ins T).size := by simpa [hsize] using hi
    simp [brtState,hiT]
  have h := runSchedule_of_scans nl ins T 1 states (by omega)
    (by simp [states,initial])
    (by
      intro i hi
      have hz : i = 0 := by omega
      subst i
      simpa [states] using hscan)
    (by simp [states,brtState,hsize])
    (by simpa [states] using hc)
  simpa [states] using h

/-- The actual arbitrary-depth generated tree runs as the exact stage-stream
recurrence, with an independent misc delay when enabled. -/
theorem busReplicate_tree_run (p : BusReplicateP) (hv : p.TreeValid)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    ∃ nl, busReplicate p = .ok nl ∧
      nl.run ins T =
        (if p.misc then #[brtPackedStream p ins T,brtMiscStream p ins T]
        else #[brtPackedStream p ins T]) := by
  refine ⟨busReplicateTreeDrawing p,busReplicate_tree_eq p hv,?_⟩
  rw [run_eq_schedule,brt_schedule p hv,brt_collect]



private theorem brtInput_value (ins : Array (Array (Option TV))) (T q t : ℕ)
    (ht : t ≤ T) :
    (brtInput ins T q)[t]?.getD none = (ins[q]?.bind (·[t]?)).getD none := by
  simp [brtInput,show t < T+1 by omega]

private theorem brtDelay_value (ins : Array (Array (Option TV))) (T L t : ℕ)
    (src : Array (Option TV)) (ty : Ty) (x : ℕ → ℕ)
    (ht : t ≤ T)
    (hnow : src[t]?.getD none = some ⟨ty,x t⟩)
    (hpast : L ≤ t → src[t-L]?.getD none = some ⟨ty,x (t-L)⟩) :
    (brtDelay ins T L src)[t]?.getD none =
      some ⟨ty,delayed L 0 x t⟩ := by
  simp [brtDelay,runBlockStreams,show t < T+1 by omega,hnow]
  split_ifs with hle
  · simp [hpast hle,delayed,hle]
  · simp [delayed,hle]

private theorem brt_delayed_succ (s t : ℕ) (x : ℕ → ℕ) :
    delayed 1 0 (fun u => delayed (s+1) 0 x u) t =
      delayed (s+2) 0 x t := by
  by_cases ht1 : 1 ≤ t
  · by_cases ht2 : s+2 ≤ t
    · simp [delayed,ht1,ht2,show s+1 ≤ t-1 by omega,
        show t-1-(s+1) = t-(s+2) by omega]
    · simp [delayed,ht1,ht2,show ¬s+1 ≤ t-1 by omega]
  · simp [delayed,ht1,show ¬s+2 ≤ t by omega]

private theorem brtStage_value (p : BusReplicateP)
    (ins : Array (Array (Option TV))) (T : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ t ≤ T, (ins[0]?.bind (·[t]?)).getD none = some ⟨ty,x t⟩)
    (s i t : ℕ) (ht : t ≤ T) :
    (brtStage p ins T s i)[t]?.getD none =
      some ⟨ty,delayed (s+1) 0 x t⟩ := by
  induction s generalizing i t with
  | zero =>
    have hnow : (brtInput ins T 0)[t]?.getD none = some ⟨ty,x t⟩ := by
      rw [brtInput_value ins T 0 t ht]
      exact hx t ht
    have hpast : 1 ≤ t → (brtInput ins T 0)[t-1]?.getD none =
        some ⟨ty,x (t-1)⟩ := by
      intro h1
      rw [brtInput_value ins T 0 (t-1) (by omega)]
      exact hx (t-1) (by omega)
    simpa [brtStage] using
      brtDelay_value ins T 1 t (brtInput ins T 0) ty x ht hnow hpast
  | succ s ih =>
    let j := i % busReplicateTreeCount p (s+1)
    have hnow : (brtStage p ins T s j)[t]?.getD none =
        some ⟨ty,delayed (s+1) 0 x t⟩ := ih j t ht
    have hpast : 1 ≤ t → (brtStage p ins T s j)[t-1]?.getD none =
        some ⟨ty,delayed (s+1) 0 x (t-1)⟩ := by
      intro h1
      exact ih j (t-1) (by omega)
    have h := brtDelay_value ins T 1 t (brtStage p ins T s j) ty
      (fun u => delayed (s+1) 0 x u) ht hnow hpast
    simpa [brtStage,j,brt_delayed_succ] using h

private theorem brtPacked_value (p : BusReplicateP) (hv : p.TreeValid)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ u ≤ T, (ins[0]?.bind (·[u]?)).getD none = some ⟨ty,x u⟩)
    (ht : t ≤ T) :
    (brtPackedStream p ins T)[t]?.getD none =
      some ⟨{w := p.replication * ty.w},
        replicatedBits p.replication ty.w (delayed p.latency 0 x t)⟩ := by
  let srcs := ((List.range p.replication).map fun i =>
    brtStage p ins T (p.latency-1) i).toArray
  have hL : 0 < p.latency := hv.2.1
  have hR : 0 < p.replication := hv.1
  have hlast : p.latency-1+1 = p.latency := by omega
  have hsrc : ∀ q < p.replication,
      (srcs[q]?.bind (·[t]?)).getD none =
        some ⟨ty,delayed p.latency 0 x t⟩ := by
    intro q hq
    have h := brtStage_value p ins T ty x hx (p.latency-1) q t ht
    simpa [srcs,hq,hlast] using h
  have h := busCreate_sem_value p.replication (by omega) 64 T t srcs
    (fun _ => ⟨ty,delayed p.latency 0 x t⟩) ht hsrc
  cases hs : (Netlist.sem 64 (busCreate (p.replication : ℤ)) srcs T)[0]? with
  | none => simp [hs] at h
  | some stream =>
    simpa [brtPackedStream,brtPack,runBlockStreams,srcs,hs,
      replicatedBits,List.map_const'] using h

private theorem brtMisc_value (p : BusReplicateP)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ u ≤ T, (ins[1]?.bind (·[u]?)).getD none = some ⟨ty,x u⟩)
    (ht : t ≤ T) :
    (brtMiscStream p ins T)[t]?.getD none =
      some ⟨ty,delayed p.latency 0 x t⟩ := by
  have hnow : (brtInput ins T 1)[t]?.getD none = some ⟨ty,x t⟩ := by
    rw [brtInput_value ins T 1 t ht]
    exact hx t ht
  have hpast : p.latency ≤ t →
      (brtInput ins T 1)[t-p.latency]?.getD none =
        some ⟨ty,x (t-p.latency)⟩ := by
    intro hL
    rw [brtInput_value ins T 1 (t-p.latency) (by omega)]
    exact hx (t-p.latency) (by omega)
  simpa [brtMiscStream] using
    brtDelay_value ins T p.latency t (brtInput ins T 1) ty x ht hnow hpast

/-- Exact data output stream of the generated tree, including absent samples
and current-sample gating at every register. -/
def busReplicateTreeDataStream (p : BusReplicateP)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  brtPackedStream p ins T

/-- Exact independent misc output stream when `p.misc` is enabled. -/
def busReplicateTreeMiscStream (p : BusReplicateP)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  brtMiscStream p ins T

/-- Actual optimized runner semantics for every valid Float-derived generated
tree, at any latency and for both misc settings. -/
theorem busReplicate_tree_sem (p : BusReplicateP) (hv : p.TreeValid)
    (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (busReplicate p) ins T =
      if p.misc then #[busReplicateTreeDataStream p ins T,
        busReplicateTreeMiscStream p ins T]
      else #[busReplicateTreeDataStream p ins T] := by
  obtain ⟨nl,hgen,hrun⟩ := busReplicate_tree_run p hv ins T
  rw [hgen]
  simpa [Netlist.sem,busReplicateTreeDataStream,busReplicateTreeMiscStream] using hrun

/-- Runner contract for any drawing returned by the actual generator. -/
theorem busReplicate_tree_run_of_generated (p : BusReplicateP) (hv : p.TreeValid)
    (nl : Netlist BR) (hgen : busReplicate p = .ok nl)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    nl.run ins T = if p.misc then #[busReplicateTreeDataStream p ins T,
      busReplicateTreeMiscStream p ins T] else #[busReplicateTreeDataStream p ins T] := by
  have h := busReplicate_tree_sem p hv 0 T ins
  rw [hgen] at h
  simpa [Netlist.sem] using h

/-- Per-cycle data sample in the actual tree's subsystem semantics. -/
theorem busReplicate_tree_sem_data (p : BusReplicateP) (hv : p.TreeValid)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) :
    ((Netlist.sem fuel (busReplicate p) ins T)[0]?.bind (·[t]?)).getD none =
      (busReplicateTreeDataStream p ins T)[t]?.getD none := by
  rw [busReplicate_tree_sem p hv fuel T ins]
  cases p.misc <;> rfl

/-- Per-cycle misc sample, when the source drew a misc port. -/
theorem busReplicate_tree_sem_misc (p : BusReplicateP) (hv : p.TreeValid)
    (hm : p.misc = true) (fuel T t : ℕ)
    (ins : Array (Array (Option TV))) :
    ((Netlist.sem fuel (busReplicate p) ins T)[1]?.bind (·[t]?)).getD none =
      (busReplicateTreeMiscStream p ins T)[t]?.getD none := by
  rw [busReplicate_tree_sem p hv fuel T ins,hm]
  rfl

/-- Fixed-type finite-prefix data theorem for every valid generated tree.
The packed output uses the actual nested `bus_create` runner. -/
theorem busReplicate_tree_sem_data_value (p : BusReplicateP) (hv : p.TreeValid)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (ty : Ty)
    (x : ℕ → ℕ)
    (hx : ∀ u ≤ T, (ins[0]?.bind (·[u]?)).getD none = some ⟨ty,x u⟩)
    (ht : t ≤ T) :
    ((Netlist.sem fuel (busReplicate p) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w := p.replication * ty.w},
        replicatedBits p.replication ty.w (delayed p.latency 0 x t)⟩ := by
  rw [busReplicate_tree_sem_data p hv fuel T t ins]
  exact brtPacked_value p hv ins T t ty x hx ht

/-- The enabled misc stream retains its type and delays its bits exactly. -/
theorem busReplicate_tree_sem_misc_value (p : BusReplicateP) (hv : p.TreeValid)
    (hm : p.misc = true) (fuel T t : ℕ) (ins : Array (Array (Option TV)))
    (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ u ≤ T, (ins[1]?.bind (·[u]?)).getD none = some ⟨ty,x u⟩)
    (ht : t ≤ T) :
    ((Netlist.sem fuel (busReplicate p) ins T)[1]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed p.latency 0 x t⟩ := by
  rw [busReplicate_tree_sem_misc p hv hm fuel T t ins]
  exact brtMisc_value p ins T t ty x hx ht

/-- At startup the data output keeps the packed width and emits zero bits. -/
theorem busReplicate_tree_sem_startup (p : BusReplicateP) (hv : p.TreeValid)
    (fuel T : ℕ) (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ u ≤ T, (ins[0]?.bind (·[u]?)).getD none = some ⟨ty,x u⟩) :
    ((Netlist.sem fuel (busReplicate p) ins T)[0]?.bind (·[0]?)).getD none =
      some ⟨{w := p.replication * ty.w},0⟩ := by
  have h := busReplicate_tree_sem_data_value p hv fuel T 0 ins ty x hx (Nat.zero_le T)
  have hL : p.latency ≠ 0 := by have := hv.2.1; omega
  simpa [delayed,hL,replicatedBits_zero] using h

end Casper.Blocks
