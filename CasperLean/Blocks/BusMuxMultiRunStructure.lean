/- Indexed structure of the original multiple-input bus_mux drawing. -/
import CasperLean.Blocks.BusMuxComplexProofs
import CasperLean.Core.AcyclicRunLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

def busMuxMultiRunSplitPrim (ws : List ℕ) : Prim :=
  debusPrim (ws.map (fun w => (w : ℤ))) (List.replicate ws.length 0)
    (List.replicate ws.length 0) bracketNum mat2str

def busMuxMultiRunSelectorPrim (n k : ℕ) : Prim :=
  .lib "casper_library_flow_control/bus_expand"
    [("mode", "divisions of equal size"), ("outputNum", toString k),
     ("outputWidth", toString (clog2 n)), ("outputBinaryPt", "0"), ("outputArithmeticType", "0")]
    1 k (Netlist.sem 64 (busExpand ⟨true,k,[clog2 n],[0],[0]⟩))

def bmmExtra (m : Bool) : ℕ := if m then 1 else 0

def bmmIndex (n W : ℕ) (m : Bool) : BM → ℕ
  | .sel => 0 | .d k => 1+k | .misci => n+1
  | .selExpand => n+1+bmmExtra m | .expand k => n+2+bmmExtra m+k
  | .mux q => 2*n+2+bmmExtra m+q | .dmisc => 2*n+2+bmmExtra m+W
  | .bussify => 2*n+2+2*bmmExtra m+W | .out => 2*n+3+2*bmmExtra m+W
  | .misco => 2*n+4+2*bmmExtra m+W

variable (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool)

@[simp] theorem bmm_length : (busMuxDrawing n ws L m).blocks.length = 2*n+ws.length+4+3*bmmExtra m := by
  cases m <;> simp [busMuxDrawing,bmmExtra] <;> omega

theorem bmm_get_sel : (busMuxDrawing n ws L m).blocks[0]? = some (.sel,.inport 1) := rfl

theorem bmm_get_data (k : ℕ) (hk : k<n) :
    (busMuxDrawing n ws L m).blocks[1+k]? = some (.d k,.inport (k+2)) := by
  rw [show 1+k=k+1 by omega]
  cases m <;> simp [busMuxDrawing,List.getElem?_append,hk]

theorem bmm_get_misci : (busMuxDrawing n ws L true).blocks[n+1]? = some (.misci,.inport (n+2)) := by
  simp [busMuxDrawing]

theorem bmm_get_selector :
    (busMuxDrawing n ws L m).blocks[n+1+bmmExtra m]? =
      some (.selExpand,busMuxMultiRunSelectorPrim n ws.length) := by
  cases m <;> simp [busMuxDrawing,bmmExtra]
  all_goals rfl

theorem bmm_get_expand (k : ℕ) (hk : k<n) :
    (busMuxDrawing n ws L m).blocks[n+2+bmmExtra m+k]? =
      some (.expand k,busMuxMultiRunSplitPrim ws) := by
  rw [show n+2+bmmExtra m+k = (n+(k+bmmExtra m+1))+1 by omega]
  cases m <;> simp [busMuxDrawing,List.getElem?_append,bmmExtra,hk]
  all_goals rfl

theorem bmm_get_mux (q : ℕ) (hq : q<ws.length) :
    (busMuxDrawing n ws L m).blocks[2*n+2+bmmExtra m+q]? = some (.mux q,.mux n L) := by
  rw [show 2*n+2+bmmExtra m+q = (n+(n+q+bmmExtra m+1))+1 by omega]
  cases m <;> simp [busMuxDrawing,List.getElem?_append,bmmExtra,hq]

theorem bmm_get_dmisc :
    (busMuxDrawing n ws L true).blocks[2*n+3+ws.length]? = some (.dmisc,.delay L true) := by
  rw [show 2*n+3+ws.length = (n+(n+ws.length+2))+1 by omega]
  simp [busMuxDrawing]

theorem bmm_get_pack :
    (busMuxDrawing n ws L m).blocks[2*n+2+2*bmmExtra m+ws.length]? = some (.bussify,bussifyPrim ws.length) := by
  rw [show 2*n+2+2*bmmExtra m+ws.length = (n+(n+ws.length+2*bmmExtra m+1))+1 by omega]
  cases m <;> simp [busMuxDrawing,List.getElem?_append,bmmExtra]
  all_goals simp [Nat.add_assoc]

theorem bmm_get_out :
    (busMuxDrawing n ws L m).blocks[2*n+3+2*bmmExtra m+ws.length]? = some (.out,.outport 1) := by
  rw [show 2*n+3+2*bmmExtra m+ws.length = (n+(n+ws.length+2*bmmExtra m+2))+1 by omega]
  cases m <;> simp [busMuxDrawing,List.getElem?_append,bmmExtra]
  all_goals simp [Nat.add_assoc]

theorem bmm_get_misco :
    (busMuxDrawing n ws L true).blocks[2*n+6+ws.length]? = some (.misco,.outport 2) := by
  rw [show 2*n+6+ws.length = (n+(n+ws.length+5))+1 by omega]
  simp [busMuxDrawing,List.getElem?_append]
  simp [Nat.add_assoc]

theorem bmm_index_cases (i : ℕ) (hi : i<2*n+ws.length+4+3*bmmExtra m) :
    i=0 ∨ (∃ k<n, i=1+k) ∨ (m=true ∧ i=n+1) ∨ i=n+1+bmmExtra m ∨
    (∃ k<n, i=n+2+bmmExtra m+k) ∨ (∃ q<ws.length, i=2*n+2+bmmExtra m+q) ∨
    (m=true ∧ i=2*n+3+ws.length) ∨ i=2*n+2+2*bmmExtra m+ws.length ∨
    i=2*n+3+2*bmmExtra m+ws.length ∨ (m=true ∧ i=2*n+6+ws.length) := by
  by_cases hd : 1 ≤ i ∧ i < 1+n
  · exact Or.inr (Or.inl ⟨i-1,by omega,by omega⟩)
  by_cases he : n+2+bmmExtra m ≤ i ∧ i < n+2+bmmExtra m+n
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i-(n+2+bmmExtra m),by omega,by omega⟩))))
  by_cases hq : 2*n+2+bmmExtra m ≤ i ∧ i < 2*n+2+bmmExtra m+ws.length
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i-(2*n+2+bmmExtra m),by omega,by omega⟩)))))
  have hr : i=0 ∨ (m=true ∧ i=n+1) ∨ i=n+1+bmmExtra m ∨
      (m=true ∧ i=2*n+3+ws.length) ∨ i=2*n+2+2*bmmExtra m+ws.length ∨
      i=2*n+3+2*bmmExtra m+ws.length ∨ (m=true ∧ i=2*n+6+ws.length) := by
    cases m <;> simp_all [bmmExtra] <;> omega
  rcases hr with h|h|h|h|h|h|h <;> aesop

theorem bmm_index_get (i : ℕ) (hi : i<2*n+ws.length+4+3*bmmExtra m) :
    ((busMuxDrawing n ws L m).blocks[i]?).map (fun v => bmmIndex n ws.length m v.1) = some i := by
  rcases bmm_index_cases n ws m i hi with rfl | ⟨k,hk,rfl⟩ | ⟨rfl,rfl⟩ | rfl |
    ⟨k,hk,rfl⟩ | ⟨q,hq,rfl⟩ | ⟨rfl,rfl⟩ | rfl | rfl | ⟨rfl,rfl⟩
  · rw [bmm_get_sel]; rfl
  · rw [bmm_get_data n ws L m k hk]; rfl
  · rw [bmm_get_misci]; rfl
  · rw [bmm_get_selector]; rfl
  · rw [bmm_get_expand n ws L m k hk]; rfl
  · rw [bmm_get_mux n ws L m q hq]; rfl
  · rw [bmm_get_dmisc]; simp [bmmIndex,bmmExtra,Nat.add_assoc]
  · rw [bmm_get_pack]; rfl
  · rw [bmm_get_out]; rfl
  · rw [bmm_get_misco]; simp [bmmIndex,bmmExtra,Nat.add_assoc]

theorem bmm_find (i : ℕ) (key : BM) (p : Prim)
    (hb : (busMuxDrawing n ws L m).blocks[i]? = some (key,p)) :
    (busMuxDrawing n ws L m).blocks.toArray.findIdx? (·.1 = key) = some i := by
  obtain ⟨hi,hbi⟩ := List.getElem?_eq_some_iff.mp hb
  have hi' : i < 2*n+ws.length+4+3*bmmExtra m := by simpa using hi
  apply Array.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨by simpa using hi,by simpa using congrArg Prod.fst hbi,?_⟩
  intro j hj he
  have hjl : j < (busMuxDrawing n ws L m).blocks.length := by omega
  have hidx := bmm_index_get n ws L m i hi'
  rw [hb] at hidx
  simp only [Option.map_some,Option.some.injEq] at hidx
  have hidxj := bmm_index_get n ws L m j (by omega)
  simp only [List.getElem?_eq_getElem hjl,Option.map_some,Option.some.injEq] at hidxj
  have he' : ((busMuxDrawing n ws L m).blocks[j]'hjl).1 = key := by simpa using he
  rw [he',hidx] at hidxj
  omega


private theorem bmm_mem_wires (n : ℕ) (widths : List ℕ) (L : ℕ) (misc : Bool) (v : Wire BM) :
    v ∈ (busMuxDrawing n widths L misc).wires ↔
      v = ⟨.sel,1,.selExpand,1⟩ ∨
      (∃ k < n, v = ⟨.d k,1,.expand k,1⟩) ∨
      (∃ q < widths.length, v = ⟨.selExpand,q+1,.mux q,1⟩ ∨
        ∃ k < n, v = ⟨.expand k,q+1,.mux q,k+2⟩) ∨
      (misc = true ∧ v = ⟨.misci,1,.dmisc,1⟩) ∨
      (∃ q < widths.length, v = ⟨.mux q,1,.bussify,q+1⟩) ∨
      v = ⟨.bussify,1,.out,1⟩ ∨
      (misc = true ∧ v = ⟨.dmisc,1,.misco,1⟩) := by
  cases misc <;> simp [busMuxDrawing,List.mem_map,List.mem_flatMap,List.mem_range] <;> aesop

private def bmmDriverSpec : BM → ℕ → Option (BM × ℕ)
  | .selExpand, _ => some (.sel,1)
  | .expand k, _ => some (.d k,1)
  | .mux q, j => if j = 1 then some (.selExpand,q+1) else some (.expand (j-2),q+1)
  | .bussify, j => some (.mux (j-1),1)
  | .dmisc, _ => some (.misci,1) | .out, _ => some (.bussify,1)
  | .misco, _ => some (.dmisc,1) | _, _ => none

private theorem bmm_wire_spec (n : ℕ) (widths : List ℕ) (L : ℕ) (misc : Bool) (v : Wire BM)
    (hv : v ∈ (busMuxDrawing n widths L misc).wires) :
    bmmDriverSpec v.dst v.dp = some (v.src,v.sp) := by
  rcases (bmm_mem_wires n widths L misc v).mp hv with rfl|⟨k,_,rfl⟩|
    ⟨q,_,rfl|⟨k,_,rfl⟩⟩|⟨_,rfl⟩|⟨q,_,rfl⟩|rfl|⟨_,rfl⟩ <;>
    simp [bmmDriverSpec]

private theorem bmm_driver (n : ℕ) (widths : List ℕ) (L : ℕ) (misc : Bool) (v : Wire BM)
    (hv : v ∈ (busMuxDrawing n widths L misc).wires) :
    (busMuxDrawing n widths L misc).driver v.dst v.dp = some (v.src,v.sp) := by
  apply Netlist.driver_of_unique _ _ _ _ _ hv
  intro w hw hd hp
  have h := bmm_wire_spec n widths L misc w hw
  rw [hd,hp] at h
  exact Option.some.inj (h.symm.trans (bmm_wire_spec n widths L misc v hv))

theorem bmm_w_selExpand (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool) :
    (busMuxDrawing n ws L m).driver .selExpand 1 = some (.sel,1) := by
  apply bmm_driver n ws L m ⟨.sel,1,.selExpand,1⟩
  simp [busMuxDrawing]

theorem bmm_w_expand (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool) (k : ℕ) (hk : k < n) :
    (busMuxDrawing n ws L m).driver (.expand k) 1 = some (.d k,1) := by
  apply bmm_driver n ws L m ⟨.d k,1,.expand k,1⟩
  exact (bmm_mem_wires n ws L m _).mpr (Or.inr (Or.inl ⟨k,hk,rfl⟩))

theorem bmm_w_mux_sel (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool) (q : ℕ) (hq : q < ws.length) :
    (busMuxDrawing n ws L m).driver (.mux q) 1 = some (.selExpand,q+1) := by
  apply bmm_driver n ws L m ⟨.selExpand,q+1,.mux q,1⟩
  exact (bmm_mem_wires n ws L m _).mpr (Or.inr (Or.inr (Or.inl ⟨q,hq,Or.inl rfl⟩)))

theorem bmm_w_mux_data (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool)
    (q k : ℕ) (hq : q < ws.length) (hk : k < n) :
    (busMuxDrawing n ws L m).driver (.mux q) (k+2) = some (.expand k,q+1) := by
  apply bmm_driver n ws L m ⟨.expand k,q+1,.mux q,k+2⟩
  exact (bmm_mem_wires n ws L m _).mpr
    (Or.inr (Or.inr (Or.inl ⟨q,hq,Or.inr ⟨k,hk,rfl⟩⟩)))

theorem bmm_w_pack (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool) (q : ℕ) (hq : q < ws.length) :
    (busMuxDrawing n ws L m).driver .bussify (q+1) = some (.mux q,1) := by
  apply bmm_driver n ws L m ⟨.mux q,1,.bussify,q+1⟩
  exact (bmm_mem_wires n ws L m _).mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q,hq,rfl⟩)))))

theorem bmm_w_out (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool) :
    (busMuxDrawing n ws L m).driver .out 1 = some (.bussify,1) := by
  apply bmm_driver n ws L m ⟨.bussify,1,.out,1⟩
  simp [busMuxDrawing]

theorem bmm_w_dmisc (n : ℕ) (ws : List ℕ) (L : ℕ) :
    (busMuxDrawing n ws L true).driver .dmisc 1 = some (.misci,1) := by
  apply bmm_driver n ws L true ⟨.misci,1,.dmisc,1⟩
  simp [busMuxDrawing]

theorem bmm_w_misco (n : ℕ) (ws : List ℕ) (L : ℕ) :
    (busMuxDrawing n ws L true).driver .misco 1 = some (.dmisc,1) := by
  apply bmm_driver n ws L true ⟨.dmisc,1,.misco,1⟩
  simp [busMuxDrawing]


theorem bmm_runPrim (i : ℕ) (key : BM) (prim : Prim)
    (hb : (busMuxDrawing n ws L m).blocks[i]? = some (key,prim)) :
    runPrim (busMuxDrawing n ws L m) i = prim := by
  simp [runPrim,hb]

theorem bmm_find_list (i : ℕ) (key : BM) (prim : Prim)
    (hb : (busMuxDrawing n ws L m).blocks[i]? = some (key,prim)) :
    (busMuxDrawing n ws L m).blocks.findIdx? (·.1 = key) = some i := by
  simpa using bmm_find n ws L m i key prim hb

theorem bmm_row (i : ℕ) (key : BM) (prim : Prim)
    (hb : (busMuxDrawing n ws L m).blocks[i]? = some (key,prim)) :
    (runDrivers (busMuxDrawing n ws L m))[i]? = some
      (((List.range prim.arity).map fun j => do
        let (src,q) ← (busMuxDrawing n ws L m).driver key (j+1)
        let k ← (busMuxDrawing n ws L m).blocks.toArray.findIdx? (·.1 = src)
        pure (k,q)).toArray) := by
  unfold runDrivers
  rw [Array.getElem?_map]
  simp only [List.getElem?_toArray,hb,Option.map_some]


theorem bmm_drivers_sel : (runDrivers (busMuxDrawing n ws L m))[0]? = some #[] := by
  rw [bmm_row n ws L m _ _ _ (bmm_get_sel n ws L m)]
  rfl

theorem bmm_drivers_data (k : ℕ) (hk : k<n) :
    (runDrivers (busMuxDrawing n ws L m))[1+k]? = some #[] := by
  rw [bmm_row n ws L m _ _ _ (bmm_get_data n ws L m k hk)]
  rfl

theorem bmm_drivers_misci : (runDrivers (busMuxDrawing n ws L true))[n+1]? = some #[] := by
  rw [bmm_row n ws L true _ _ _ (bmm_get_misci n ws L)]
  rfl

theorem bmm_drivers_selector :
    (runDrivers (busMuxDrawing n ws L m))[n+1+bmmExtra m]? = some #[some (0,1)] := by
  rw [bmm_row n ws L m _ _ _ (bmm_get_selector n ws L m)]
  simp [busMuxMultiRunSelectorPrim,Prim.arity,List.range_succ,bmm_w_selExpand,
    bmm_find_list n ws L m _ _ _ (bmm_get_sel n ws L m)]

theorem bmm_drivers_expand (k : ℕ) (hk : k<n) :
    (runDrivers (busMuxDrawing n ws L m))[n+2+bmmExtra m+k]? = some #[some (1+k,1)] := by
  rw [bmm_row n ws L m _ _ _ (bmm_get_expand n ws L m k hk)]
  simp [busMuxMultiRunSplitPrim,debusPrim,Prim.arity,List.range_succ,bmm_w_expand n ws L m k hk,
    bmm_find_list n ws L m _ _ _ (bmm_get_data n ws L m k hk)]

theorem bmm_drivers_mux (q : ℕ) (hq : q<ws.length) :
    (runDrivers (busMuxDrawing n ws L m))[2*n+2+bmmExtra m+q]? =
      some ((some (n+1+bmmExtra m,q+1) ::
        (List.range n).map (fun k => some (n+2+bmmExtra m+k,q+1))).toArray) := by
  rw [bmm_row n ws L m _ _ _ (bmm_get_mux n ws L m q hq)]
  simp [Prim.arity,List.range_succ_eq_map,bmm_w_mux_sel n ws L m q hq,
    bmm_find_list n ws L m _ _ _ (bmm_get_selector n ws L m)]
  intro k hk
  simp [bmm_w_mux_data n ws L m q k hq hk,
    bmm_find_list n ws L m _ _ _ (bmm_get_expand n ws L m k hk)]

theorem bmm_drivers_pack :
    (runDrivers (busMuxDrawing n ws L m))[2*n+2+2*bmmExtra m+ws.length]? =
      some ((List.range ws.length).toArray.map fun q => some (2*n+2+bmmExtra m+q,1)) := by
  rw [bmm_row n ws L m _ _ _ (bmm_get_pack n ws L m)]
  simp only [bussifyPrim,Prim.arity,List.map_toArray]
  congr 1
  apply Array.ext
  · simp
  · intro q hq hj
    have hq' : q<ws.length := by simpa using hq
    simp [bmm_w_pack n ws L m q hq',
      bmm_find_list n ws L m _ _ _ (bmm_get_mux n ws L m q hq')]

theorem bmm_drivers_out :
    (runDrivers (busMuxDrawing n ws L m))[2*n+3+2*bmmExtra m+ws.length]? =
      some #[some (2*n+2+2*bmmExtra m+ws.length,1)] := by
  rw [bmm_row n ws L m _ _ _ (bmm_get_out n ws L m)]
  simp [Prim.arity,List.range_succ,bmm_w_out,bmm_find_list n ws L m _ _ _ (bmm_get_pack n ws L m)]

theorem bmm_drivers_dmisc :
    (runDrivers (busMuxDrawing n ws L true))[2*n+3+ws.length]? = some #[some (n+1,1)] := by
  rw [bmm_row n ws L true _ _ _ (bmm_get_dmisc n ws L)]
  simp [Prim.arity,List.range_succ,bmm_w_dmisc,bmm_find_list n ws L true _ _ _ (bmm_get_misci n ws L)]

theorem bmm_drivers_misco :
    (runDrivers (busMuxDrawing n ws L true))[2*n+6+ws.length]? = some #[some (2*n+3+ws.length,1)] := by
  rw [bmm_row n ws L true _ _ _ (bmm_get_misco n ws L)]
  simp [Prim.arity,List.range_succ,bmm_w_misco,bmm_find_list n ws L true _ _ _ (bmm_get_dmisc n ws L)]

theorem bmm_blocks : (busMuxDrawing n ws L m).blocks =
    [(.sel,.inport 1)] ++ (List.range n).map (fun k => (.d k,.inport (k+2))) ++
    (if m then [(.misci,.inport (n+2))] else []) ++
    [(.selExpand,busMuxMultiRunSelectorPrim n ws.length)] ++
    (List.range n).map (fun k => (.expand k,busMuxMultiRunSplitPrim ws)) ++
    (List.range ws.length).map (fun q => (.mux q,.mux n L)) ++
    (if m then [(.dmisc,.delay L true)] else []) ++
    [(.bussify,bussifyPrim ws.length),(.out,.outport 1)] ++
    (if m then [(.misco,.outport 2)] else []) := rfl

theorem bmm_collect (T : ℕ) (st : RunState) :
    runCollect (busMuxDrawing n ws L m) T st = if m then
      #[((st[2*n+5+ws.length]!).bind (·[0]?)).getD (Array.replicate (T+1) none),
        ((st[2*n+6+ws.length]!).bind (·[0]?)).getD (Array.replicate (T+1) none)]
      else #[((st[2*n+3+ws.length]!).bind (·[0]?)).getD (Array.replicate (T+1) none)] := by
  have hz (k : ℕ) : (List.replicate k (0 : ℕ)).foldl max 0 = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ,ih]
  have hf : (List.range n).findIdx? (fun _ => false) = none := by simp [List.findIdx?_eq_none_iff]
  cases m <;> simp [runCollect,bmm_blocks,busMuxMultiRunSelectorPrim,busMuxMultiRunSplitPrim,
    debusPrim,bussifyPrim,List.map_map,Function.comp_def,List.foldl_append,hz,
    List.findIdx?_cons,List.findIdx?_map,hf,show Array.range 2 = #[0,1] from rfl,
    two_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

end Casper.Blocks
