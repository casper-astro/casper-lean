/- Source-normalized scalar A versus vector B comparisons, as used by butterfly. -/
import CasperLean.Blocks.BusRelationalRunValue

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Exact source masks: A has one unsigned field; B has N fields and scalar
binary-point/type masks which the generator itself expands. -/
def busRelationalScalarUnsignedParams (w N : ℕ) (r : BusRelation) (L : ℕ) : BusRelationalP :=
  ⟨[(w : ℤ)],[0],[0],List.replicate N (w : ℤ),[0],[0],r.mode,L,false,false⟩

def busRelationalUnsignedLane (w : ℕ) : BusExpandLane := ⟨w,0,false⟩

private theorem brrb_comps (N : ℕ) (hn : 0<N) :
    ([1,1,1,N,1,1].eraseDups.mergeSort (· ≤ ·)) = if N=1 then [1] else [1,N] := by
  by_cases he : N=1
  · subst N; simp [List.eraseDups_cons]
  · simp [List.eraseDups_cons,he,show 1≤N by omega]

private theorem brrb_fold {α β γ : Type} (xs : List α) (init : List β × List γ)
    (f : α → List β) (g : α → List γ) :
    xs.foldl (fun s x => (s.1++f x,s.2++g x)) init =
      (init.1++xs.flatMap f,init.2++xs.flatMap g) := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih => simp [ih,List.append_assoc]

/-- Actual scalar-mask normalization and cleanup, preserving the source's modulo
port routing and its original nested splitters. -/
theorem busRelationalScalarUnsigned_generate (w N : ℕ) (hw : 0<w) (hn : 0<N)
    (r : BusRelation) (L : ℕ) :
    busRelational (busRelationalScalarUnsignedParams w N r L) = .ok
      (busRelationalRunDrawing [busRelationalUnsignedLane w]
        (List.replicate N (busRelationalUnsignedLane w)) r L N (fun _ => 0) id) := by
  have hneg : ¬(w : ℤ) ≤ 0 := by omega
  have hrep := repTo_of_length (List.replicate N (w : ℤ)) N hn (by simp)
  have hmax : max N 1 = N := by omega
  have hmax' : max 1 N = N := by omega
  simp only [busRelational,busRelationalScalarUnsignedParams,Bool.false_eq_true,ite_false]
  simp only [List.any_cons,List.any_nil,List.any_replicate,hneg,decide_false,
    Bool.false_or,ite_self,List.length_cons,List.length_nil,List.length_replicate,
    Nat.zero_add,List.cons_append,List.nil_append]
  rw [brrb_comps N hn]
  have hc : ¬((if N=1 then [1] else [1,N]).length > 2 ∨
      (if N=1 then [1] else [1,N]).length = 2 ∧ (if N=1 then [1] else [1,N]).head? ≠ some 1) := by
    by_cases he : N=1 <;> simp [he]
  simp only [hc,ite_false]
  simp only [List.foldl_cons,List.foldl_nil,max_self,Nat.zero_max,Nat.mod_one,Nat.mod_self,hmax,hmax',
    ne_eq,not_true_eq_false,false_or,ite_false,repTo_singleton,hrep,Bind.bind,Except.bind,
    List.replicate_one,List.forIn_pure_yield_eq_foldl]
  change Except.ok (Netlist.clean _) = _
  rw [brrb_fold]
  have hwire : (List.range N).flatMap (fun i =>
      [(⟨BRl.aDebus,1,.rel (i+1),1⟩ : Wire BRl),⟨.bDebus,i%N+1,.rel (i+1),2⟩]) =
      (List.range N).flatMap (fun i =>
      [⟨.aDebus,1,.rel (i+1),1⟩,⟨.bDebus,i+1,.rel (i+1),2⟩]) := by
    apply List.flatMap_congr
    intro i hi
    rw [Nat.mod_eq_of_lt (List.mem_range.mp hi)]
  simp only [hwire,← List.map_eq_flatMap]
  rw [← busRelationalRunDrawing_clean [busRelationalUnsignedLane w]
    (List.replicate N (busRelationalUnsignedLane w)) r L N (fun _ => 0) id]
  apply congrArg (fun nl : Netlist BRl => (Except.ok nl.clean : Except String (Netlist BRl)))
  simp [busRelationalRunDrawing,busRelationalRunSplit,busRelationalUnsignedLane]
  congr 1

/-- Exact optional-stream semantics of the actual scalar-mask initializer. -/
theorem busRelationalScalarUnsigned_sem (w N : ℕ) (hw : 0<w) (hn : 0<N)
    (r : BusRelation) (L fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (busRelational (busRelationalScalarUnsignedParams w N r L)) ins T =
      busRelationalRunStreams [busRelationalUnsignedLane w]
        (List.replicate N (busRelationalUnsignedLane w)) r L N (fun _ => 0) id ins T := by
  rw [busRelationalScalarUnsigned_generate w N hw hn r L]
  exact busRelationalRunDrawing_run _ _ _ _ _ _ _ _ _

/-- Finite-prefix scalar-to-vector comparisons, using the source's actual
parameter expansion and nested splitter/packer runners. Raw words need not fit. -/
theorem busRelationalScalarUnsigned_sem_value (w N : ℕ) (hw : 0<w) (hn : 0<N)
    (r : BusRelation) (L fuel T : ℕ) (ins : Array (Array (Option TV))) (x y : ℕ → TV)
    (hwA : ∀ s ≤ T, (x s).ty.w = w) (hwB : ∀ s ≤ T, (y s).ty.w = N*w)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some (x s))
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some (y s))
    (t : ℕ) (ht : t ≤ T) :
    ((Netlist.sem fuel (busRelational (busRelationalScalarUnsignedParams w N r L)) ins T)[0]?.bind
      (·[t]?)).getD none = some (busRelationalRunOutput [busRelationalUnsignedLane w]
        (List.replicate N (busRelationalUnsignedLane w)) r L N (fun _ => 0) id x y t) := by
  have hv : (busRelationalUnsignedLane w).Valid := by
    simp [busRelationalUnsignedLane,BusExpandLane.Valid,hw]
  rw [busRelationalScalarUnsigned_sem w N hw hn r L]
  apply busRelationalRunStreams_value _ _ _ _ _ _ _ hn
    (by simpa using hv) (by intro a ha; simpa [List.mem_replicate.mp ha |>.2] using hv)
    (by intro i hi; simp) (by intro i hi; simpa using hi)
    ins T x y _ _ hx hy t ht
  · simpa [busExpandWidths,busRelationalUnsignedLane] using hwA
  · simpa [busExpandWidths,busRelationalUnsignedLane,List.sum_replicate] using hwB

/-- Unsigned comparisons inspect the low scalar field and the selected
MSB-first vector field, independently of the incoming metadata. -/
theorem busRelationalScalarUnsigned_bit (w N : ℕ) (r : BusRelation)
    (x y : TV) (i : ℕ) (hi : i<N) :
    busRelationalRunBit [busRelationalUnsignedLane w]
      (List.replicate N (busRelationalUnsignedLane w)) r (fun _ => 0) id x y i =
      if r.test (x.bits % 2^w) (field (List.replicate N w) y.bits i) then 1 else 0 := by
  simp [busRelationalRunBit,busRelationalLaneValue,busRelationalUnsignedLane,
    BusRelation.bit,BusExpandLane.ty,busExpandWidths,List.getD,hi,TV.val,
    Casper.Fixed.ofBits,Casper.field]

/-- The exact four-bit scalar mask and one-cycle inequality used by butterfly. -/
theorem busRelationalButterfly_sem_value (N : ℕ) (hn : 0<N)
    (fuel T : ℕ) (ins : Array (Array (Option TV))) (x y : ℕ → TV)
    (hwA : ∀ s ≤ T, (x s).ty.w = 4) (hwB : ∀ s ≤ T, (y s).ty.w = N*4)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some (x s))
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some (y s))
    (t : ℕ) (ht : t ≤ T) :
    ((Netlist.sem fuel (busRelational (busRelationalScalarUnsignedParams 4 N .ne 1)) ins T)[0]?.bind
      (·[t]?)).getD none = some ⟨{w:=N},Casper.concat ((List.range N).map fun i =>
        (delayed 1 0 (fun s => if (x s).bits % 16 ≠ field (List.replicate N 4) (y s).bits i
          then 1 else 0) t,1))⟩ := by
  rw [busRelationalScalarUnsigned_sem_value 4 N (by omega) hn .ne 1 fuel T ins x y hwA hwB hx hy t ht]
  unfold busRelationalRunOutput
  congr 3
  apply List.map_congr_left
  intro i hi
  have he : (fun s => busRelationalRunBit [busRelationalUnsignedLane 4]
      (List.replicate N (busRelationalUnsignedLane 4)) .ne (fun _ => 0) id (x s) (y s) i) =
      (fun s => if (x s).bits % 16 ≠ field (List.replicate N 4) (y s).bits i then 1 else 0) := by
    funext s
    rw [busRelationalScalarUnsigned_bit 4 N .ne _ _ i (List.mem_range.mp hi)]
    simp only [BusRelation.test]
    norm_cast
    simp
  exact congrArg (fun f => (delayed 1 0 f t,1)) he

end Casper.Blocks
