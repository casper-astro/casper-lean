/- The actual butterfly overflow regrouping and comparison children. -/
import CasperLean.Blocks.MungeRunProofs
import CasperLean.Blocks.BusRelationalRunBroadcast

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Pair the two-bit sum and difference flag groups for each complex input. -/
def butterflyFlagOrder (n : ℕ) : List ℕ :=
  (List.range n).flatMap fun k => [k,n+k]

/-- Exact source mask for the butterfly's flag munge. -/
def butterflyFlagParams (n : ℕ) : MungeP :=
  ⟨2*n,List.replicate (2*n) 2,
    (List.range n).flatMap (fun k => [(k : ℤ),(n+k : ℤ)]),.unsigned,0⟩

theorem butterflyFlagOrder_length (n : ℕ) : (butterflyFlagOrder n).length = 2*n := by
  simp [butterflyFlagOrder,List.length_flatMap,List.map_const',Nat.mul_comm]

theorem butterflyFlagOrder_bound (n k : ℕ) (hk : k ∈ butterflyFlagOrder n) : k < 2*n := by
  obtain ⟨i,hi,hk⟩ := List.mem_flatMap.mp hk
  have hi' : i < n := List.mem_range.mp hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl <;> omega

/-- Scalar source syntax is exactly the existing arbitrary munge parameter form. -/
theorem butterflyFlagParams_eq (n : ℕ) :
    butterflyFlagParams n = mungeParams (List.replicate (2*n) 2) (butterflyFlagOrder n) .unsigned 0 := by
  simp [butterflyFlagParams,mungeParams,butterflyFlagOrder,List.map_flatMap,List.flatMap_assoc]

private theorem bff_widths (n : ℕ) :
    Casper.Munge.outWidths (List.replicate (2*n) 2) (butterflyFlagOrder n) =
      List.replicate (2*n) 2 := by
  have he : (butterflyFlagOrder n).map (fun q => (List.replicate (2*n) 2).getD q 0) =
      (butterflyFlagOrder n).map (fun _ => 2) := by
    apply List.map_congr_left
    intro q hq
    simp [List.getD, butterflyFlagOrder_bound n q hq]
  simpa [Casper.Munge.outWidths,List.map_const',butterflyFlagOrder_length] using he

/-- Exact typed regrouped flags, with no interpretation as ideal arithmetic overflow. -/
def butterflyFlagMungeValue (n x : ℕ) : TV :=
  mungeOutput (List.replicate (2*n) 2) (butterflyFlagOrder n) .unsigned 0 x

theorem butterflyFlagMungeValue_width (n x : ℕ) :
    (butterflyFlagMungeValue n x).ty.w = 4*n := by
  change (Casper.Munge.outWidths (List.replicate (2*n) 2) (butterflyFlagOrder n)).sum = _
  rw [bff_widths]
  simp
  omega

theorem butterflyFlagMunge_sem (n : ℕ) (hn : 0<n)
    (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (munge (butterflyFlagParams n)) ins T =
      #[mungeRunStream (List.replicate (2*n) 2) (butterflyFlagOrder n) .unsigned 0 ins T] := by
  rw [butterflyFlagParams_eq]
  apply munge_positive_sem
  · simp; omega
  · intro w hw; simp only [List.mem_replicate] at hw; omega
  · intro q hq; simpa using butterflyFlagOrder_bound n q hq
  · exact Int.natCast_nonneg _

/-- The actual generated regrouping needs only this cycle's width-correct input. -/
theorem butterflyFlagMunge_sem_value (n : ℕ) (hn : 0<n)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (v : TV)
    (hw : v.ty.w = 4*n) (ht : t≤T)
    (hx : (ins[0]?.bind (·[t]?)).getD none = some v) :
    ((Netlist.sem fuel (munge (butterflyFlagParams n)) ins T)[0]?.bind (·[t]?)).getD none =
      some (butterflyFlagMungeValue n v.bits) := by
  rw [butterflyFlagParams_eq]
  apply munge_positive_sem_value
  · simp; omega
  · intro w hw; simp only [List.mem_replicate] at hw; omega
  · intro q hq; simpa using butterflyFlagOrder_bound n q hq
  · exact Int.natCast_nonneg _
  · rw [butterflyFlagOrder_length]; omega
  · simp [hw,Nat.mul_comm,Nat.mul_left_comm]
  · exact hx
  · exact ht

private theorem bff_pair_widths {α : Type} (xs : List α) (a b : α → ℕ) :
    ((xs.flatMap fun x => [(a x,2),(b x,2)]).map Prod.snd).sum = 4*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]; omega

private theorem bff_concat_pairs {α : Type} (xs : List α) (a b : α → ℕ) :
    Casper.concat (xs.flatMap fun x => [(a x,2),(b x,2)]) =
      Casper.concat (xs.map fun x => (4*a x+b x,4)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [Casper.concat,ih,bff_pair_widths,List.map_map,Function.comp_def,
      List.map_const',pow_add]
    ring

/-- The source places the two sum flags above the two difference flags for each input. -/
def butterflyFlagPair (n x i : ℕ) : ℕ :=
  4*Casper.field (List.replicate (2*n) 2) x i +
    Casper.field (List.replicate (2*n) 2) x (n+i)

private theorem bff_field_bound (n x i : ℕ) (hi : i < 2*n) :
    Casper.field (List.replicate (2*n) 2) x i < 4 := by
  simpa [List.getD,hi] using Casper.field_lt (List.replicate (2*n) 2) x i

theorem butterflyFlagPair_fits (n x i : ℕ) (hi : i < n) : butterflyFlagPair n x i < 16 := by
  have ha := bff_field_bound n x i (by omega)
  have hb := bff_field_bound n x (n+i) (by omega)
  unfold butterflyFlagPair
  omega

/-- Explicit grouping of the actual reordered stock-flag bits. -/
theorem butterflyFlagMungeValue_bits (n x : ℕ) :
    (butterflyFlagMungeValue n x).bits =
      Casper.concat ((List.range n).map fun i => (butterflyFlagPair n x i,4)) := by
  unfold butterflyFlagMungeValue mungeOutput Casper.Munge.out butterflyFlagOrder
  rw [List.map_flatMap]
  have he : (List.range n).flatMap (fun i =>
      [i,n+i].map (fun j => (Casper.field (List.replicate (2*n) 2) x j,
        (List.replicate (2*n) 2).getD j 0))) =
      (List.range n).flatMap (fun i =>
        [(Casper.field (List.replicate (2*n) 2) x i,2),
          (Casper.field (List.replicate (2*n) 2) x (n+i),2)]) := by
    apply List.flatMap_congr
    intro i hi
    have h : i < n := List.mem_range.mp hi
    simp [List.getD,show i < 2*n by omega,show n+i < 2*n by omega]
  rw [he,bff_concat_pairs]
  rfl

/-- The four-bit field tested by each comparator is exactly its paired flags. -/
theorem butterflyFlagMungeValue_field (n x i : ℕ) (hi : i < n) :
    Casper.field (List.replicate n 4) (butterflyFlagMungeValue n x).bits i =
      butterflyFlagPair n x i := by
  rw [butterflyFlagMungeValue_bits]
  have hf : Casper.Fits ((List.range n).map fun j => (butterflyFlagPair n x j,4)) := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
    exact butterflyFlagPair_fits n x j (List.mem_range.mp hj)
  have h := Casper.field_concat _ hf i (by simpa using hi)
  simpa [List.map_map,Function.comp_def,List.map_const',hi] using h

/-- A paired comparator is asserted exactly when either source two-bit flag group is nonzero. -/
theorem butterflyFlagPair_ne_zero (n x i : ℕ) :
    butterflyFlagPair n x i ≠ 0 ↔
      Casper.field (List.replicate (2*n) 2) x i ≠ 0 ∨
      Casper.field (List.replicate (2*n) 2) x (n+i) ≠ 0 := by
  unfold butterflyFlagPair
  omega

/-- Actual child input array: source Constant zero and the generated munge output. -/
def butterflyFlagCompareInputs (n : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    Array (Array (Option TV)) :=
  #[(List.range (T+1)).toArray.map (fun _ => some (⟨{w:=4},0⟩ : TV)),
    (Netlist.sem 64 (munge (butterflyFlagParams n)) ins T)[0]?.getD (Array.replicate (T+1) none)]

/-- The actual generated flag-munge and comparator hierarchy. -/
def butterflyFlagPipeline (n : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    Array (Array (Option TV)) :=
  Netlist.sem 64 (busRelational (busRelationalScalarUnsignedParams 4 n .ne 1))
    (butterflyFlagCompareInputs n ins T) T

/-- Finite-prefix execution of both actual children: one delayed bit per input,
asserted when its paired stock flag groups are nonzero. Incoming raw bits and type
tags are unrestricted apart from the declared aggregate width. -/
theorem butterflyFlagPipeline_value (n : ℕ) (hn : 0<n) (T t : ℕ)
    (ins : Array (Array (Option TV))) (x : ℕ → TV) (ht : t≤T)
    (hw : ∀ s≤T, (x s).ty.w = 4*n)
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none = some (x s)) :
    ((butterflyFlagPipeline n ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=n},Casper.concat ((List.range n).map fun i =>
        (delayed 1 0 (fun s => if butterflyFlagPair n (x s).bits i ≠ 0 then 1 else 0) t,1))⟩ := by
  have ha (s : ℕ) (hs : s≤T) :
      ((butterflyFlagCompareInputs n ins T)[0]?.bind (·[s]?)).getD none =
        some (⟨{w:=4},0⟩ : TV) := by
    simp [butterflyFlagCompareInputs,show s < T+1 by omega]
  have hb (s : ℕ) (hs : s≤T) :
      ((butterflyFlagCompareInputs n ins T)[1]?.bind (·[s]?)).getD none =
        some (butterflyFlagMungeValue n (x s).bits) := by
    simpa [butterflyFlagCompareInputs,run_sample_default] using
      butterflyFlagMunge_sem_value n hn 64 T s ins (x s) (hw s hs) hs (hx s hs)

  have h := busRelationalButterfly_sem_value n hn 64 T (butterflyFlagCompareInputs n ins T)
    (fun _ => ⟨{w:=4},0⟩) (fun s => butterflyFlagMungeValue n (x s).bits)
    (by intros; rfl)
    (by intros; simp [butterflyFlagMungeValue_width,Nat.mul_comm]) ha hb t ht
  rw [butterflyFlagPipeline,h]
  congr 2
  apply congrArg Casper.concat
  apply List.map_congr_left
  intro i hi
  have hi' : i < n := List.mem_range.mp hi
  have he : (fun s => if (0 : ℕ) % 16 ≠
      Casper.field (List.replicate n 4) (butterflyFlagMungeValue n (x s).bits).bits i then 1 else 0) =
      (fun s => if butterflyFlagPair n (x s).bits i ≠ 0 then 1 else 0) := by
    funext s
    simp [butterflyFlagMungeValue_field n (x s).bits i hi',ne_comm]
  exact congrArg (fun f => (delayed 1 0 f t,1)) he

/-- The extra source comparison register initializes the packed flags to zero. -/
theorem butterflyFlagPipeline_startup (n : ℕ) (hn : 0<n) (T : ℕ)
    (ins : Array (Array (Option TV))) (x : ℕ → TV)
    (hw : ∀ s≤T, (x s).ty.w = 4*n)
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none = some (x s)) :
    ((butterflyFlagPipeline n ins T)[0]?.bind (·[0]?)).getD none = some ⟨{w:=n},0⟩ := by
  rw [butterflyFlagPipeline_value n hn T 0 ins x (by omega) hw hx]
  have hz (k : ℕ) : Casper.concat (List.replicate k (0,1)) = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ,Casper.concat,ih]
  simp [delayed,hz]

end Casper.Blocks
