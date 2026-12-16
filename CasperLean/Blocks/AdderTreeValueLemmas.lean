/- Exact full-precision stage values and registered sums for adder_tree. -/
import CasperLean.Blocks.AdderTreeStructure

namespace Casper.Blocks
open Casper.HW Casper.Fixed

/-- A total signed stream of one positive width and fixed binary point. -/
structure AdderTreeSignal (bp : ℤ) where
  width : ℕ
  width_pos : 0 < width
  bits : ℕ → ℕ
  bits_lt : ∀ t, bits t < 2^width

instance (bp : ℤ) : Inhabited (AdderTreeSignal bp) :=
  ⟨⟨1,by omega,fun _ => 0,by intro t; norm_num⟩⟩

def AdderTreeSignal.value {bp : ℤ} (s : AdderTreeSignal bp) (t : ℕ) : TV :=
  ⟨{w := s.width,arith := .signed,bp := bp},s.bits t⟩

theorem AdderTreeSignal.fitted {bp : ℤ} (s : AdderTreeSignal bp) (t : ℕ) :
    SignedFitted (s.value t) := ⟨s.width_pos,rfl,rfl,s.bits_lt t⟩

def AdderTreeSignal.delay {bp : ℤ} (L : ℕ) (x : AdderTreeSignal bp) : AdderTreeSignal bp where
  width := x.width
  width_pos := x.width_pos
  bits := delayed L 0 x.bits
  bits_lt t := by
    unfold delayed
    split
    · exact x.bits_lt _
    · positivity

def AdderTreeSignal.add {bp : ℤ} (L : ℕ) (x y : AdderTreeSignal bp) : AdderTreeSignal bp where
  width := max x.width y.width+1
  width_pos := by omega
  bits := delayed L 0 (fun t => toBits (max x.width y.width+1) ((x.value t).val+(y.value t).val))
  bits_lt t := by
    unfold delayed
    split
    · exact toBits_lt _ _
    · positivity

/-- Exact actual primitive equation, with flags left arbitrary. -/
theorem AdderTreeSignal.evalComb_add {bp : ℤ} (L : ℕ) (beh : Bool) (hw : String)
    (x y : AdderTreeSignal bp) (t : ℕ) :
    (Prim.addTree L beh hw).evalComb [x.value t,y.value t] =
      some ⟨{w := max x.width y.width+1,arith := .signed,bp := bp},
        toBits (max x.width y.width+1) ((x.value t).val+(y.value t).val)⟩ := by
  have hwid : (max ((x.width : ℤ)-bp) ((y.width : ℤ)-bp)+1+bp).toNat =
      max x.width y.width+1 := by omega
  simp [Prim.evalComb,Prim.addFullEval,value,hwid]

private theorem atSignal_add_decoded {bp : ℤ} (x y : AdderTreeSignal bp) (t : ℕ) :
    (⟨{w := max x.width y.width+1,arith := .signed,bp := bp},
      toBits (max x.width y.width+1) ((x.value t).val+(y.value t).val)⟩ : TV).val =
      (x.value t).val+(y.value t).val := by
  obtain ⟨z,hz,_,_,_,hv⟩ := evalComb_addTree_signed (x.value t) (y.value t)
    (x.fitted t) (y.fitted t) rfl 0 false "Fabric"
  rw [AdderTreeSignal.evalComb_add] at hz
  cases Option.some.inj hz
  exact hv

/-- A registered stage adder decodes to the exact delayed sum without overflow. -/
theorem AdderTreeSignal.add_val {bp : ℤ} (L : ℕ) (x y : AdderTreeSignal bp) (t : ℕ) :
    ((x.add L y).value t).val = delayed L 0 (fun s => (x.value s).val+(y.value s).val) t := by
  by_cases ht : L ≤ t
  · simpa [add,value,delayed,ht] using atSignal_add_decoded x y (t-L)
  · simp [add,value,delayed,ht,TV.val,ofBits]

/-- The odd-operand register preserves its decoded value with the same latency. -/
theorem AdderTreeSignal.delay_val {bp : ℤ} (L : ℕ) (x : AdderTreeSignal bp) (t : ℕ) :
    ((x.delay L).value t).val = delayed L 0 (fun s => (x.value s).val) t := by
  by_cases ht : L ≤ t
  · simp [delay,value,delayed,ht]
  · simp [delay,value,delayed,ht,TV.val,ofBits]

/-- Value stream at the actual zero-based output position of one stage. -/
def adderTreeStageSignal {bp : ℤ} (L : ℕ) (xs : List (AdderTreeSignal bp)) (q : ℕ) : AdderTreeSignal bp :=
  if q < xs.length/2 then (xs[2*q]!).add L (xs[2*q+1]!) else (xs[2*q]!).delay L

def adderTreeStageSignals {bp : ℤ} (L : ℕ) (xs : List (AdderTreeSignal bp)) : List (AdderTreeSignal bp) :=
  (List.range (adderStageCount xs.length)).map (adderTreeStageSignal L xs)

@[simp] theorem adderTreeStageSignals_length {bp : ℤ} (L : ℕ) (xs : List (AdderTreeSignal bp)) :
    (adderTreeStageSignals L xs).length = adderStageCount xs.length := by
  simp [adderTreeStageSignals]

/-- Pairing every operand once, with the odd tail retained, preserves the integer sum. -/
theorem adderTree_pair_sum (n : ℕ) (f : ℕ → ℤ) :
    ((List.range (adderStageCount n)).map (fun q =>
      if q < n/2 then f (2*q)+f (2*q+1) else f (2*q))).sum =
      ((List.range n).map f).sum := by
  induction n using Nat.twoStepInduction generalizing f with
  | zero => simp [adderStageCount]
  | one => simp [adderStageCount,List.range_succ]
  | more n ih _ =>
    have hn : adderStageCount (n+2) = adderStageCount n+1 := by simp [adderStageCount]; omega
    rw [hn,List.range_succ_eq_map]
    simp only [List.map_cons,List.map_map,List.sum_cons,Function.comp_def]
    have hzero : 0 < (n+2)/2 := by omega
    simp only [Nat.mul_zero,Nat.zero_add,hzero,↓reduceIte]
    have htail : (List.range (adderStageCount n)).map (fun q =>
        if q+1 < (n+2)/2 then f (2*(q+1))+f (2*(q+1)+1) else f (2*(q+1))) =
        (List.range (adderStageCount n)).map (fun q =>
        if q < n/2 then (fun k => f (k+2)) (2*q)+(fun k => f (k+2)) (2*q+1)
          else (fun k => f (k+2)) (2*q)) := by
      apply List.map_congr_left
      intro q _
      simp [Nat.mul_add,Nat.add_assoc]
    rw [htail,ih (fun k => f (k+2))]
    rw [List.range_succ_eq_map,List.range_succ_eq_map]
    simp [List.map_map,Function.comp_def,Nat.add_assoc]
    ring

/-- All outputs of the actual stage have the same delay, including odd paths. -/
theorem adderTreeStageSignals_sum {bp : ℤ} (L : ℕ) (xs : List (AdderTreeSignal bp)) (t : ℕ) :
    ((adderTreeStageSignals L xs).map (fun x => (x.value t).val)).sum =
      delayed L 0 (fun s => (xs.map (fun x => (x.value s).val)).sum) t := by
  simp only [adderTreeStageSignals,List.map_map,Function.comp_def]
  by_cases ht : L ≤ t
  · have he (q : ℕ) : ((adderTreeStageSignal L xs q).value t).val =
        if q < xs.length/2 then ((xs[2*q]!).value (t-L)).val+((xs[2*q+1]!).value (t-L)).val
        else ((xs[2*q]!).value (t-L)).val := by
      unfold adderTreeStageSignal
      split <;> simp [AdderTreeSignal.add_val,AdderTreeSignal.delay_val,delayed,ht]
    simp only [he,delayed,ht,↓reduceIte]
    rw [adderTree_pair_sum xs.length (fun i => ((xs[i]!).value (t-L)).val)]
    apply congrArg List.sum
    apply List.ext_getElem
    · simp
    · intro i hi hj
      have hi' : i < xs.length := by simpa using hi
      simp [List.getElem?_eq_getElem hi']
  · have he (q : ℕ) : ((adderTreeStageSignal L xs q).value t).val = 0 := by
      unfold adderTreeStageSignal
      split <;> simp [AdderTreeSignal.add_val,AdderTreeSignal.delay_val,delayed,ht]
    simp [he,delayed,ht]


/-- A uniform upper width bound increases by at most one at a full-precision stage. -/
theorem adderTreeStageSignals_width_le {bp : ℤ} (L : ℕ) (xs : List (AdderTreeSignal bp))
    (W : ℕ) (hb : ∀ x ∈ xs, x.width ≤ W) :
    ∀ y ∈ adderTreeStageSignals L xs, y.width ≤ W+1 := by
  intro y hy
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
  have hq' := List.mem_range.mp hq
  have hl := adderStage_source_bound xs.length q hq'
  have hleft : (xs[2*q]!).width ≤ W := by
    rw [getElem!_pos xs _ hl]
    exact hb _ (List.getElem_mem hl)
  unfold adderTreeStageSignal
  split <;> rename_i ha
  · have hr := adderStage_second_source_bound xs.length q ha
    have hright : (xs[2*q+1]!).width ≤ W := by
      rw [getElem!_pos xs _ hr]
      exact hb _ (List.getElem_mem hr)
    change max (xs[2*q]!).width (xs[2*q+1]!).width+1 ≤ W+1
    omega
  · change (xs[2*q]!).width ≤ W+1
    omega

/-- If the first operand has the maximal width, the first sum gains exactly one bit. -/
theorem adderTreeStageSignals_first_width {bp : ℤ} (L : ℕ) (xs : List (AdderTreeSignal bp))
    (W : ℕ) (hn : 1 < xs.length) (hfirst : (xs[0]!).width = W)
    (hb : ∀ x ∈ xs, x.width ≤ W) :
    ((adderTreeStageSignals L xs)[0]!).width = W+1 := by
  have hc : 0 < adderStageCount xs.length := adderStageCount_pos _ (by omega)
  have ha : 0 < xs.length/2 := by omega
  have hr : (xs[1]!).width ≤ W := by
    rw [getElem!_pos xs 1 hn]
    exact hb _ (List.getElem_mem hn)
  simp [adderTreeStageSignals,hc,adderTreeStageSignal,ha,AdderTreeSignal.add]
  simp only [List.getElem!_eq_getElem?_getD] at hfirst hr
  rw [hfirst,max_eq_left hr]

/-- The typed representation's raw bits are exactly the encoding of its decoded integer. -/
theorem AdderTreeSignal.bits_eq_toBits_val {bp : ℤ} (x : AdderTreeSignal bp) (t : ℕ) :
    x.bits t = Casper.Fixed.toBits x.width (x.value t).val := by
  have h := Casper.Fixed.toBits_ofBits true x.width (x.bits t)
  rw [Nat.mod_eq_of_lt (x.bits_lt t)] at h
  simpa [AdderTreeSignal.value,TV.val] using h.symm

end Casper.Blocks
