/- Pure arithmetic summary of the pairwise signals carried by adder_tree. -/
import CasperLean.Blocks.AdderTreeValueLemmas
import CasperLean.Blocks.AdderTreeDepthLemmas

namespace Casper.Blocks
open Casper.HW Casper.Fixed

/-- Complete a finitely fitted physical input with zeros outside its supplied
prefix. No assumption on physical inputs after the horizon is needed. -/
def AdderTreeSignal.ofPrefix (bp : ℤ) (T w : ℕ) (hw : 0 < w)
    (x : ℕ → ℕ) (hx : ∀ t ≤ T, x t < 2^w) : AdderTreeSignal bp where
  width := w
  width_pos := hw
  bits t := if t ≤ T then x t else 0
  bits_lt t := by
    by_cases ht : t ≤ T
    · simpa [ht] using hx t ht
    · simp [ht]

@[simp] theorem AdderTreeSignal.ofPrefix_value (bp : ℤ) (T w : ℕ) (hw : 0 < w)
    (x : ℕ → ℕ) (hx : ∀ t ≤ T, x t < 2^w) (t : ℕ) (ht : t ≤ T) :
    (AdderTreeSignal.ofPrefix bp T w hw x hx).value t =
      ⟨{w := w,arith := .signed,bp := bp},x t⟩ := by
  simp [AdderTreeSignal.ofPrefix,AdderTreeSignal.value,ht]

/-- The fixed-type signal obtained by repeatedly applying the drawn pairing
rule, with the actual equal-latency delay for each odd final operand. -/
def adderTreeSignalFinish {bp : ℤ} (L : ℕ) (xs : List (AdderTreeSignal bp)) : AdderTreeSignal bp :=
  if _h : 1 < xs.length then adderTreeSignalFinish L (adderTreeStageSignals L xs)
  else xs[0]!
termination_by xs.length
decreasing_by
  rw [adderTreeStageSignals_length]
  exact adderStageCount_lt _ _h

/-- The decoded result is the zero-initialized full-precision sum at the
actual stage depth, including every carried odd operand. -/
theorem adderTreeSignalFinish_val {bp : ℤ} (L : ℕ) (xs : List (AdderTreeSignal bp))
    (hn : 0 < xs.length) (t : ℕ) :
    ((adderTreeSignalFinish L xs).value t).val =
      delayed (ceilLog2 xs.length*L) 0
        (fun s => (xs.map (fun x => (x.value s).val)).sum) t := by
  by_cases h : 1 < xs.length
  · rw [adderTreeSignalFinish]
    simp only [h,↓reduceDIte]
    rw [adderTreeSignalFinish_val L (adderTreeStageSignals L xs)
      (by rw [adderTreeStageSignals_length]; exact adderStageCount_pos _ hn) t]
    have hstage (s : ℕ) :
        ((adderTreeStageSignals L xs).map (fun x => (x.value s).val)).sum =
          delayed L 0 (fun u => (xs.map (fun x => (x.value u).val)).sum) s :=
      adderTreeStageSignals_sum L xs s
    simp only [hstage,delayed_delayed,adderTreeStageSignals_length]
    rw [ceilLog2_half _ h]
    simp [adderStageCount,Nat.add_mul,Nat.add_comm]
  · have hl : xs.length = 1 := by omega
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp hl
    simp [adderTreeSignalFinish,ceilLog2]
termination_by xs.length
decreasing_by
  rw [adderTreeStageSignals_length]
  exact adderStageCount_lt _ h

/-- Before the full tree latency has elapsed, the fitted result's raw bits
are exactly zero. -/
theorem adderTreeSignalFinish_startup {bp : ℤ} (L : ℕ) (xs : List (AdderTreeSignal bp))
    (hn : 0 < xs.length) (t : ℕ) (ht : t < ceilLog2 xs.length*L) :
    (adderTreeSignalFinish L xs).bits t = 0 := by
  rw [AdderTreeSignal.bits_eq_toBits_val,adderTreeSignalFinish_val L xs hn]
  simp [delayed,show ¬ ceilLog2 xs.length*L ≤ t by omega,toBits]

/-- Once the tree has filled, its decoded output is the exact earlier sum. -/
theorem adderTreeSignalFinish_after {bp : ℤ} (L : ℕ) (xs : List (AdderTreeSignal bp))
    (hn : 0 < xs.length) (t : ℕ) (ht : ceilLog2 xs.length*L ≤ t) :
    ((adderTreeSignalFinish L xs).value t).val =
      (xs.map (fun x => (x.value (t-ceilLog2 xs.length*L)).val)).sum := by
  rw [adderTreeSignalFinish_val L xs hn]
  simp [delayed,ht]

/-- A maximal first width grows by exactly one bit at each actual tree stage. -/
theorem adderTreeSignalFinish_width {bp : ℤ} (L : ℕ) (xs : List (AdderTreeSignal bp))
    (hn : 0 < xs.length) (W : ℕ) (hfirst : (xs[0]!).width = W)
    (hb : ∀ x ∈ xs, x.width ≤ W) :
    (adderTreeSignalFinish L xs).width = W+ceilLog2 xs.length := by
  by_cases h : 1 < xs.length
  · rw [adderTreeSignalFinish]
    simp only [h,↓reduceDIte]
    rw [adderTreeSignalFinish_width L (adderTreeStageSignals L xs)
      (by rw [adderTreeStageSignals_length]; exact adderStageCount_pos _ hn)
      (W+1) (adderTreeStageSignals_first_width L xs W h hfirst hb)
      (adderTreeStageSignals_width_le L xs W hb)]
    rw [adderTreeStageSignals_length,ceilLog2_half _ h]
    simp [adderStageCount,Nat.add_assoc,Nat.add_comm]
  · have hl : xs.length = 1 := by omega
    rw [getElem!_pos xs 0 hn] at hfirst
    simp [adderTreeSignalFinish,ceilLog2,hl,hfirst]
termination_by xs.length
decreasing_by
  rw [adderTreeStageSignals_length]
  exact adderStageCount_lt _ h

end Casper.Blocks
