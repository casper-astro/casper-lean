/- Finite fitted physical words for the actual adder-tree arithmetic proof. -/
import CasperLean.Blocks.AdderTreeRunSignalValues

namespace Casper.Blocks
open Casper.HW Casper.Fixed

/-- Canonical bounded continuations of the physical input prefixes. Only the
supplied horizon must fit; later physical samples are not constrained. -/
def adderTreePrefixSignals (N w : ℕ) (bp : ℤ) (T : ℕ) (hw : 0 < w)
    (x : Fin N → ℕ → ℕ) (hfit : ∀ i t, t ≤ T → x i t < 2^w) :
    List (AdderTreeSignal bp) :=
  List.ofFn fun i => AdderTreeSignal.ofPrefix bp T w hw (x i) (hfit i)

@[simp] theorem adderTreePrefixSignals_length (N w : ℕ) (bp : ℤ) (T : ℕ) (hw : 0 < w)
    (x : Fin N → ℕ → ℕ) (hfit : ∀ i t, t ≤ T → x i t < 2^w) :
    (adderTreePrefixSignals N w bp T hw x hfit).length = N := by
  simp [adderTreePrefixSignals]

/-- The canonical signal equals the actual raw word on its finite prefix. -/
theorem adderTreePrefixSignals_value (N w : ℕ) (bp : ℤ) (T : ℕ) (hw : 0 < w)
    (x : Fin N → ℕ → ℕ) (hfit : ∀ i t, t ≤ T → x i t < 2^w)
    (i t : ℕ) (hi : i < N) (ht : t ≤ T) :
    ((adderTreePrefixSignals N w bp T hw x hfit)[i]!).value t =
      ⟨{w:=w,arith:=.signed,bp:=bp},x ⟨i,hi⟩ t⟩ := by
  rw [getElem!_pos _ i (by simpa using hi)]
  simp [adderTreePrefixSignals,AdderTreeSignal.ofPrefix,AdderTreeSignal.value,ht]

private theorem prefix_width (N w : ℕ) (bp : ℤ) (T : ℕ) (hw : 0 < w)
    (x : Fin N → ℕ → ℕ) (hfit : ∀ i t, t ≤ T → x i t < 2^w)
    (z : AdderTreeSignal bp) (hz : z ∈ adderTreePrefixSignals N w bp T hw x hfit) :
    z.width = w := by
  simp only [adderTreePrefixSignals,List.mem_ofFn] at hz
  obtain ⟨i,rfl⟩ := hz
  rfl

private theorem prefix_sum (N w : ℕ) (bp : ℤ) (T : ℕ) (hw : 0 < w)
    (x : Fin N → ℕ → ℕ) (hfit : ∀ i t, t ≤ T → x i t < 2^w)
    (t : ℕ) (ht : t ≤ T) :
    ((adderTreePrefixSignals N w bp T hw x hfit).map (fun z => (z.value t).val)).sum =
      ∑ i : Fin N, ofBits true w (x i t) := by
  simp [adderTreePrefixSignals,List.map_ofFn,List.sum_ofFn,Function.comp_def,
    AdderTreeSignal.ofPrefix,AdderTreeSignal.value,TV.val,ht]

/-- The decoded result is the mathematical signed sum, with no loss from
wrapping or requantization, on the supplied finite prefix. -/
theorem adderTreePrefixSignals_finish_val (N L w : ℕ) (bp : ℤ) (T : ℕ)
    (hN : 0 < N) (hw : 0 < w) (x : Fin N → ℕ → ℕ)
    (hfit : ∀ i t, t ≤ T → x i t < 2^w) (t : ℕ) (ht : t ≤ T) :
    ((adderTreeSignalFinish L (adderTreePrefixSignals N w bp T hw x hfit)).value t).val =
      delayed (ceilLog2 N*L) 0 (fun s => ∑ i : Fin N, ofBits true w (x i s)) t := by
  have hn : 0 < (adderTreePrefixSignals N w bp T hw x hfit).length := by simpa using hN
  rw [adderTreeSignalFinish_val L _ hn,adderTreePrefixSignals_length]
  by_cases hd : ceilLog2 N*L ≤ t
  · simp only [delayed,hd,↓reduceIte]
    exact prefix_sum N w bp T hw x hfit _ (by omega)
  · simp [delayed,hd]

/-- The exact raw output format and encoded delayed signed sum, obtained
from only finite-prefix fitting of the original physical words. -/
theorem adderTreePrefixSignals_finish_value (N L w : ℕ) (bp : ℤ) (T : ℕ)
    (hN : 0 < N) (hw : 0 < w) (x : Fin N → ℕ → ℕ)
    (hfit : ∀ i t, t ≤ T → x i t < 2^w) (t : ℕ) (ht : t ≤ T) :
    (adderTreeSignalFinish L (adderTreePrefixSignals N w bp T hw x hfit)).value t =
      ⟨{w:=w+ceilLog2 N,arith:=.signed,bp:=bp},
        toBits (w+ceilLog2 N) (delayed (ceilLog2 N*L) 0
          (fun s => ∑ i : Fin N, ofBits true w (x i s)) t)⟩ := by
  let xs := adderTreePrefixSignals N w bp T hw x hfit
  have hlen : xs.length = N := adderTreePrefixSignals_length N w bp T hw x hfit
  have hpos : 0 < xs.length := by omega
  have hfirst : (xs[0]!).width = w := by
    rw [getElem!_pos xs 0 hpos]
    exact prefix_width N w bp T hw x hfit _ (List.getElem_mem hpos)
  have hwidth : (adderTreeSignalFinish L xs).width = w+ceilLog2 N := by
    simpa only [hlen] using adderTreeSignalFinish_width L xs hpos w hfirst
      (fun z hz => le_of_eq (prefix_width N w bp T hw x hfit z hz))
  have hdecoded : ((adderTreeSignalFinish L xs).value t).val =
      delayed (ceilLog2 N*L) 0 (fun s => ∑ i : Fin N, ofBits true w (x i s)) t := by
    exact adderTreePrefixSignals_finish_val N L w bp T hN hw x hfit t ht
  change (⟨{w:=(adderTreeSignalFinish L xs).width,arith:=.signed,bp:=bp},
    (adderTreeSignalFinish L xs).bits t⟩ : TV) = _
  rw [AdderTreeSignal.bits_eq_toBits_val,hdecoded,hwidth]

end Casper.Blocks
