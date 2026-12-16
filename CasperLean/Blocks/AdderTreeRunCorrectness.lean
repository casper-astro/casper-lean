/- Physical finite-prefix correctness of the original integer adder_tree. -/
import CasperLean.Blocks.AdderTreeRunPrefix
import CasperLean.Blocks.AdderTreeRunNodeValues
import CasperLean.Blocks.AdderTreeRunOutput

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The exact finite input array read by the generated tree's physical `out`
interface: sync at input 1, followed by the N data inputs. -/
def adderTreeOutInputs (N : ℕ) (inp : ℕ → ℕ → Option TV) (T : ℕ) :
    Array (Array (Option TV)) :=
  (List.range (N+1)).toArray.map fun k =>
    (List.range (T+1)).toArray.map fun t => inp (k+1) t

theorem adderTreeOutInputs_sample (N : ℕ) (inp : ℕ → ℕ → Option TV)
    (T k t : ℕ) (hk : k < N+1) (ht : t ≤ T) :
    ((adderTreeOutInputs N inp T)[k]?.bind (·[t]?)).getD none = inp (k+1) t := by
  simp [adderTreeOutInputs,hk,show t < T+1 by omega]

/-- Actual generated execution returns the canonical full-precision tree
signal. Only the supplied finite input prefix is required to be present. -/
theorem adderTree_sem_signal (N L : ℕ) (first : Bool) (impl : String) (hN : 0 < N)
    {bp : ℤ} (xs : List (AdderTreeSignal bp)) (hlen : xs.length = N)
    (ins : Array ATRStream) (fuel T : ℕ)
    (hx : ∀ i < N, ∀ t ≤ T, (ins[i+1]?.bind (·[t]?)).getD none = some ((xs[i]!).value t))
    (t : ℕ) (ht : t ≤ T) :
    ((Netlist.sem fuel (adderTree (adderTreeParams N L first impl)) ins T)[1]?.bind
      (·[t]?)).getD none = some ((adderTreeSignalFinish L xs).value t) := by
  rw [adderTree_sem N L first impl hN fuel ins T]
  simpa using adderTreeRunNode_data_value N L first impl hN xs hlen ins T hx t ht

/-- The physical data output has the exact widened signed format and
encodes the delayed sum of all fitted input words, including odd input counts. -/
theorem adderTree_sem_value (N L w : ℕ) (bp : ℤ) (first : Bool) (impl : String)
    (hN : 0 < N) (hw : 0 < w) (ins : Array ATRStream) (fuel T : ℕ)
    (x : Fin N → ℕ → ℕ) (hfit : ∀ i t, t ≤ T → x i t < 2^w)
    (hx : ∀ i : Fin N, ∀ t ≤ T,
      (ins[i.val+1]?.bind (·[t]?)).getD none = some ⟨{w:=w,arith:=.signed,bp:=bp},x i t⟩)
    (t : ℕ) (ht : t ≤ T) :
    ((Netlist.sem fuel (adderTree (adderTreeParams N L first impl)) ins T)[1]?.bind
      (·[t]?)).getD none =
      some ⟨{w:=w+ceilLog2 N,arith:=.signed,bp:=bp},
        toBits (w+ceilLog2 N) (delayed (ceilLog2 N*L) 0
          (fun s => ∑ i : Fin N, ofBits true w (x i s)) t)⟩ := by
  rw [adderTree_sem_signal N L first impl hN
    (adderTreePrefixSignals N w bp T hw x hfit)
    (adderTreePrefixSignals_length N w bp T hw x hfit) ins fuel T (by
      intro i hi u hu
      rw [adderTreePrefixSignals_value N w bp T hw x hfit i u hi hu]
      exact hx ⟨i,hi⟩ u hu) t ht]
  rw [adderTreePrefixSignals_finish_value N L w bp T hN hw x hfit t ht]

/-- Decoding the actual physical result gives the integer sum itself;
the output-width growth prevents wraparound in the full-precision tree. -/
theorem adderTree_sem_sum (N L w : ℕ) (bp : ℤ) (first : Bool) (impl : String)
    (hN : 0 < N) (hw : 0 < w) (ins : Array ATRStream) (fuel T : ℕ)
    (x : Fin N → ℕ → ℕ) (hfit : ∀ i t, t ≤ T → x i t < 2^w)
    (hx : ∀ i : Fin N, ∀ t ≤ T,
      (ins[i.val+1]?.bind (·[t]?)).getD none = some ⟨{w:=w,arith:=.signed,bp:=bp},x i t⟩)
    (t : ℕ) (ht : t ≤ T) :
    (((Netlist.sem fuel (adderTree (adderTreeParams N L first impl)) ins T)[1]?.bind
      (·[t]?)).getD none).map TV.val =
      some (delayed (ceilLog2 N*L) 0 (fun s => ∑ i : Fin N, ofBits true w (x i s)) t) := by
  rw [adderTree_sem_signal N L first impl hN
    (adderTreePrefixSignals N w bp T hw x hfit)
    (adderTreePrefixSignals_length N w bp T hw x hfit) ins fuel T (by
      intro i hi u hu
      rw [adderTreePrefixSignals_value N w bp T hw x hfit i u hi hu]
      exact hx ⟨i,hi⟩ u hu) t ht]
  simp only [Option.map_some,adderTreePrefixSignals_finish_val N L w bp T hN hw x hfit t ht]

/-- Every startup sample before the total pipeline latency is a present
zero in the final full-precision output format. -/
theorem adderTree_sem_startup (N L w : ℕ) (bp : ℤ) (first : Bool) (impl : String)
    (hN : 0 < N) (hw : 0 < w) (ins : Array ATRStream) (fuel T : ℕ)
    (x : Fin N → ℕ → ℕ) (hfit : ∀ i t, t ≤ T → x i t < 2^w)
    (hx : ∀ i : Fin N, ∀ t ≤ T,
      (ins[i.val+1]?.bind (·[t]?)).getD none = some ⟨{w:=w,arith:=.signed,bp:=bp},x i t⟩)
    (t : ℕ) (ht : t ≤ T) (hstart : t < ceilLog2 N*L) :
    ((Netlist.sem fuel (adderTree (adderTreeParams N L first impl)) ins T)[1]?.bind
      (·[t]?)).getD none = some ⟨{w:=w+ceilLog2 N,arith:=.signed,bp:=bp},0⟩ := by
  rw [adderTree_sem_value N L w bp first impl hN hw ins fuel T x hfit hx t ht]
  simp [delayed,show ¬ceilLog2 N*L ≤ t by omega,toBits]

/-- The independent physical sync output has the same total latency as
the data tree and preserves its fixed supplied type. -/
theorem adderTree_sem_sync_value (N L : ℕ) (first : Bool) (impl : String) (hN : 0 < N)
    (ins : Array ATRStream) (fuel T : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ t ≤ T, (ins[0]?.bind (·[t]?)).getD none = some ⟨ty,x t⟩)
    (t : ℕ) (ht : t ≤ T) :
    ((Netlist.sem fuel (adderTree (adderTreeParams N L first impl)) ins T)[0]?.bind
      (·[t]?)).getD none = some ⟨ty,delayed (ceilLog2 N*L) 0 x t⟩ := by
  rw [adderTree_sem N L first impl hN fuel ins T]
  simpa using adderTreeRunNode_sync_value N L first impl hN ins T ty x hx t ht

/-- The physical interface reads exactly N+1 streams from its supplied
one-based inputs, as determined by the original generator's inport list. -/
theorem adderTreeDrawing_out (N L : ℕ) (first : Bool) (impl : String)
    (inp : ℕ → ℕ → Option TV) (fuel n t : ℕ) :
    (adderTreeDrawing N L first impl).out inp fuel n t =
      (((adderTreeDrawing N L first impl).run (adderTreeOutInputs N inp t) t)[n-1]?.bind
        (·[t]?)).getD none := by
  unfold Netlist.out
  exact congrArg (fun k : ℕ =>
    (((adderTreeDrawing N L first impl).run
      ((List.range k).toArray.map fun j =>
        (List.range (t+1)).toArray.map fun u => inp (j+1) u) t)[n-1]?.bind
          (·[t]?)).getD none) (adderTreeDrawing_input_max N L first impl)

/-- Full-precision signed addition on output 2 of the actual returned netlist.
The external assumptions stop at the requested physical observation cycle. -/
theorem adderTree_out_value (N L w : ℕ) (bp : ℤ) (first : Bool) (impl : String)
    (hN : 0 < N) (hw : 0 < w) (inp : ℕ → ℕ → Option TV) (fuel t : ℕ)
    (x : Fin N → ℕ → ℕ) (hfit : ∀ i u, u ≤ t → x i u < 2^w)
    (hx : ∀ i : Fin N, ∀ u ≤ t,
      inp (i.val+2) u = some ⟨{w:=w,arith:=.signed,bp:=bp},x i u⟩)
    (nl : Netlist AddV) (hg : adderTree (adderTreeParams N L first impl) = .ok nl) :
    nl.out inp fuel 2 t =
      some ⟨{w:=w+ceilLog2 N,arith:=.signed,bp:=bp},
        toBits (w+ceilLog2 N) (delayed (ceilLog2 N*L) 0
          (fun s => ∑ i : Fin N, ofBits true w (x i s)) t)⟩ := by
  rw [adderTree_generate N L first impl hN] at hg
  cases Except.ok.inj hg
  rw [adderTreeDrawing_out]
  have he := adderTree_sem_value N L w bp first impl hN hw (adderTreeOutInputs N inp t)
    fuel t x hfit (by
      intro i u hu
      rw [adderTreeOutInputs_sample N inp t (i.val+1) u (by omega) hu]
      exact hx i u hu) t (Nat.le_refl t)
  rw [adderTree_generate N L first impl hN] at he
  exact he

/-- The actual netlist's decoded physical data output is the delayed
mathematical sum, not merely a matching modular encoding. -/
theorem adderTree_out_sum (N L w : ℕ) (bp : ℤ) (first : Bool) (impl : String)
    (hN : 0 < N) (hw : 0 < w) (inp : ℕ → ℕ → Option TV) (fuel t : ℕ)
    (x : Fin N → ℕ → ℕ) (hfit : ∀ i u, u ≤ t → x i u < 2^w)
    (hx : ∀ i : Fin N, ∀ u ≤ t,
      inp (i.val+2) u = some ⟨{w:=w,arith:=.signed,bp:=bp},x i u⟩)
    (nl : Netlist AddV) (hg : adderTree (adderTreeParams N L first impl) = .ok nl) :
    (nl.out inp fuel 2 t).map TV.val =
      some (delayed (ceilLog2 N*L) 0 (fun s => ∑ i : Fin N, ofBits true w (x i s)) t) := by
  rw [adderTree_generate N L first impl hN] at hg
  cases Except.ok.inj hg
  rw [adderTreeDrawing_out]
  have he := adderTree_sem_sum N L w bp first impl hN hw (adderTreeOutInputs N inp t)
    fuel t x hfit (by
      intro i u hu
      rw [adderTreeOutInputs_sample N inp t (i.val+1) u (by omega) hu]
      exact hx i u hu) t (Nat.le_refl t)
  rw [adderTree_generate N L first impl hN] at he
  exact he

/-- Sync on output 1 is the independently delayed physical input 1. -/
theorem adderTree_out_sync (N L : ℕ) (first : Bool) (impl : String) (hN : 0 < N)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ u ≤ t, inp 1 u = some ⟨ty,x u⟩)
    (nl : Netlist AddV) (hg : adderTree (adderTreeParams N L first impl) = .ok nl) :
    nl.out inp fuel 1 t = some ⟨ty,delayed (ceilLog2 N*L) 0 x t⟩ := by
  rw [adderTree_generate N L first impl hN] at hg
  cases Except.ok.inj hg
  rw [adderTreeDrawing_out]
  have he := adderTree_sem_sync_value N L first impl hN (adderTreeOutInputs N inp t)
    fuel t ty x (by
      intro u hu
      rw [adderTreeOutInputs_sample N inp t 0 u (by omega) hu]
      exact hx u hu) t (Nat.le_refl t)
  rw [adderTree_generate N L first impl hN] at he
  exact he

end Casper.Blocks
