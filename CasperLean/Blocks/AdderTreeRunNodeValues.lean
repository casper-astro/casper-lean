/- Actual generated node values on a finite present input prefix. -/
import CasperLean.Blocks.AdderTreeRunNodeProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

private theorem atr_inport_sample (N L : ℕ) (first : Bool) (impl : String) (hN : 0 < N)
    (ins : Array ATRStream) (T : ℕ) (b : AddV) (k t : ℕ)
    (hp : (adderTreeDrawing N L first impl).prim b = some (.inport k)) (ht : t ≤ T) :
    (adderTreeRunNodeStream N L first impl ins T b)[t]?.getD none =
      (ins[k-1]?.bind (·[t]?)).getD none := by
  have he := adderTreeRunNode_equation N L first impl hN ins T b (.inport k) hp []
    (by simp [Prim.arity]) (by simp)
  rw [adderTreeRunNodeStream_sample,he]
  simp [runBlockStreams,show t < T+1 by omega]

private theorem atr_outport_sample (N L : ℕ) (first : Bool) (impl : String) (hN : 0 < N)
    (ins : Array ATRStream) (T : ℕ) (b a : AddV) (k t : ℕ)
    (hp : (adderTreeDrawing N L first impl).prim b = some (.outport k))
    (hd : (adderTreeDrawing N L first impl).driver b 1 = some (a,1)) :
    (adderTreeRunNodeStream N L first impl ins T b)[t]?.getD none =
      (adderTreeRunNodeStream N L first impl ins T a)[t]?.getD none := by
  have he := adderTreeRunNode_equation N L first impl hN ins T b (.outport k) hp [a]
    (by simp [Prim.arity]) (by
      intro j hj
      have hj' : j = 0 := by simp at hj; omega
      subst j
      simpa using hd)
  rw [adderTreeRunNodeStream_sample,he]
  simp [runBlockStreams]

/-- The physical data inport samples exactly its supplied optional stream. -/
theorem adderTreeRunNode_input (N L : ℕ) (first : Bool) (impl : String) (hN : 0 < N)
    (ins : Array ATRStream) (T i t : ℕ) (hi : i < N) (ht : t ≤ T) :
    (adderTreeRunNodeStream N L first impl ins T (.din (i+1)))[t]?.getD none =
      (ins[i+1]?.bind (·[t]?)).getD none := by
  have hp : (adderTreeDrawing N L first impl).prim (.din (i+1)) = some (.inport (i+2)) :=
    adderTreeDrawing_prim N L first impl _ _
      (adderTreeDrawing_initial_block N L first impl _ (by simp [adderTreeInitial,List.mem_map,hi]))
  simpa using atr_inport_sample N L first impl hN ins T (.din (i+1)) (i+2) t hp ht

/-- The final source node computes the full-precision tree signal using the
actual generated adders and odd-tail delays on the finite input prefix. -/
theorem adderTreeRunNode_data_value (N L : ℕ) (first : Bool) (impl : String) (hN : 0 < N)
    {bp : ℤ} (xs : List (AdderTreeSignal bp)) (hlen : xs.length = N)
    (ins : Array ATRStream) (T : ℕ)
    (hx : ∀ i < N, ∀ t ≤ T, (ins[i+1]?.bind (·[t]?)).getD none = some ((xs[i]!).value t))
    (t : ℕ) (ht : t ≤ T) :
    (adderTreeRunNodeStream N L first impl ins T .dout)[t]?.getD none =
      some ((adderTreeSignalFinish L xs).value t) := by
  let nl := adderTreeDrawing N L first impl
  let s := adderTreeInitial N L
  let first' := if impl = "on" then true else first
  let beh := decide (impl = "Behavioral")
  let hw := if impl = "Behavioral" then "Fabric" else impl
  let node := adderTreeRunNodeStream N L first impl ins T
  have hp (b : AddV) (p : Prim) (hb : (b,p) ∈ (adderTreeLoop L first' beh hw s).1) :
      nl.prim b = some p := adderTreeDrawing_prim N L first impl b p hb
  have hd (w : Wire AddV) (hw' : w ∈ (adderTreeLoop L first' beh hw s).2.1) :
      nl.driver w.dst w.dp = some (w.src,w.sp) :=
    adderTreeDrawing_driver N L first impl w (List.mem_append_left _ hw')
  have hin (i : ℕ) (hi : i < s.2.2.1.length) (u : ℕ) (hu : u ≤ T) :
      (node s.2.2.1[i]!)[u]?.getD none = some ((xs[i]!).value u) := by
    have hi' : i < N := by simpa [s,adderTreeInitial] using hi
    have he := adderTreeRunNode_input N L first impl hN ins T i u hi' hu
    simpa [s,adderTreeInitial,List.getElem?_range,hi',node] using he.trans (hx i hi' u hu)
  have he := adderTreeRun_loop_value nl ins T L first' beh hw s
    (by simpa [s,adderTreeInitial] using hN) node (adderTreeRunNode_laws N L first impl hN ins T)
    xs (by simpa [s,adderTreeInitial] using hlen) hp hd hin t ht
  have hpo : nl.prim .dout = some (.outport 2) :=
    adderTreeDrawing_prim N L first impl _ _
      (adderTreeDrawing_initial_block N L first impl _ (by simp [adderTreeInitial]))
  have hdo : nl.driver .dout 1 = some ((adderTreeLoop L first' beh hw s).2.2.1[0]!,1) :=
    adderTreeDrawing_driver N L first impl
      ⟨(adderTreeLoop L first' beh hw s).2.2.1[0]!,1,.dout,1⟩
      (by simp [adderTreeDrawing,s,first',beh,hw])
  change (node .dout)[t]?.getD none = _
  rw [atr_outport_sample N L first impl hN ins T .dout
    (adderTreeLoop L first' beh hw s).2.2.1[0]! 2 t hpo hdo]
  exact he

/-- Sync uses its independent drawn delay and retains its supplied type and
raw bits. The assumption concerns only samples through the given horizon. -/
theorem adderTreeRunNode_sync_value (N L : ℕ) (first : Bool) (impl : String) (hN : 0 < N)
    (ins : Array ATRStream) (T : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ t ≤ T, (ins[0]?.bind (·[t]?)).getD none = some ⟨ty,x t⟩)
    (t : ℕ) (ht : t ≤ T) :
    (adderTreeRunNodeStream N L first impl ins T .syncOut)[t]?.getD none =
      some ⟨ty,delayed (ceilLog2 N*L) 0 x t⟩ := by
  let nl := adderTreeDrawing N L first impl
  let node := adderTreeRunNodeStream N L first impl ins T
  have hp (b : AddV) (p : Prim) (h : (b,p) ∈ (adderTreeInitial N L).1) : nl.prim b = some p :=
    adderTreeDrawing_prim N L first impl b p (adderTreeDrawing_initial_block N L first impl _ h)
  have hd (w : Wire AddV) (h : w ∈ (adderTreeInitial N L).2.1) :
      nl.driver w.dst w.dp = some (w.src,w.sp) :=
    adderTreeDrawing_driver N L first impl w (adderTreeDrawing_initial_wire N L first impl _ h)
  have hs (u : ℕ) (hu : u ≤ T) : (node .sync)[u]?.getD none = some ⟨ty,x u⟩ := by
    have he := atr_inport_sample N L first impl hN ins T .sync 1 u
      (hp .sync (.inport 1) (by simp [adderTreeInitial])) hu
    simpa [node] using he.trans (hx u hu)
  have he := adderTreeRunNode_equation N L first impl hN ins T .syncDelay
    (.delay (ceilLog2 N*L) true) (hp .syncDelay _ (by simp [adderTreeInitial])) [.sync]
    (by simp [Prim.arity]) (by
      intro j hj
      have hj' : j = 0 := by simp at hj; omega
      subst j
      simpa using hd ⟨.sync,1,.syncDelay,1⟩ (by simp [adderTreeInitial]))
  have hdelay : (node .syncDelay)[t]?.getD none = some ⟨ty,delayed (ceilLog2 N*L) 0 x t⟩ := by
    rw [adderTreeRunNodeStream_sample,he]
    exact adderTreeRun_delay_raw_value ins T (ceilLog2 N*L) true (node .sync) ty x hs t ht
  change (node .syncOut)[t]?.getD none = _
  rw [atr_outport_sample N L first impl hN ins T .syncOut .syncDelay 1 t
    (hp .syncOut _ (by simp [adderTreeInitial]))
    (hd ⟨.syncDelay,1,.syncOut,1⟩ (by simp [adderTreeInitial]))]
  exact hdelay

end Casper.Blocks
