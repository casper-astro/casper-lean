/- Correctness of the actual generated full-precision adder-tree drawing. -/
import CasperLean.Blocks.AdderTreeEvalLemmas

namespace Casper.Blocks
open Casper.HW

/-- The actual generated sync path is delayed by exactly the actual tree depth
multiplied by stage latency, including zero initialization. -/
theorem adderTreeDrawing_eval_sync (N L : ℕ) (first : Bool) (impl : String)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ t, inp 1 t = some ⟨ty,x t⟩) (g t : ℕ) :
    (adderTreeDrawing N L first impl).eval inp (g+3) t .syncOut 1 =
      some ⟨ty,delayed (ceilLog2 N*L) 0 x t⟩ := by
  have hp (b : AddV) (p : Prim) (h : (b,p) ∈ (adderTreeInitial N L).1) :=
    adderTreeDrawing_prim N L first impl b p (adderTreeDrawing_initial_block N L first impl _ h)
  have hd (w : Wire AddV) (h : w ∈ (adderTreeInitial N L).2.1) :=
    adderTreeDrawing_driver N L first impl w (adderTreeDrawing_initial_wire N L first impl _ h)
  rw [Netlist.eval_outport _ inp (hp .syncOut (.outport 1) (by simp [adderTreeInitial]))
    (hd ⟨.syncDelay,1,.syncOut,1⟩ (by simp [adderTreeInitial]))]
  apply Netlist.eval_delay_delayed _ inp
    (hp .syncDelay (.delay (ceilLog2 N*L) true) (by simp [adderTreeInitial]))
    (hd ⟨.sync,1,.syncDelay,1⟩ (by simp [adderTreeInitial])) (g+1)
  intro s
  rw [Netlist.eval_inport _ inp (hp .sync (.inport 1) (by simp [adderTreeInitial]))]
  exact hx s

/-- Sync correctness for any successful result of the actual generator. -/
theorem adderTree_eval_sync (N L : ℕ) (first : Bool) (impl : String) (hN : 0 < N)
    (nl : Netlist AddV) (hg : adderTree (adderTreeParams N L first impl) = .ok nl)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ t, inp 1 t = some ⟨ty,x t⟩) (f t : ℕ) (hf : 3 ≤ f) :
    nl.eval inp f t .syncOut 1 = some ⟨ty,delayed (ceilLog2 N*L) 0 x t⟩ := by
  rw [adderTree_generate N L first impl hN] at hg
  cases Except.ok.inj hg
  obtain ⟨g,rfl⟩ : ∃ g, f = g+3 := ⟨f-3,by omega⟩
  exact adderTreeDrawing_eval_sync N L first impl inp ty x hx g t


/-- Every data path, including every odd-tail register, computes the exact sum
with the same zero-initialized delay as the generated sync path. Inputs are total
signed fitted streams of a common binary point; their widths may differ. -/
theorem adderTreeDrawing_eval_data (N L : ℕ) (first : Bool) (impl : String) (hN : 0 < N)
    {bp : ℤ} (xs : List (AdderTreeSignal bp)) (hlen : xs.length = N)
    (inp : ℕ → ℕ → Option TV)
    (hx : ∀ i < N, ∀ t, inp (i+2) t = some ((xs[i]!).value t)) :
    ∃ z : AdderTreeSignal bp,
      (∀ g t, (adderTreeDrawing N L first impl).eval inp (g+ceilLog2 N+2) t .dout 1 = some (z.value t)) ∧
      (∀ t, (z.value t).val = delayed (ceilLog2 N*L) 0
        (fun t => (xs.map (fun x => (x.value t).val)).sum) t) ∧
      (∀ W, (xs[0]!).width = W → (∀ x ∈ xs, x.width ≤ W) → z.width = W+ceilLog2 N) := by
  let nl := adderTreeDrawing N L first impl
  let s := adderTreeInitial N L
  let first' := if impl = "on" then true else first
  let beh := decide (impl = "Behavioral")
  let hw := if impl = "Behavioral" then "Fabric" else impl
  have hp (b : AddV) (p : Prim) (hb : (b,p) ∈ (adderTreeLoop L first' beh hw s).1) :
      nl.prim b = some p := adderTreeDrawing_prim N L first impl b p hb
  have hd (w : Wire AddV) (hw' : w ∈ (adderTreeLoop L first' beh hw s).2.1) :
      nl.driver w.dst w.dp = some (w.src,w.sp) :=
    adderTreeDrawing_driver N L first impl w (List.mem_append_left _ hw')
  have hin (i : ℕ) (hi : i < s.2.2.1.length) (g t : ℕ) :
      nl.eval inp (g+1) t s.2.2.1[i]! 1 = some ((xs[i]!).value t) := by
    have hi' : i < N := by simpa [s,adderTreeInitial] using hi
    have hpi : nl.prim (.din (i+1)) = some (.inport (i+2)) :=
      adderTreeDrawing_prim N L first impl _ _
        (adderTreeDrawing_initial_block N L first impl _ (by simp [adderTreeInitial,List.mem_map,hi']))
    have he := nl.eval_inport inp hpi g t 1
    simpa [s,adderTreeInitial,List.getElem?_range,hi',hx i hi' t] using he
  obtain ⟨z,hze,hzv,hzw⟩ := adderTreeLoop_eval nl inp L first' beh hw s (by simpa [s,adderTreeInitial] using hN)
    xs (by simpa [s,adderTreeInitial] using hlen) hp hd 1 hin
  refine ⟨z,?_,?_,?_⟩
  · intro g t
    have hpo : nl.prim .dout = some (.outport 2) :=
      adderTreeDrawing_prim N L first impl _ _
        (adderTreeDrawing_initial_block N L first impl _ (by simp [adderTreeInitial]))
    have hdo : nl.driver .dout 1 = some ((adderTreeLoop L first' beh hw s).2.2.1[0]!,1) :=
      adderTreeDrawing_driver N L first impl
        ⟨(adderTreeLoop L first' beh hw s).2.2.1[0]!,1,.dout,1⟩
        (by simp [adderTreeDrawing,s,first',beh,hw])
    change nl.eval inp (g+ceilLog2 N+2) t .dout 1 = _
    rw [nl.eval_outport inp hpo hdo]
    simpa [s,adderTreeInitial,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hze g t
  · simpa [s,adderTreeInitial] using hzv
  · simpa [s,adderTreeInitial] using hzw

/-- Decoded sum for any successful actual generated netlist. Its arithmetic is
full precision: there is no overflow or requantization in the resulting integer. -/
theorem adderTree_eval_sum (N L : ℕ) (first : Bool) (impl : String) (hN : 0 < N)
    {bp : ℤ} (xs : List (AdderTreeSignal bp)) (hlen : xs.length = N)
    (nl : Netlist AddV) (hg : adderTree (adderTreeParams N L first impl) = .ok nl)
    (inp : ℕ → ℕ → Option TV)
    (hx : ∀ i < N, ∀ t, inp (i+2) t = some ((xs[i]!).value t))
    (f t : ℕ) (hf : ceilLog2 N+2 ≤ f) :
    (nl.eval inp f t .dout 1).map TV.val = some (delayed (ceilLog2 N*L) 0
      (fun t => (xs.map (fun x => (x.value t).val)).sum) t) := by
  rw [adderTree_generate N L first impl hN] at hg
  cases Except.ok.inj hg
  obtain ⟨z,hze,hzv,_⟩ := adderTreeDrawing_eval_data N L first impl hN xs hlen inp hx
  obtain ⟨g,hg⟩ : ∃ g, f = g+ceilLog2 N+2 := ⟨f-(ceilLog2 N+2),by omega⟩
  rw [hg,hze,Option.map_some,hzv]

/-- The actual generated block succeeds and returns one fixed, fitted signed
format at the common binary point, with the exact delayed sum at every cycle. -/
theorem adderTree_correct (N L : ℕ) (first : Bool) (impl : String) (hN : 0 < N)
    {bp : ℤ} (xs : List (AdderTreeSignal bp)) (hlen : xs.length = N)
    (inp : ℕ → ℕ → Option TV)
    (hx : ∀ i < N, ∀ t, inp (i+2) t = some ((xs[i]!).value t)) :
    ∃ nl, adderTree (adderTreeParams N L first impl) = .ok nl ∧
      ∃ z : AdderTreeSignal bp,
        (∀ f t, ceilLog2 N+2 ≤ f → nl.eval inp f t .dout 1 = some (z.value t)) ∧
        (∀ t, (z.value t).val = delayed (ceilLog2 N*L) 0
          (fun t => (xs.map (fun x => (x.value t).val)).sum) t) := by
  obtain ⟨z,hze,hzv,_⟩ := adderTreeDrawing_eval_data N L first impl hN xs hlen inp hx
  refine ⟨adderTreeDrawing N L first impl,adderTree_generate N L first impl hN,z,?_,hzv⟩
  intro f t hf
  obtain ⟨g,rfl⟩ : ∃ g, f = g+ceilLog2 N+2 := ⟨f-(ceilLog2 N+2),by omega⟩
  exact hze g t


/-- Uniform input widths give the exact full-precision output width. Raw output
bits encode the delayed signed sum in `w + ceilLog2 N` bits at the unchanged bp. -/
theorem adderTree_uniform_eval (N L w : ℕ) (first : Bool) (impl : String) (hN : 0 < N)
    {bp : ℤ} (xs : List (AdderTreeSignal bp)) (hlen : xs.length = N)
    (hwidth : ∀ x ∈ xs, x.width = w)
    (nl : Netlist AddV) (hg : adderTree (adderTreeParams N L first impl) = .ok nl)
    (inp : ℕ → ℕ → Option TV)
    (hx : ∀ i < N, ∀ t, inp (i+2) t = some ((xs[i]!).value t))
    (f t : ℕ) (hf : ceilLog2 N+2 ≤ f) :
    nl.eval inp f t .dout 1 = some
      ⟨{w := w+ceilLog2 N,arith := .signed,bp := bp},
        Casper.Fixed.toBits (w+ceilLog2 N) (delayed (ceilLog2 N*L) 0
          (fun t => (xs.map (fun x => (x.value t).val)).sum) t)⟩ := by
  rw [adderTree_generate N L first impl hN] at hg
  cases Except.ok.inj hg
  obtain ⟨z,hze,hzv,hzw⟩ := adderTreeDrawing_eval_data N L first impl hN xs hlen inp hx
  have hfirst : (xs[0]!).width = w := by
    have h0 : 0 < xs.length := by omega
    rw [getElem!_pos xs 0 h0]
    exact hwidth _ (List.getElem_mem h0)
  have hwz := hzw w hfirst (fun x hx => le_of_eq (hwidth x hx))
  obtain ⟨g,hg⟩ : ∃ g, f = g+ceilLog2 N+2 := ⟨f-(ceilLog2 N+2),by omega⟩
  rw [hg,hze]
  congr 1
  change (⟨{w := z.width,arith := .signed,bp := bp},z.bits t⟩ : TV) = _
  rw [AdderTreeSignal.bits_eq_toBits_val,hwz,hzv]

/-- Startup is exactly zero in the final full-precision signed output type. -/
theorem adderTree_uniform_startup (N L w : ℕ) (first : Bool) (impl : String) (hN : 0 < N)
    {bp : ℤ} (xs : List (AdderTreeSignal bp)) (hlen : xs.length = N)
    (hwidth : ∀ x ∈ xs, x.width = w)
    (nl : Netlist AddV) (hg : adderTree (adderTreeParams N L first impl) = .ok nl)
    (inp : ℕ → ℕ → Option TV)
    (hx : ∀ i < N, ∀ t, inp (i+2) t = some ((xs[i]!).value t))
    (f t : ℕ) (hf : ceilLog2 N+2 ≤ f) (ht : t < ceilLog2 N*L) :
    nl.eval inp f t .dout 1 = some ⟨{w := w+ceilLog2 N,arith := .signed,bp := bp},0⟩ := by
  rw [adderTree_uniform_eval N L w first impl hN xs hlen hwidth nl hg inp hx f t hf]
  simp [delayed,show ¬ ceilLog2 N*L ≤ t by omega,Casper.Fixed.toBits]

end Casper.Blocks
