import CasperLean.Fixed.BusScale.Contract

namespace Casper.Fixed.BusScale
open Casper.HW
open BusExpand (Class Scalar Lane Word)

/-- Integer count arithmetic here is on MATLAB length results, not on the
class of the descriptor. Both legal divisors give exact double quotients. -/
theorem count_arithmetic (n k : Nat) (cx : Bool) (hn : 0 < n) (hk : fits n k)
    (h : (if cx then 2*n else n) < BusExpand.maxBits) :
    0 < k ∧ k * (n / k) = n ∧ double n = n ∧ double k = k ∧
    double (Int.ofNat (n / k)) = Int.ofNat (n / k) ∧
    double (Int.ofNat (if cx then 2*n else n)) = Int.ofNat (if cx then 2*n else n) := by
  have hle : n ≤ 2^53 := by unfold BusExpand.maxBits at h; split at h <;> omega
  have hk' : 0 < k ∧ k ≤ n ∧ k * (n / k) = n := by
    rcases hk with rfl|rfl <;> simp [hn]
    omega
  refine ⟨hk'.1,hk'.2.2,exact_cast _ (by simpa using hle),
    exact_cast _ (by simpa using hk'.2.1.trans hle),?_,?_⟩
  · exact exact_cast _ ((Nat.div_le_self n k).trans hle)
  · exact exact_cast _ (Nat.le_of_lt h)

/-- Raw argument observations, before any lookup of the drawing key.
The type and factor arrays need not share an orientation with the widths. -/
theorem raw_vectors (a : Args) (cw cb ct cf : Class) (dw db dt df : Bool)
    (ws bs : List Int) (ts fs : List Scalar) (n : Nat)
    (w : get a "n_bits_in" = vector cw dw (ws.map Scalar.int))
    (b : get a "bin_pt_in" = vector cb db (bs.map Scalar.int))
    (t : get a "type_in" = vector ct dt ts)
    (f : get a "scale_factor" = vector cf df fs)
    (pos : ws ≠ []) (size : max (max ws.length bs.length) (max ts.length fs.length) = n)
    (hw : ∀ z ∈ ws, 0 < z) (ht : ∀ x ∈ ts, x = .int 0 ∨ x = .int 1 ∨ x = .int 2)
    (shape : fits n ws.length ∧ fits n bs.length ∧ fits n ts.length ∧ fits n fs.length) :
    let cx := on (get a "cmplx")
    resolve a = some (some ⟨physical cx (repeatTo n (ws.map double)),
      physical cx (repeatTo n (bs.map double)),physical cx (repeatTo n ts),
      cf,physical cx (repeatTo n fs),on (get a "misc")⟩) := by
  have hn : empty (vector cw dw (ws.map Scalar.int)) = false := by
    cases dw <;> simp [empty, vector, pos]
  simp only [resolve,w,b,t,f,hn,Bool.false_eq_true,↓reduceIte,
    vector_contract _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ size hw
      (fun x hx => (allowed_exact x).mpr (ht x hx)) shape, Option.map_some]

/-- The split child produces a real port event at every requested index.
The actual routed value at that event has the same kind and a shifted point. -/
theorem internal (c : Config) (v : BusExpand.Value) (hc : Legal c)
    (pre post : List Lane) (l : Lane) (eq : c.lanes = pre ++ l::post)
    (x : Word) (hw : BusExpand.total c.lanes ≤ x.width) :
    let i := pre.length
    let bits := x.bits / 2^(x.width-BusExpand.total pre-l.width) % 2^l.width
    let ev : BusExpand.Event := (.model (i+1),some ⟨l.width,bits,l.bp,l.kind⟩)
    ev ∈ BusExpand.cycle (install c v).split (some x) ∧
    route (install c v).parent ev = some
      ⟨⟨l.width,if l.kind = .signed then .signed else .unsigned,
        l.bp - c.factors.getD i 0,decide (l.kind = .boolean)⟩,bits⟩ := by
  have hx := List.mem_of_getElem? ((no_missing_ports c hc).2 pre post l eq)
  have fit : BusExpand.total pre + l.width ≤ x.width := by
    rw [eq,BusExpand.total_append,BusExpand.total_cons] at hw
    omega
  dsimp only
  constructor
  · change _ ∈ BusExpand.cycle (BusExpand.draw (splitConfig c)) _
    rw [BusExpand.cycle_exact _ hc.2.2.1]
    apply List.mem_flatMap.mpr
    refine ⟨_,hx,?_⟩
    simp [BusExpand.emit,BusExpand.field,fit,splitConfig,BusExpand.Switches.model]
  · simp only [install,routed _ _ hc _ _ (show pre.length < c.lanes.length by rw [eq]; simp)]
    rfl

/-- A successful redraw immediately followed by the same evaluated call.
If the first redraw was coherent, the second call retains the actual graph
and its child instances without consulting either child key again. -/
theorem hot_delivery (e : Context) (old : State) (a : Args) (r : Prior)
    (p : Plan) (c : Config) (hv : validated e "bus_scale" a = some (some p))
    (hm : hit e.hash old.cache a = false) (ok : e.interrupted = false)
    (hc : elaborate p = some c) (coherent : Coherent e old.children c) (lib : e.lib = false) :
    let first := (init e old "bus_scale" a r).after
    let second := init e first "bus_scale" a r
    second.status = .reused ∧ second.after = first ∧
    ∃ g, loaded second.after = some g ∧ Contract c (inherited old.children) g := by
  have he : init e old "bus_scale" a r = rebuild e old a c := by
    rw [redraw _ _ _ _ _ _ _ hv hm ok hc]
    rfl
  obtain ⟨_,g,hg,contract⟩ := delivery e old _ _ r _ _ hv hm ok hc coherent
  rw [he] at hg ⊢
  dsimp only
  rw [repeat_call _ _ _ _ _ _ _ hv lib]
  exact ⟨rfl,rfl,_,hg,contract⟩

theorem stale_retained (e : Context) (c : Config) (v : BusExpand.Value)
    (s : BusExpand.State) (k : BusCreate.Cache) (g : Netlist Casper.Blocks.BC)
    (hs : BusExpand.sameExact e.eh s.cache (expandArgs (describe c) v) = true)
    (hj : BusCreate.sameState e.ch k (createArgs c.lanes.length) = true) :
    let p : Prior := ⟨some (v,s),some (k,g)⟩
    update e p c = p := by
  simp [update,splitHit,joinHit,hs,hj]

end Casper.Fixed.BusScale
