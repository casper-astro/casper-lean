import CasperLean.Fixed.BusMux.Graph

namespace Casper.Fixed.BusMux
open Casper.HW Casper.Blocks
open BusDelay (split dataArgs createArgs)

theorem unique_ids (c : Config) (v : Values) :
    ((draw c v).nodes.map Prod.fst).Nodup := by
  have hd : ((List.range c.n).map Id.din).Nodup :=
    List.Nodup.map (by intro i j he; simpa using he) List.nodup_range
  have he : ((List.range c.n).map Id.expand).Nodup :=
    List.Nodup.map (by intro i j h; simpa using h) List.nodup_range
  have hx : ((List.range (lanes c)).map Id.mux).Nodup :=
    List.Nodup.map (by intro i j h; simpa using h) List.nodup_range
  cases hb : bypass c <;> cases hm : c.misc <;> by_cases hz : c.delay = 0 <;>
    simp [draw,generatedNodes,hb,hm,hz,Function.comp_def,List.nodup_append,hd,he,hx] <;>
    grind

def lookup (g : Graph) (k : Id) := g.nodes.lookup k

theorem found (c : Config) (v : Values) (k : Id) (b : Block)
    (hm : (k,b) ∈ (draw c v).nodes) : lookup (draw c v) k = some b := by
  have hu := unique_ids c v
  unfold lookup
  generalize (draw c v).nodes = ns at *
  induction ns with
  | nil => contradiction
  | cons n ns ih =>
    simp only [List.map_cons, List.nodup_cons] at hu
    rcases List.mem_cons.mp hm with rfl|ht
    · simp
    have ne : k ≠ n.1 := by
      intro he
      exact hu.1 (he ▸ List.mem_map_of_mem (f := Prod.fst) ht)
    simp [List.lookup,beq_eq_false_iff_ne.mpr ne,ih ht hu.2]

theorem data_path (c : Config) (v : Values) (i : Nat) (hi : i < c.n) :
    lookup (draw c v) (.din i) = some (.input (i+2)) ∧
    lookup (draw c v) (.expand i) = some (.expand (dataArgs c.ws (v i))) ∧
    (⟨.din i,1,.expand i,1⟩ : Edge) ∈ (draw c v).wires := by
  refine ⟨found _ _ _ _ ?_,found _ _ _ _ ?_,?_⟩
  all_goals simp [draw,generatedNodes,generatedWires,hi]

theorem selector_path (c : Config) (v : Values) (hm : bypass c = false) :
    lookup (draw c v) .sel = some (.input 1) ∧
    lookup (draw c v) .select = some (.expand (selArgs c)) ∧
    (⟨.sel,1,.select,1⟩ : Edge) ∈ (draw c v).wires := by
  refine ⟨found _ _ _ _ ?_,found _ _ _ _ ?_,?_⟩
  all_goals simp [draw,generatedNodes,generatedWires,hm]

theorem lane_route (c : Config) (v : Values) (hm : bypass c = false)
    (q : Nat) (hq : q < lanes c) :
    lookup (draw c v) (.mux q) = some (.mux (fan c) c.delay) ∧
    (⟨.select,q+1,.mux q,1⟩ : Edge) ∈ (draw c v).wires ∧
    (⟨.mux q,1,.join,q+1⟩ : Edge) ∈ (draw c v).wires ∧
    (BusCreate.drawing (lanes c)).driver
      (if lanes c > 1 then .concat else .busOut) (q+1) = some (.reint (q+1),1) := by
  refine ⟨found _ _ _ _ ?_,?_,?_,(BusCreate.lane_route _ q hq).2.2.2⟩
  · simp [draw,generatedNodes,hm,hq]
  · have he : (⟨.select,q+1,.mux q,1⟩ : Edge) ∈
        (List.range (lanes c)).flatMap (fun j => connections c j) :=
      List.mem_flatMap.mpr ⟨q,List.mem_range.mpr hq,by simp [connections]⟩
    exact List.mem_flatten.mpr ⟨_,by simp [hm],he⟩
  · simp [draw,generatedWires,hm,hq]

def source (n q k : Nat) := if n = 1 then (0,k) else (k,q)

theorem data_route (c : Config) (v : Values) (_h : Legal c) (hm : bypass c = false)
    (q k : Nat) (hq : q < lanes c) (hk : k < fan c) :
    let a := source c.n q k
    a.1 < c.n ∧ a.2 < c.ws.length ∧
      (⟨.expand a.1,a.2+1,.mux q,k+2⟩ : Edge) ∈ (draw c v).wires := by
  have he (x : Edge) (hx : x ∈ connections c q) : x ∈ (draw c v).wires := by
    have hf : x ∈ (List.range (lanes c)).flatMap (fun j => connections c j) :=
      List.mem_flatMap.mpr ⟨q,List.mem_range.mpr hq,hx⟩
    exact List.mem_flatten.mpr ⟨_,by simp [hm],hf⟩
  by_cases hn : c.n = 1
  · rw [(dimensions c).1 hn |>.2] at hq
    rw [(dimensions c).1 hn |>.1] at hk
    obtain rfl : q = 0 := by omega
    simp only [source,hn,↓reduceIte]
    exact ⟨by decide,hk,he _ (by simp [connections,hn,ports,hk])⟩
  · rw [(dimensions c).2 hn |>.2] at hq
    rw [(dimensions c).2 hn |>.1] at hk
    simp only [source,hn,↓reduceIte]
    exact ⟨hk,hq,he _ (by simp [connections,hn,hk])⟩

theorem singleton_path (c : Config) (v : Values) (hb : bypass c = true) :
    let g := draw c v
    lookup g .sel = some (.input 1) ∧ lookup g .term = some .terminator ∧
    (⟨.sel,1,.term,1⟩ : Edge) ∈ g.wires ∧
    Id.select ∉ g.nodes.map Prod.fst ∧ (∀ q, Id.mux q ∉ g.nodes.map Prod.fst) ∧
    (install c v).control = none ∧
    ((⟨.expand 0,1,.join,1⟩ : Edge) ∈ g.wires ↔ c.delay = 0) ∧
    (Id.delay ∈ g.nodes.map Prod.fst ↔ c.delay ≠ 0) ∧
    (c.delay ≠ 0 → lookup g .delay = some (.delay c.delay true) ∧
      (⟨.expand 0,1,.delay,1⟩ : Edge) ∈ g.wires ∧ (⟨.delay,1,.join,1⟩ : Edge) ∈ g.wires) := by
  have hd (hn : c.delay ≠ 0) := found c v .delay (.delay c.delay true)
    (by simp [draw,generatedNodes,hb,hn])
  refine ⟨found _ _ _ _ (by simp [draw,generatedNodes]),found _ _ _ _ (by
    simp [draw,generatedNodes,hb]),?_⟩
  cases hm : c.misc <;> by_cases hz : c.delay = 0 <;>
    simp [draw,generatedNodes,generatedWires,install,hb,hm,hz,Function.comp_def] <;>
    simpa [draw,generatedNodes,generatedWires,hb,hm,hz] using hd hz

end Casper.Fixed.BusMux
