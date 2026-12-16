import CasperLean.Blocks.DelayTreeResolvedPlan
import CasperLean.Blocks.DelayTreeResolvedRegular
import CasperLean.Blocks.DelayTreeResolvedRegularGeometry
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Nodup

/-! Actual constructor specializations, with no assumed result graph. -/
namespace Casper.Blocks.DelayTree.Resolved
open Casper.HW

/-- Absent names append; this is the branch exercised by a duplicate-free
ordinary source drawing, proved from the actual reuse operation. -/
theorem upsertBlocks_absent (n : Node) (p : Prim) (bs : List (Node × Prim))
    (h : n ∉ bs.map Prod.fst) : upsertBlocks n p bs = bs ++ [(n,p)] := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      have hn : b.1 ≠ n := by intro he; exact h (by simp [he])
      have ht : n ∉ bs.map Prod.fst := by intro hm; exact h (by simp [hm])
      simp [upsertBlocks,hn,ih ht]

theorem insertAll_append (nl : Netlist Node) (a b : List (Node × Prim)) :
    insertAll nl (a++b) = insertAll (insertAll nl a) b := by
  simp [insertAll,List.foldl_append]

/-- The actual creation fold creates the requested list on a fresh drawing. -/
theorem insertAll_empty (bs : List (Node × Prim))
    (h : (bs.map Prod.fst).Nodup) :
    insertAll empty bs = ⟨bs,[],nodeName⟩ := by
  induction bs using List.reverseRecOn with
  | nil => rfl
  | append_singleton bs b ih =>
      have hn : (bs.map Prod.fst).Nodup :=
        (List.nodup_append.mp (by simpa using h)).1
      have hb : b.1 ∉ bs.map Prod.fst := by
        intro hm
        have hd := (List.nodup_append.mp (by simpa using h)).2.2
        exact hd _ hm _ (by simp) rfl
      rw [insertAll_append,ih hn]
      simp [insertAll,upsert,upsertBlocks_absent _ _ _ hb]

theorem prim_present_of_mem (nl : Netlist Node) (n : Node) (p : Prim)
    (h : (n,p) ∈ nl.blocks) : (nl.prim n).isSome = true := by
  unfold Netlist.prim
  cases hf : nl.blocks.find? (fun v => v.1 = n) with
  | some v => rfl
  | none =>
      have he := List.find?_eq_none.mp hf (n,p) h
      simp at he

/-- A fresh destination has no driver independently of all source values. -/
theorem driver_none_of_fresh (nl : Netlist Node) (n : Node)
    (h : ∀ w ∈ nl.wires, w.dst ≠ n) : nl.driver n 1 = none := by
  unfold Netlist.driver
  rw [List.find?_eq_none.mpr]
  · rfl
  · intro w hw
    simp [h w hw]

def requestWire (q : Request) : Wire Node := ⟨q.src,1,q.dst,1⟩

/-- A constructive batch admission theorem: finite structural membership,
roles and unique destination names discharge every ordered connection check. -/
theorem runRequests_success (nl : Netlist Node) (qs : List Request)
    (present : ∀ q ∈ qs, (nl.prim q.src).isSome = true ∧ (nl.prim q.dst).isSome = true)
    (roles : ∀ q ∈ qs, isSource q.src = true ∧ isDestination q.dst = true)
    (unique : (qs.map Request.dst).Nodup)
    (fresh : ∀ q ∈ qs, ∀ w ∈ nl.wires, w.dst ≠ q.dst) :
    runRequests nl qs = .ok {nl with wires := nl.wires ++ qs.map requestWire} := by
  induction qs generalizing nl with
  | nil => simp [runRequests]
  | cons q qs ih =>
      have hp := present q (by simp)
      have hr := roles q (by simp)
      have hfree := driver_none_of_fresh nl q.dst (fresh q (by simp))
      have ha : Connectable nl q.src q.dst := ⟨hp.1,hp.2,hr.1,hr.2,hfree⟩
      have hc := (connect_ok_iff nl (appendWire nl q.src q.dst) q.src q.dst).mpr ⟨ha,rfl⟩
      rw [runRequests,hc]
      have hnd := List.nodup_cons.mp unique
      have ht := ih (appendWire nl q.src q.dst)
        (by intro a hm; exact present a (by simp [hm]))
        (by intro a hm; exact roles a (by simp [hm])) hnd.2
        (by
          intro a ha w hw
          simp only [appendWire,List.mem_append,List.mem_singleton] at hw
          rcases hw with hw | rfl
          · exact fresh a (by simp [ha]) w hw
          · intro he
            exact hnd.1 (List.mem_map.mpr ⟨a,ha,he.symm⟩))
      simpa [appendWire,requestWire,List.append_assoc] using ht

theorem drawing_registers_nodup (s : Shape) :
    ((List.range (s.columns+1)).flatMap fun c =>
      (List.range (s.bfac^c)).map (Vertex.reg c)).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro c hc
    exact List.Nodup.map (by intro a b he; simpa using he) List.nodup_range
  · apply (List.nodup_range : (List.range (s.columns+1)).Nodup).imp
    intro c d hcd n hn hd
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hn
    obtain ⟨q,hq,he⟩ := List.mem_map.mp hd
    exact hcd (Vertex.reg.inj he).1.symm

theorem drawing_keys_nodup (s : Shape) (rt : Bool) :
    ((Casper.Blocks.DelayTree.drawing s rt).blocks.map Prod.fst).Nodup := by
  have hr := drawing_registers_nodup s
  have ht : ((List.range s.leaves).map (Casper.Blocks.DelayTree.terminal s)).Nodup :=
    List.Nodup.map (Casper.Blocks.DelayTree.terminal_injective s) List.nodup_range
  have ha : (((List.range (s.columns+1)).flatMap fun c =>
      (List.range (s.bfac^c)).map (Vertex.reg c)) ++
      (List.range s.leaves).map (Casper.Blocks.DelayTree.terminal s)).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hr,ht,?_⟩
    intro a ha b hb
    obtain ⟨c,hc,ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
    by_cases hf : q < s.fanout <;> simp [Casper.Blocks.DelayTree.terminal,hf]
  simp only [Casper.Blocks.DelayTree.drawing,List.map_append,List.map_flatMap,
    List.map_map,Function.comp_def,List.map_cons,
    List.cons_append,List.nil_append]
  apply List.nodup_cons.mpr
  refine ⟨?_,ha⟩
  intro hm
  simp only [List.mem_append,List.mem_flatMap,List.mem_map] at hm
  rcases hm with ⟨c,hc,r,hr,he⟩ | ⟨r,hr,he⟩
  · cases he
  · by_cases hf : r < s.fanout <;> simp [Casper.Blocks.DelayTree.terminal,hf] at he

theorem drawing_destinations_nodup (s : Shape) (rt : Bool) :
    ((Casper.Blocks.DelayTree.drawing s rt).wires.map Wire.dst).Nodup := by
  have hn : (.input :: (Casper.Blocks.DelayTree.drawing s rt).wires.map Wire.dst).Nodup := by
    simpa [Casper.Blocks.DelayTree.drawing,List.map_flatMap,List.map_map,Function.comp_def]
      using drawing_keys_nodup s rt
  exact (List.nodup_cons.mp hn).2

theorem regularDrawing_keys_nodup (s : Shape) (rt : Bool) :
    ((regularDrawing s rt).blocks.map Prod.fst).Nodup := by
  simpa [regularDrawing,transcribe,List.map_map,Function.comp_def]
    using List.Nodup.map embedVertex_injective (drawing_keys_nodup s rt)

theorem regularDrawing_destinations_nodup (s : Shape) (rt : Bool) :
    ((regularDrawing s rt).wires.map Wire.dst).Nodup := by
  simpa [regularDrawing,transcribe,List.map_map,Function.comp_def]
    using List.Nodup.map embedVertex_injective (drawing_destinations_nodup s rt)

theorem regularDrawing_wire_admission (s : Shape) (rt : Bool) (hs : s.Valid)
    (w : Wire Node) (hw : w ∈ (regularDrawing s rt).wires) :
    ((regularDrawing s rt).prim w.src).isSome = true ∧
      ((regularDrawing s rt).prim w.dst).isSome = true ∧
      isSource w.src = true ∧ isDestination w.dst = true := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
  obtain ⟨p,hp⟩ := Casper.Blocks.DelayTree.wire_source_exists s rt hs v hv
  obtain ⟨q,hq⟩ := Casper.Blocks.DelayTree.wire_destination_exists s rt v hv
  refine ⟨prim_present_of_mem _ _ p (List.mem_map.mpr ⟨(v.src,p),hp,rfl⟩),
    prim_present_of_mem _ _ q (List.mem_map.mpr ⟨(v.dst,q),hq,rfl⟩),?_,?_⟩
  · exact (regularDrawing_wellFormed s rt).wires _
      (List.mem_map.mpr ⟨v,hv,rfl⟩) |>.2.2
  · rcases (Casper.Blocks.DelayTree.wires_mem s rt v).mp hv with
      ⟨c,hc,r,hr,rfl⟩ | ⟨r,hr,rfl⟩
    · rfl
    · by_cases hf : r < s.fanout <;>
        simp [Casper.Blocks.DelayTree.terminal,embedVertex,isDestination,hf]

/-- An actual constructor result derived solely from finite source-created
lists, name uniqueness, endpoint roles, and the separately checked cleanup.
There is no assumption about evaluated output values or a semantic refinement. -/
theorem construct_success_of_graph (p : Plan) (nl : Netlist Node)
    (hc : creations p = nl.blocks)
    (hw : (requests p).map requestWire = nl.wires)
    (hn : (nl.blocks.map Prod.fst).Nodup)
    (hd : (nl.wires.map Wire.dst).Nodup)
    (ha : ∀ w ∈ nl.wires,
      (nl.prim w.src).isSome = true ∧ (nl.prim w.dst).isSome = true ∧
        isSource w.src = true ∧ isDestination w.dst = true)
    (hname : nl.name = nodeName)
    (horder : p.cleanupOrder = none)
    (hclean : nl.clean = nl) :
    construct empty p = .constructed nl := by
  let prepared : Netlist Node := ⟨nl.blocks,[],nodeName⟩
  have hi : insertAll (clearLines empty) (creations p) = prepared := by
    rw [hc]
    exact insertAll_empty _ hn
  have he : ∀ q ∈ requests p, requestWire q ∈ nl.wires := by
    intro q hq
    rw [← hw]
    exact List.mem_map.mpr ⟨q,hq,rfl⟩
  have hdest : ((requests p).map Request.dst).Nodup := by
    have hm := congrArg (List.map Wire.dst) hw
    simp only [List.map_map,Function.comp_def,requestWire] at hm
    rw [hm]
    exact hd
  have hr := runRequests_success prepared (requests p)
    (by
      intro q hq
      have h := ha (requestWire q) (he q hq)
      exact ⟨h.1,h.2.1⟩)
    (by
      intro q hq
      have h := ha (requestWire q) (he q hq)
      exact h.2.2)
    hdest (by simp [prepared])
  have hg : ({ prepared with wires := prepared.wires ++ (requests p).map requestWire } :
      Netlist Node) = nl := by
    simp only [prepared,List.nil_append,hw]
    cases nl
    simp_all
  rw [hg] at hr
  simp only [construct,hi,hr]
  simp [finish,cleanup,horder,hclean]

def leafNode (r : ℕ) : Node := .reg "2" (Nat.repr (r+1))
def publicNode (r : ℕ) : Node := .output (Nat.repr (r+1))
def rootNode : Node := .reg "1" "1"

/-- The source-valid equal-parameter class f=b: one root and b leaf registers. -/
def oneStagePlan (b : ℕ) : Plan :=
  { columns := [⟨"1",["1"]⟩,⟨"2",(List.range b).map fun r => Nat.repr (r+1)⟩]
    groups := b
    destination := fun _ _ group => Nat.repr group
    finalColumn := "2"
    terminals := (List.range b).map fun r => ⟨Nat.repr (r+1),true,r+1⟩ }

def oneStageBlocks (b : ℕ) : List (Node × Prim) :=
  [(.input,.inport 1),(rootNode,.delay 1 true)] ++
    (List.range b).map (fun r => (leafNode r,.delay 1 true)) ++
    (List.range b).map (fun r => (publicNode r,.outport (r+1)))

def oneStageEdges (b : ℕ) : List (Node × Node) :=
  [(.input,rootNode)] ++
    (List.range b).map (fun r => (rootNode,leafNode r)) ++
    (List.range b).map (fun r => (leafNode r,publicNode r))

theorem oneStage_creations (b : ℕ) : creations (oneStagePlan b) = oneStageBlocks b := by
  simp [creations,oneStagePlan,oneStageBlocks,rootNode,leafNode,publicNode,
    terminalNode,terminalPrim,List.map_map,Function.comp_def]

theorem tagRequests_endpoints (phase : SourcePhase) (es : List (Node × Node)) :
    (tagRequests phase es).map (fun q => (q.src,q.dst)) = es := by
  simp [tagRequests,List.map_map,Function.comp_def]

theorem oneStage_requests (b : ℕ) :
    (requests (oneStagePlan b)).map (fun q => (q.src,q.dst)) = oneStageEdges b := by
  simp [requests,oneStagePlan,branchEdges,oneStageEdges,rootNode,leafNode,publicNode,
    terminalNode,tagRequests_endpoints,List.map_map]

theorem oneStage_keys_nodup (b : ℕ) : ((oneStageBlocks b).map Prod.fst).Nodup := by
  have hl : ((List.range b).map leafNode).Nodup :=
    List.Nodup.map (by intro a c h; simpa [leafNode] using h) List.nodup_range
  have hp : ((List.range b).map publicNode).Nodup :=
    List.Nodup.map (by intro a c h; simpa [publicNode] using h) List.nodup_range
  have ht : (((List.range b).map leafNode) ++ ((List.range b).map publicNode)).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hl,hp,?_⟩
    intro a ha c hc
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
    simp [leafNode,publicNode]
  simp only [oneStageBlocks,List.map_append,List.map_map,Function.comp_def,
    List.map_cons,List.cons_append,List.nil_append]
  apply List.nodup_cons.mpr
  refine ⟨by simp [rootNode,leafNode,publicNode],?_⟩
  exact List.nodup_cons.mpr ⟨by simp [rootNode,leafNode,publicNode],ht⟩

theorem oneStage_destinations_nodup (b : ℕ) :
    ((oneStageEdges b).map Prod.snd).Nodup := by
  have h : (.input :: (oneStageEdges b).map Prod.snd).Nodup := by
    simpa [oneStageBlocks,oneStageEdges,List.map_map,Function.comp_def]
      using oneStage_keys_nodup b
  exact (List.nodup_cons.mp h).2

theorem oneStage_endpoints (b : ℕ) (src dst : Node)
    (h : (src,dst) ∈ oneStageEdges b) :
    (∃ p, (src,p) ∈ oneStageBlocks b) ∧ (∃ p, (dst,p) ∈ oneStageBlocks b) := by
  simp only [oneStageEdges,List.mem_append,List.mem_singleton,List.mem_map] at h
  rcases h with (h | ⟨r,hr,h⟩) | ⟨r,hr,h⟩
  · cases h
    exact ⟨⟨.inport 1,by simp [oneStageBlocks]⟩,
      ⟨.delay 1 true,by simp [oneStageBlocks]⟩⟩
  · cases h
    exact ⟨⟨.delay 1 true,by simp [oneStageBlocks]⟩,
      ⟨.delay 1 true,by simp [oneStageBlocks,leafNode,rootNode,List.mem_range.mp hr]⟩⟩
  · cases h
    exact ⟨⟨.delay 1 true,by simp [oneStageBlocks,leafNode,rootNode,List.mem_range.mp hr]⟩,
      ⟨.outport (r+1),by simp [oneStageBlocks,List.mem_range.mp hr]⟩⟩

theorem oneStage_roles (b : ℕ) (src dst : Node)
    (h : (src,dst) ∈ oneStageEdges b) : isSource src = true ∧ isDestination dst = true := by
  simp only [oneStageEdges,List.mem_append,List.mem_singleton,List.mem_map] at h
  rcases h with (h | ⟨r,hr,h⟩) | ⟨r,hr,h⟩ <;> cases h <;> exact ⟨rfl,rfl⟩

def oneStageDrawing (b : ℕ) : Netlist Node :=
  ⟨oneStageBlocks b,(oneStageEdges b).map (fun e => ⟨e.1,1,e.2,1⟩),nodeName⟩

theorem oneStage_runRequests (b : ℕ) :
    runRequests ⟨oneStageBlocks b,[],nodeName⟩ (requests (oneStagePlan b)) =
      .ok (oneStageDrawing b) := by
  have he : ∀ q ∈ requests (oneStagePlan b), (q.src,q.dst) ∈ oneStageEdges b := by
    intro q hq
    rw [← oneStage_requests]
    exact List.mem_map.mpr ⟨q,hq,rfl⟩
  have hn : ((requests (oneStagePlan b)).map Request.dst).Nodup := by
    have hm := congrArg (List.map Prod.snd) (oneStage_requests b)
    simp only [List.map_map,Function.comp_def] at hm
    rw [hm]
    exact oneStage_destinations_nodup b
  have hw := congrArg (List.map (fun e : Node × Node => (⟨e.1,1,e.2,1⟩ : Wire Node)))
    (oneStage_requests b)
  simp only [List.map_map,Function.comp_def] at hw
  change (requests (oneStagePlan b)).map requestWire = _ at hw
  have h := runRequests_success (⟨oneStageBlocks b,[],nodeName⟩ : Netlist Node)
    (requests (oneStagePlan b))
    (by
      intro q hq
      obtain ⟨⟨p,hp⟩,⟨d,hd⟩⟩ := oneStage_endpoints b q.src q.dst (he q hq)
      exact ⟨prim_present_of_mem _ _ _ hp,prim_present_of_mem _ _ _ hd⟩)
    (fun q hq => oneStage_roles b q.src q.dst (he q hq)) hn
    (by simp)
  rw [hw] at h
  simpa [oneStageDrawing] using h

theorem oneStageDrawing_eq_regular (b : ℕ) :
    oneStageDrawing b = regularDrawing ⟨b,b,1⟩ true := by
  have hrepr1 : Nat.repr 1 = "1" := by decide
  have hrepr2 : Nat.repr 2 = "2" := by decide
  have htb : (List.range b).map (fun r =>
      (embedVertex (Casper.Blocks.DelayTree.terminal ⟨b,b,1⟩ r),
        Casper.Blocks.DelayTree.terminalPrim ⟨b,b,1⟩ r)) =
      (List.range b).map (fun r => (publicNode r,Prim.outport (r+1))) := by
    apply List.map_congr_left
    intro r hr
    simp [Casper.Blocks.DelayTree.terminal,Casper.Blocks.DelayTree.terminalPrim,
      embedVertex,publicNode,List.mem_range.mp hr]
  have hreg : (List.range b).map (fun r =>
      (⟨embedVertex (Casper.Blocks.DelayTree.parent ⟨b,b,1⟩ 1 r),1,
        embedVertex (.reg 1 r),1⟩ : Wire Node)) =
      (List.range b).map (fun r => (⟨rootNode,1,leafNode r,1⟩ : Wire Node)) := by
    apply List.map_congr_left
    intro r hr
    simp [Casper.Blocks.DelayTree.parent,embedVertex,rootNode,leafNode,
      Nat.div_eq_of_lt (List.mem_range.mp hr),hrepr1,hrepr2]
  have htw : (List.range b).map (fun r =>
      (⟨embedVertex (.reg 1 r),1,
        embedVertex (Casper.Blocks.DelayTree.terminal ⟨b,b,1⟩ r),1⟩ : Wire Node)) =
      (List.range b).map (fun r => (⟨leafNode r,1,publicNode r,1⟩ : Wire Node)) := by
    apply List.map_congr_left
    intro r hr
    simp [Casper.Blocks.DelayTree.terminal,embedVertex,leafNode,publicNode,List.mem_range.mp hr,hrepr2]
  simp only [oneStageDrawing,regularDrawing,transcribe,Casper.Blocks.DelayTree.drawing,
    Shape.leaves,show List.range (1+1) = [0,1] from rfl,
    List.flatMap_cons,List.flatMap_nil,List.map_append,List.map_map,Function.comp_def,
    Nat.pow_zero,Nat.pow_one,show List.range 1 = [0] from rfl,
    List.map_cons,List.map_nil,List.nil_append,List.append_nil,
    List.cons_append,htb,hreg,htw]
  simp [oneStageBlocks,oneStageEdges,List.map_map,Function.comp_def,
    Casper.Blocks.DelayTree.parent,embedVertex,rootNode,leafNode,publicNode,hrepr1,hrepr2]

/-- Parameterized actual successful construction, including all connection
checks and the single cleanup pass. No result-graph premise is assumed. -/
theorem oneStage_construct (b : ℕ) :
    construct empty (oneStagePlan b) = .constructed (regularDrawing ⟨b,b,1⟩ true) := by
  have hi : insertAll (clearLines empty) (creations (oneStagePlan b)) =
      (⟨oneStageBlocks b,[],nodeName⟩ : Netlist Node) := by
    rw [oneStage_creations]
    exact insertAll_empty _ (oneStage_keys_nodup b)
  simp only [construct,hi,oneStage_runRequests]
  rw [oneStageDrawing_eq_regular]
  simp [finish,cleanup,oneStagePlan,regularDrawing_clean]

/-- Every natural equal-parameter class `fanout=bfac≥2` passes the actual early
checks and constructs the ordinary source graph with its productive ports. -/
theorem oneStage_initialize (b : ℕ) (hb : 2 ≤ b) :
    initializeResolved false ⟨(b:ℚ),(b:ℚ)⟩ empty (oneStagePlan b) =
      .constructed (regularDrawing ⟨b,b,1⟩ true) := by
  have h1 : ¬ (b:ℚ) < 1 := by exact_mod_cast (show ¬ b < 1 by omega)
  have h2 : ¬ (b:ℚ) < 2 := by exact_mod_cast (show ¬ b < 2 by omega)
  simp [initializeResolved,h1,h2,oneStage_construct]

/-- Every ordinary complete tree is produced by the actual source-resolved
creation, ordered connection, and cleanup program from an empty drawing. -/
theorem regular_construct (s : Shape) (hs : s.Valid) :
    construct empty (regularPlan s) = .constructed (regularDrawing s true) := by
  apply construct_success_of_graph (regularPlan s) (regularDrawing s true)
  · exact regularPlan_creations s
  · change (requests (regularPlan s)).map
      (fun q => (⟨q.src,1,q.dst,1⟩ : Wire Node)) = _
    exact regularPlan_requests_wires s (by have := hs.1; omega)
  · exact regularDrawing_keys_nodup s true
  · exact regularDrawing_destinations_nodup s true
  · exact regularDrawing_wire_admission s true hs
  · rfl
  · rfl
  · exact regularDrawing_clean s true

/-- The exact-profile resolver's every successful class, including fractional
fanout and the nonintegral single-column class, has a proved specialization of
the general resolved initializer. All constructor checks are discharged. -/
theorem regular_initialize (p : Params) (s : Shape)
    (h : Casper.Blocks.DelayTree.resolve p = .ok s) :
    initializeResolved false p empty (regularPlan s) =
      .constructed (regularDrawing s true) := by
  have hf : ¬ p.fanout < 1 := by
    intro hf
    simp [Casper.Blocks.DelayTree.resolve,hf] at h
  have hb : ¬ p.bfac < 2 := by
    intro hb
    simp [Casper.Blocks.DelayTree.resolve,hf,hb] at h
  have hbf : ¬ p.fanout < p.bfac := by
    intro hbf
    simp [Casper.Blocks.DelayTree.resolve,hf,hb,hbf] at h
  simp [initializeResolved,hf,hb,hbf,
    regular_construct s (Casper.Blocks.DelayTree.resolve_valid h)]

end Casper.Blocks.DelayTree.Resolved
