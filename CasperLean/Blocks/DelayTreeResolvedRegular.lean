import CasperLean.Blocks.DelayTreeResolvedSemantics
import Std.Data.String.ToNat

/-!
# Ordinary exact trees are an actual-graph specialization of the resolved model

The embedding preserves every primitive, port, wire and recursive evaluation,
not just an independently chosen recurrence.
-/
namespace Casper.Blocks.DelayTree.Resolved
open Casper.HW

/-- Source one-based decimal names for the ordinary exact profile. -/
def embedVertex : Vertex → Node
  | .input => .input
  | .reg c r => .reg (Nat.repr (c+1)) (Nat.repr (r+1))
  | .output r => .output (Nat.repr (r+1))
  | .terminator r => .terminator (Nat.repr (r+1))

theorem embedVertex_injective : Function.Injective embedVertex := by
  intro a b h
  cases a <;> cases b <;> simp_all [embedVertex]

@[simp] theorem embedVertex_eq_iff (a b : Vertex) : embedVertex a = embedVertex b ↔ a=b :=
  embedVertex_injective.eq_iff

/-- Literal relabeling of the already generated block and wire lists. -/
def transcribe (nl : Netlist Vertex) : Netlist Node :=
  { blocks := nl.blocks.map fun (n,p) => (embedVertex n,p)
    wires := nl.wires.map fun w => ⟨embedVertex w.src,w.sp,embedVertex w.dst,w.dp⟩
    name := nodeName }

@[simp] theorem transcribe_prim (nl : Netlist Vertex) (n : Vertex) :
    (transcribe nl).prim (embedVertex n) = nl.prim n := by
  simp [transcribe,Netlist.prim,List.find?_map,Function.comp_def,Option.map_map]

@[simp] theorem transcribe_driver (nl : Netlist Vertex) (n : Vertex) (port : ℕ) :
    (transcribe nl).driver (embedVertex n) port =
      (nl.driver n port).map fun (source,p) => (embedVertex source,p) := by
  simp [transcribe,Netlist.driver,List.find?_map,Function.comp_def,Option.map_map]

/-- Direct recursive-interpreter equivalence for any original netlist, every
fuel, every clock, every input history and output port. -/
theorem transcribe_eval (nl : Netlist Vertex) (inp : ℕ → ℕ → Option TV)
    (fuel t : ℕ) (n : Vertex) (port : ℕ) :
    (transcribe nl).eval inp fuel t (embedVertex n) port = nl.eval inp fuel t n port := by
  induction fuel generalizing t n port with
  | zero => rfl
  | succ fuel ih =>
      simp only [Netlist.eval,transcribe_prim,transcribe_driver]
      cases hp : nl.prim n
      · rfl
      · rename_i p
        cases p <;> simp [ih,Option.bind_map]

/-- The ordinary exact drawing, now in the resolved-name graph domain. -/
def regularDrawing (s : Shape) (rt : Bool) : Netlist Node :=
  transcribe (Casper.Blocks.DelayTree.drawing s rt)

theorem regularDrawing_wellFormed (s : Shape) (rt : Bool) :
    WellFormed (regularDrawing s rt) := by
  constructor
  · intro n p hm
    obtain ⟨⟨v,q⟩,hv,he⟩ := List.mem_map.mp hm
    cases he
    rcases (Casper.Blocks.DelayTree.blocks_mem s rt _).mp hv with
      h | ⟨c,hc,r,hr,h⟩ | ⟨r,hr,h⟩
    · cases h; rfl
    · cases h; exact ⟨rt,rfl⟩
    · cases h
      by_cases hf : r < s.fanout <;>
        simp [Casper.Blocks.DelayTree.terminal,Casper.Blocks.DelayTree.terminalPrim,
          embedVertex,Fits,hf]
  · intro w hw
    obtain ⟨v,hv,he⟩ := List.mem_map.mp hw
    cases he
    have hp := Casper.Blocks.DelayTree.wire_ports s rt v hv
    refine ⟨hp.1,hp.2,?_⟩
    rcases (Casper.Blocks.DelayTree.wires_mem s rt v).mp hv with
      ⟨c,hc,r,hr,rfl⟩ | ⟨r,hr,rfl⟩
    · cases c <;> simp [Casper.Blocks.DelayTree.parent,embedVertex,isSource]
    · rfl

/-- The actual ordered cleanup pass keeps every ordinary generated node. -/
theorem regularDrawing_clean (s : Shape) (rt : Bool) :
    (regularDrawing s rt).clean = regularDrawing s rt := by
  apply Netlist.clean_eq_self
  · intro n p hn j hj
    obtain ⟨⟨v,q⟩,hv,he⟩ := List.mem_map.mp hn
    cases he
    rcases (Casper.Blocks.DelayTree.blocks_mem s rt _).mp hv with
      h | ⟨c,hc,r,hr,h⟩ | ⟨r,hr,h⟩
    · cases h; simp [Prim.arity] at hj
    · cases h
      have hj0 : j = 0 := by simpa [Prim.arity] using hj
      subst j
      simp [regularDrawing,transcribe_driver,Casper.Blocks.DelayTree.driver_reg s rt c r hc hr]
    · cases h
      have hj0 : j = 0 := by
        by_cases hf : r < s.fanout <;>
          simpa [Casper.Blocks.DelayTree.terminalPrim,hf,Prim.arity] using hj
      subst j
      simp [regularDrawing,transcribe_driver,Casper.Blocks.DelayTree.driver_terminal s rt r hr]
  · intro n p hn
    obtain ⟨⟨v,q⟩,hv,he⟩ := List.mem_map.mp hn
    cases he
    have hc : ∃ w ∈ (Casper.Blocks.DelayTree.drawing s rt).wires,
        w.src = v ∨ w.dst = v := by
      rcases (Casper.Blocks.DelayTree.blocks_mem s rt _).mp hv with
        h | ⟨c,hc,r,hr,h⟩ | ⟨r,hr,h⟩
      · cases h
        refine ⟨⟨.input,1,.reg 0 0,1⟩,?_,Or.inl rfl⟩
        exact (Casper.Blocks.DelayTree.wires_mem s rt _).mpr
          (Or.inl ⟨0,by omega,0,by simp,by simp [Casper.Blocks.DelayTree.parent]⟩)
      · cases h
        exact ⟨_,(Casper.Blocks.DelayTree.wires_mem s rt _).mpr
          (Or.inl ⟨c,hc,r,hr,rfl⟩),Or.inr rfl⟩
      · cases h
        exact ⟨_,(Casper.Blocks.DelayTree.wires_mem s rt _).mpr
          (Or.inr ⟨r,hr,rfl⟩),Or.inr rfl⟩
    obtain ⟨w,hw,he⟩ := hc
    refine ⟨⟨embedVertex w.src,w.sp,embedVertex w.dst,w.dp⟩,
      List.mem_map.mpr ⟨w,hw,rfl⟩,?_⟩
    rcases he with he | he
    · exact Or.inl (congrArg embedVertex he)
    · exact Or.inr (congrArg embedVertex he)

/-- The old generated graph and its resolved-name transcription agree in the
actual interpreter at every fuel, without an implementation/specification premise. -/
theorem regularDrawing_eval (s : Shape) (rt : Bool)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) (n : Vertex) (port : ℕ) :
    (regularDrawing s rt).eval inp fuel t (embedVertex n) port =
      (Casper.Blocks.DelayTree.drawing s rt).eval inp fuel t n port :=
  transcribe_eval _ inp fuel t n port

theorem regular_input_rootPath (s : Shape) (rt : Bool) :
    RootPath (regularDrawing s rt) .input 0 := by
  apply RootPath.input
  change (regularDrawing s rt).prim (embedVertex .input) = _
  rw [regularDrawing,transcribe_prim,Casper.Blocks.DelayTree.prim_input]

theorem regular_reg_rootPath (s : Shape) (rt : Bool) (hb : 0 < s.bfac)
    (c r : ℕ) (hc : c ≤ s.columns) (hr : r < s.bfac^c) :
    RootPath (regularDrawing s rt) (embedVertex (.reg c r)) (c+1) := by
  induction c generalizing r with
  | zero =>
      have hr0 : r = 0 := by simpa using hr
      subst r
      apply RootPath.reg (parent := .input) (rt := rt)
      · change (regularDrawing s rt).prim (embedVertex (.reg 0 0)) = _
        rw [regularDrawing,transcribe_prim]
        exact Casper.Blocks.DelayTree.prim_reg s rt 0 0 hc (by simp)
      · change (regularDrawing s rt).driver (embedVertex (.reg 0 0)) 1 = _
        rw [regularDrawing,transcribe_driver,
          Casper.Blocks.DelayTree.driver_reg s rt 0 0 hc (by simp)]
        simp [Casper.Blocks.DelayTree.parent,embedVertex]
      · rfl
      · exact regular_input_rootPath s rt
  | succ c ih =>
      have hp := Casper.Blocks.DelayTree.parent_valid s hb c r hr
      apply RootPath.reg (parent := embedVertex (.reg c (r/s.bfac))) (rt := rt)
      · change (regularDrawing s rt).prim (embedVertex (.reg (c+1) r)) = _
        rw [regularDrawing,transcribe_prim]
        exact Casper.Blocks.DelayTree.prim_reg s rt (c+1) r hc hr
      · change (regularDrawing s rt).driver (embedVertex (.reg (c+1) r)) 1 = _
        rw [regularDrawing,transcribe_driver,
          Casper.Blocks.DelayTree.driver_reg s rt (c+1) r hc hr]
        simp [Casper.Blocks.DelayTree.parent]
      · rfl
      · exact ih (r/s.bfac) (by omega) hp

theorem regular_output_rootPath (s : Shape) (rt : Bool) (hs : s.Valid)
    (r : ℕ) (hr : r < s.fanout) :
    RootPath (regularDrawing s rt) (embedVertex (.output r)) (s.columns+2) := by
  apply RootPath.output (parent := embedVertex (.reg s.columns r)) (port := r+1)
  · change (regularDrawing s rt).prim (embedVertex (.output r)) = _
    rw [regularDrawing,transcribe_prim]
    exact Casper.Blocks.DelayTree.prim_output s rt r hr hs.2.2.2
  · change (regularDrawing s rt).driver (embedVertex (.output r)) 1 = _
    rw [regularDrawing,transcribe_driver,
      Casper.Blocks.DelayTree.driver_output s rt r hr hs.2.2.2]
    rfl
  · rfl
  · exact regular_reg_rootPath s rt (by have := hs.1; omega) s.columns r le_rfl
      (Nat.lt_of_lt_of_le hr hs.2.2.2)

theorem regular_reg_origin (s : Shape) (rt : Bool) (hs : s.Valid)
    (c r : ℕ) (hc : c ≤ s.columns) (hr : r < s.bfac^c) :
    origin (regularDrawing s rt) (embedVertex (.reg c r)) = some (c+1) := by
  apply (origin_some_iff _ _ _).mpr
  exact ⟨c+1,regular_reg_rootPath s rt (by have := hs.1; omega) c r hc hr,rfl⟩

theorem regular_output_origin (s : Shape) (rt : Bool) (hs : s.Valid)
    (r : ℕ) (hr : r < s.fanout) :
    origin (regularDrawing s rt) (embedVertex (.output r)) = some s.latency := by
  apply (origin_some_iff _ _ _).mpr
  refine ⟨s.columns+2,regular_output_rootPath s rt hs r hr,?_⟩
  simp [delayOf,embedVertex,isSource,Shape.latency]

/-- Every successful ordinary exact configuration is covered by the new model's
generic actual-evaluator contract after literal graph transcription. -/
theorem regular_resolved_contract (p : Params) (s : Shape)
    (h : Casper.Blocks.DelayTree.resolve p = .ok s) (rt : Bool) :
    WellFormed (regularDrawing s rt) ∧
      (∀ r < s.fanout, origin (regularDrawing s rt) (embedVertex (.output r)) = some s.latency) ∧
      ∀ x T, execute (regularDrawing s rt) x T = contract (regularDrawing s rt) x T := by
  exact ⟨regularDrawing_wellFormed s rt,
    fun r hr => regular_output_origin s rt (Casper.Blocks.DelayTree.resolve_valid h) r hr,
    fun x T => execute_contract _ (regularDrawing_wellFormed s rt) x T⟩

end Casper.Blocks.DelayTree.Resolved
