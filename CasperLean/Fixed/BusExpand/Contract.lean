import CasperLean.Core.Ports
import CasperLean.Fixed.BusExpand.Cache
import CasperLean.Fixed.BusExpand.Semantics

namespace Casper.Fixed.BusExpand

def Contract (c : Config) (g : Graph) (text : String) : Prop :=
  Legal c.lanes ∧
  g.nodes = (if (layout c.lanes).isEmpty then [] else [.input 1]) ++ (required c).map Prod.fst ∧
  g.wires = (required c).map Prod.snd ∧
  (g.nodes.map Node.name).Nodup ∧
  text = display c ∧ portnum c - 1 = g.nodes.countP isPort ∧
  workspaceCount c = g.nodes.countP isSink ∧
  (∀ input t, run g input t = expected c (input t)) ∧
  (∀ x ∈ layout c.lanes, ∀ v : Word, total c.lanes ≤ v.width →
    ∃ y, field x (some v) = some y ∧
      (∀ e ∈ emit c.switches x (some y), e ∈ cycle g (some v)) ∧
      emit c.switches x (some y) ≠ [])

theorem complete (c : Config) (h : Legal c.lanes) : Contract c (draw c) (display c) := by
  exact ⟨h, congrArg Graph.nodes (graph_exact c h), congrArg Graph.wires (graph_exact c h),
    unique_children c, rfl, (actual_counts c).1, (actual_counts c).2, all_histories c h, productive c h⟩

theorem validated_sound (e : Environment) (a : Args) (c : Config)
    (h : validated e a = some c) :
    resolve e.isvarname a = some c ∧ Legal c.lanes := by
  unfold validated at h
  split at h <;> try contradiction
  cases hr : resolve e.isvarname a <;> simp [hr] at h
  obtain ⟨rfl, _⟩ := h
  exact ⟨rfl,(resolve_sound _ _ _ hr).1⟩

/-- The model does not silently repair a matching entry if an external editor
has changed its graph. Coherence holds for every completed draw and is needed
only for relating a cache hit to a hypothetical fresh generation. -/
def Coherent (e : Environment) (st : State) : Prop :=
  ∀ a c, validated e a = some c → sameExact e.hash st.cache a = true →
    st.graph = draw c ∧ st.annotation = display c

theorem saved_coherent (e : Environment) (a : Args) (c : Config)
    (h : validated e a = some c) :
    Coherent e ⟨save e.hash e.library a, draw c, display c⟩ := by
  intro b d hb hit
  have hs := ((hit_iff _ _ _).mp hit).2.2.1
  cases hl : e.library <;> simp [save, hl, key] at hs
  subst b
  rw [h] at hb
  cases hb
  exact ⟨rfl,rfl⟩

theorem coherence_preserved (e : Environment) (a : Args) (old : State) (hc : Coherent e old) :
    Coherent e (prepare e a old).state := by
  cases h : validated e a with
  | none => simpa [prepare, h] using hc
  | some c =>
    cases hit : sameExact e.hash old.cache a with
    | true => rw [matching_retains _ _ _ _ h hit]; exact hc
    | false =>
      cases hi : e.interrupted with
      | none => rw [redraw _ _ _ _ h hit hi]; exact saved_coherent e a c h
      | some g =>
        intro b d _ hb
        rw [(failed_redraw _ _ _ _ _ h hit hi).2.2.2 b] at hb
        contradiction

theorem successful_contract (e : Environment) (a : Args) (old : State) (c : Config)
    (h : validated e a = some c) (ok : e.interrupted = none) (hc : Coherent e old) :
    Contract c (prepare e a old).state.graph (prepare e a old).state.annotation := by
  have result := complete c (validated_sound _ _ _ h).2
  cases hit : sameExact e.hash old.cache a with
  | true =>
    obtain ⟨hg,ht⟩ := hc a c h hit
    rw [matching_retains _ _ _ _ h hit]
    simpa only [hg,ht] using result
  | false =>
    rw [redraw _ _ _ _ h hit ok]
    exact result

/-- Exhaustive, also for incoherent starting state, hash collisions, invalid
masks, empty/all-discarded plans, and interruption during rewiring. -/
theorem configurations_exhaustive (e : Environment) (a : Args) (old : State) :
    let r := prepare e a old
    (validated e a = none ∧ r = ⟨.rejected,old,[],none⟩) ∨
    ∃ c, validated e a = some c ∧ Legal c.lanes ∧
      ((sameExact e.hash old.cache a = true ∧ r = ⟨.reused,old,[],none⟩) ∨
       (sameExact e.hash old.cache a = false ∧
         ((r.outcome = .failed ∧ ∀ b, sameExact e.hash r.state.cache b = false) ∨
          (r.outcome = .rebuilt ∧ Contract c r.state.graph r.state.annotation)))) := by
  dsimp only
  cases h : validated e a with
  | none => exact Or.inl ⟨rfl,by simp [prepare, h]⟩
  | some c =>
    have hv := (validated_sound _ _ _ h).2
    refine Or.inr ⟨c,rfl,hv,?_⟩
    cases hit : sameExact e.hash old.cache a with
    | true => exact Or.inl ⟨rfl, matching_retains _ _ _ _ h hit⟩
    | false =>
      refine Or.inr ⟨rfl,?_⟩
      cases hi : e.interrupted with
      | some g =>
        have hf := failed_redraw _ _ _ _ _ h hit hi
        exact Or.inl ⟨hf.1,hf.2.2.2⟩
      | none =>
        rw [redraw _ _ _ _ h hit hi]
        exact Or.inr ⟨rfl,complete c hv⟩

/-- Nontrivial example. The Boolean uses bit 6, the discarded middle division
takes two bits, and the two's complement field takes bits 3 and 2. -/
theorem wider_dual :
    let c : Config := ⟨[⟨1,0,.boolean⟩,⟨2,0,.discard⟩,⟨2,-1,.signed⟩],true,true,"v",true⟩
    let b : Word := ⟨1,1,0,.boolean⟩
    let y : Word := ⟨2,2,-1,.signed⟩
    cycle (draw c) (some ⟨7,73,0,.unsigned⟩) =
      [(.workspace "v_3",some b),(.model 1,some b),(.workspace "v_1",some y),(.model 2,some y)] ∧
    y.numerator = -2 := by decide

theorem boundary_offset :
    let x := layout [⟨2^53-1,0,.discard⟩,⟨1,0,.boolean⟩]
    x.map (fun y => bit1 y.offset) = [-9007199254740991] := by decide

end Casper.Fixed.BusExpand

namespace Casper.Fixed.BusExpand
namespace Simulink
open Casper.Simulink

def inputs (c : Config) : Ports := single (packed (total c.lanes))

/-- Only retained fields routed to model ports appear on the output bus. -/
def outputs (c : Config) : Ports :=
  ⟨{s : Slot // s ∈ layout c.lanes ∧ c.switches.model = true}, fun s =>
    let l := s.val.lane
    match l.kind with
    | .boolean => flagTy
    | .signed => signedTy l.width l.bp
    | _ => unsignedTy l.width l.bp, true⟩

def pin (c : Config) (x : Stream (inputs c)) (t : Nat) : Sample :=
  some ⟨total c.lanes, ((x t).data ()).toNat, 0, .unsigned⟩

def frame (c : Config) (pulse : Bool) (events : List Event) : PortFrame (outputs c) :=
  ⟨fun s =>
    let e := events.find? fun e => e.1 == Target.model s.val.rank
    BitVec.ofNat _ (((e.bind Prod.snd).map Word.bits).getD 0), pulse⟩

def block (c : Config) : SimulinkBlock (inputs c) (outputs c) :=
  ⟨fun x t => frame c (x t).sync (run (draw c) (pin c x) t)⟩

theorem spec (c : Config) (h : Legal c.lanes) :
    Spec (block c) (fun x t => frame c (x t).sync (expected c (pin c x t))) := by
  obtain ⟨_, _, _, _, _, _, _, hr, _⟩ := complete c h
  intro x
  funext t
  exact congrArg (frame c (x t).sync) (hr (pin c x) t)

theorem sync (c : Config) : SyncContract (block c) 0 :=
  ⟨rfl, rfl, fun _ => rfl⟩

end Simulink
end Casper.Fixed.BusExpand
