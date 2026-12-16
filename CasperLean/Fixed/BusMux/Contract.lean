import CasperLean.Fixed.BusMux.Lifecycle
import CasperLean.Fixed.BusMux.Output
import CasperLean.Core.Ports
import CasperLean.Core.NetlistPorts

namespace Casper.Fixed.BusMux
open Casper.HW Casper.Blocks
open BusDelay (split dataArgs Inputs)

def loaded (s : State) : Option Installed := do
  let g ← s.graph
  let (_,j) ← s.children.join
  return ⟨g,fun i => (s.children.data i).map (fun y => y.2.graph),
    s.children.control.map BusExpand.State.graph,j⟩

/-- Hashes cannot check wiring. Only paths retained by a child hit must
already have the requested graph. Unused old blocks need no premise. -/
def Coherent (e : Context) (p : Prior) (c : Config) : Prop :=
  (∀ i, dataHit e p c i = true → ∃ v s, p.data i = some (v,s) ∧
    s.graph = BusExpand.draw (split c.ws)) ∧
  (controlHit e p c = true → ∃ z, p.control = some z ∧
    z.graph = BusExpand.draw (split (selWidths c))) ∧
  (joinHit e p c = true → ∃ k, p.join = some (k,BusCreate.drawing (lanes c)))

theorem cold (e : Context) (c : Config) : Coherent e vacant c := by
  simp [Coherent,dataHit,controlHit,joinHit,vacant]

theorem assembled (e : Context) (s : State) (a : Args) (c : Config) (h : Coherent e s.children c) :
    loaded (rebuild e s a c).after = some (install c (inherited s.children)) := by
  have hd : (fun i => ((update e s.children c).data i).map (fun y => y.2.graph)) =
      fun i => if i < c.n then some (BusExpand.draw (split c.ws)) else none := by
    funext i
    rw [(independent _ _ _ i).2.1]
    split
    · rename_i hh
      obtain ⟨v,z,hz,hg⟩ := h.1 i hh
      simp [hz,hg,((child_keys e s.children c i).1.mp hh).1]
    · split <;> rfl
  have hs : (update e s.children c).control.map BusExpand.State.graph =
      if bypass c then none else some (BusExpand.draw (split (selWidths c))) := by
    rw [(independent _ _ _ 0).2.2.1]
    split
    · rename_i hh
      obtain ⟨z,hz,hg⟩ := h.2.1 hh
      simp [hz,hg,bypass,((child_keys e s.children c 0).2.1.mp hh).1]
    · by_cases hb : fan c = 1 <;> simp [bypass,hb]
  have hj : ∃ k, (update e s.children c).join = some (k,BusCreate.drawing (lanes c)) := by
    rw [(independent _ _ _ 0).2.2.2]
    split
    · exact h.2.2 (by assumption)
    · exact ⟨_,rfl⟩
  obtain ⟨k,hj⟩ := hj
  simp only [loaded,rebuild,hj,bind,Option.bind_some,hs,hd]
  rfl

def Contract (c : Config) (v : Values) (g : Installed) : Prop :=
  Legal c ∧ g.parent = required c v ∧
  (∀ i, g.data i = if i < c.n then some (BusExpand.draw (split c.ws)) else none) ∧
  g.control = (if fan c = 1 then none else some (BusExpand.draw (split (selWidths c)))) ∧
  g.join = bcBase (lanes c) ∧
  (∀ test, (∀ i < c.n, BusExpand.resolve test (dataArgs c.ws (v i)) = some (split c.ws)) ∧
    (fan c ≠ 1 → 0 < clog2 (fan c) ∧
       BusExpand.resolve test (selArgs c) = some (split (selWidths c)))) ∧
  (∀ ins t, run c.n g ins t = expected c ins t ::
    (if c.misc then [busDelayClockSample c.delay (busMuxRaw ins (c.n+1)) t] else [])) ∧
  (c.n = 1 → c.ws.length = 1 → g.control = none ∧
    (Id.term,Block.terminator) ∈ g.parent.nodes ∧
    (∀ q, Id.mux q ∉ g.parent.nodes.map Prod.fst) ∧
    ∀ ins t, data c.n g ins t = busPackOptional [busDelayClockSample c.delay
      (fun s => busDelaySourceField c.ws 0 (busMuxRaw ins 1 s)) t])

theorem complete (c : Config) (v : Values) (h : Legal c) : Contract c v (install c v) := by
  refine ⟨h,graph_exact c v,fun _ => rfl,?_,(join_resolves c h).2.1,?_,all_histories c v h,?_⟩
  · simp [install,bypass]
  · intro test
    refine ⟨fun i _ => (data_resolves c h (v i) test).1,?_⟩
    intro hn
    have hm : bypass c = false := by simp [bypass,hn]
    exact ⟨(selector_width _ h hm).1,(selector_resolves _ h hm test).1⟩
  · intro hn hw
    have hb := (bypass_iff c).mpr ⟨hn,hw⟩
    obtain ⟨_,_,_,_,hno,hs,_⟩ := singleton_path c v hb
    exact ⟨hs,(terminated c v).mpr hb,hno,direct_output c v h hn hw⟩

theorem delivery (e : Context) (s : State) (a : Args) (r : Prior) (c : Config)
    (hg : guarded e a = true) (hm : hit e.hash s.cache a = false)
    (hv : resolve a = some (some (describe c))) (ok : e.interrupted = false)
    (coherent : Coherent e s.children c) :
    ∃ g, loaded (init e s "bus_mux" a r).after = some g ∧ Contract c (inherited s.children) g := by
  rw [redraw _ _ _ _ _ hg hm hv ok]
  exact ⟨_,assembled e s a c coherent,complete _ _ (resolved_legal a c hv)⟩

theorem hot_delivery (e : Context) (s : State) (a : Args) (r : Prior) (c : Config)
    (hg : guarded e a = true) (hm : hit e.hash s.cache a = false)
    (hv : resolve a = some (some (describe c))) (ok : e.interrupted = false)
    (coherent : Coherent e s.children c) (ordinary : e.lib = false)
    (hu : (a.map Prod.fst).Nodup) :
    let first := (init e s "bus_mux" a r).after
    let next := init e first "bus_mux" a r
    next = ⟨.reused,first,[.mask,.guard,.lookup]⟩ ∧
      ∃ g, loaded next.after = some g ∧ Contract c (inherited s.children) g := by
  intro first next
  have hh : hit e.hash first.cache a = true := by
    unfold first
    rw [redraw _ _ _ _ _ hg hm hv ok]
    change hit e.hash (save e.hash e.lib a) a = true
    rw [ordinary]
    exact (saved_hit _ _ _ hu).mpr rfl
  unfold next
  rw [retained _ _ _ _ hg hh]
  exact ⟨rfl,delivery _ _ _ _ _ hg hm hv ok coherent⟩

theorem configurations_exhaustive (e : Context) (s : State) (mask : String) (a : Args) (r : Prior) :
    let z := init e s mask a r
    (mask ≠ "bus_mux" ∧ z = ⟨.rejected,s,[.mask]⟩) ∨
    (mask = "bus_mux" ∧
      ((guarded e a = false ∧ z = ⟨.rejected,s,[.mask,.guard]⟩) ∨
      (guarded e a = true ∧
        ((hit e.hash s.cache a = true ∧ z = ⟨.reused,s,[.mask,.guard,.lookup]⟩) ∨
        (hit e.hash s.cache a = false ∧
          ((resolve a = none ∧ z = ⟨.rejected,s,before ++ [.validate]⟩) ∨
           (resolve a ≠ none ∧ z.status = .failed ∧ ∀ hash b, hit hash z.after.cache b = false) ∨
           (resolve a = some none ∧ z = clear e a ∧ loaded z.after = none) ∨
           ∃ c, resolve a = some (some (describe c)) ∧ Legal c ∧ z = rebuild e s a c ∧
             (Coherent e s.children c → ∃ g, loaded z.after = some g ∧
               Contract c (inherited s.children) g))))))) := by
  dsimp only
  by_cases ht : mask = "bus_mux"
  case neg => exact Or.inl ⟨ht,wrong_mask _ _ _ _ _ ht⟩
  subst mask
  refine Or.inr ⟨rfl,?_⟩
  cases hg : guarded e a with
  | false => exact Or.inl ⟨rfl,empty_guard _ _ _ _ hg⟩
  | true =>
    refine Or.inr ⟨rfl,?_⟩
    cases hm : hit e.hash s.cache a with
    | true => exact Or.inl ⟨rfl,retained _ _ _ _ hg hm⟩
    | false =>
      refine Or.inr ⟨rfl,?_⟩
      have stop (hf : (init e s "bus_mux" a r).status = .failed) :=
        (failed _ _ _ _ _ hf).2.2.2
      cases hv : resolve a with
      | none => exact Or.inl ⟨rfl,by simp [init,hg,hm,hv]⟩
      | some q =>
        apply Or.inr
        cases hi : e.interrupted with
        | true =>
          have hf : (init e s "bus_mux" a r).status = .failed := by
            cases q <;> simp [init,hg,hm,hv,hi,failure]
          exact Or.inl ⟨by simp,hf,stop hf⟩
        | false =>
          cases q with
          | none => exact Or.inr (Or.inl ⟨rfl,empty_redraw _ _ _ _ hg hm ((empty_iff _).mp hv) hi,
              by rw [empty_redraw _ _ _ _ hg hm ((empty_iff _).mp hv) hi]; rfl⟩)
          | some p =>
            cases hp : elaborate p with
            | none =>
              have hf : (init e s "bus_mux" a r).status = .failed := by
                rw [redraw_failure _ _ _ _ _ hg hm hv (Or.inr hp)]
              exact Or.inl ⟨by simp,hf,stop hf⟩
            | some c =>
              obtain rfl := (elaborate_iff _ _).mp hp
              have hc := resolved_legal a c hv
              exact Or.inr (Or.inr ⟨c,rfl,hc,redraw _ _ _ _ _ hg hm hv hi,
                delivery _ _ _ _ _ hg hm hv hi⟩)

end Casper.Fixed.BusMux

namespace Casper.Fixed.BusMux
namespace Simulink
open Casper.Simulink Casper.HW Casper.Blocks

variable (c : Config) (miscTy : Ty)

def pinTypes : List Ty :=
  [packed (max 1 (selWidths c).sum)] ++ List.replicate c.n (packed c.ws.sum) ++
    (if c.misc then [miscTy] else [])

def inputs : Ports :=
  ⟨Fin (pinTypes c miscTy).length, (pinTypes c miscTy).get, true⟩

def outputs : Ports :=
  let width := if c.n = 1 then c.ws.foldl max 0 else c.ws.sum
  ⟨Fin (1 + c.misc.toNat), fun i => if i.val = 0 then packed width else miscTy, true⟩

def encode (x : Stream (inputs c miscTy)) (t : Nat) : Bridge.Bank :=
  (List.ofFn fun i : Fin (pinTypes c miscTy).length =>
    Bridge.history (fun k => (x k).tv i) t).toArray

def decode (x : Stream (inputs c miscTy)) (t : Nat) (ys : List (Option TV)) :
    PortFrame (outputs c miscTy) :=
  ⟨fun i => Bridge.unpack ((outputs c miscTy).ty i) (ys.getD i.val none),
    shift c.delay false (pulses x) t⟩

def block (v : Values) : SimulinkBlock (inputs c miscTy) (outputs c miscTy) :=
  ⟨fun x t => decode c miscTy x t
    (run c.n (install c v) (encode c miscTy x t) t)⟩

theorem spec (v : Values) (h : Legal c) :
    Spec (block c miscTy v) (fun x t =>
      let ins := encode c miscTy x t
      decode c miscTy x t (expected c ins t ::
        (if c.misc then [busDelayClockSample c.delay (busMuxRaw ins (c.n + 1)) t]
         else []))) := by
  intro x
  funext t
  exact congrArg (decode c miscTy x t) ((complete c v h).2.2.2.2.2.2.1 _ t)

theorem sync (v : Values) :
    SyncContract (block c miscTy v) c.delay := ⟨rfl, rfl, fun _ => rfl⟩

end Simulink
end Casper.Fixed.BusMux
