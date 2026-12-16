import CasperLean.Fixed.BusDelay.Lifecycle
import CasperLean.Fixed.BusDelay.Timing
import CasperLean.Core.Ports
import CasperLean.Core.NetlistPorts

namespace Casper.Fixed.BusDelay
open Casper.HW Casper.Blocks

def loaded (s : State) : Option Installed := do
  let g ← s.graph
  let (_,d) ← s.children.data
  let (_,j) ← s.children.join
  return ⟨g,d.graph,s.children.control.map BusExpand.State.graph,j⟩

/-- The key cannot authenticate wiring. Only children actually reused
require a coherence premise. An unused old enable path is cleaned up. -/
def Coherent (e : Context) (p : Prior) (c : Config) : Prop :=
  (dataHit e p c = true → ∃ v s, p.data = some (v,s) ∧
    s.graph = BusExpand.draw (split c.ws)) ∧
  (controlHit e p c = true → ∃ z, p.control = some z ∧
    z.graph = BusExpand.draw (controls c.ws.length)) ∧
  (joinHit e p c = true → ∃ k, p.join = some (k,BusCreate.drawing c.ws.length))

theorem assembled (e : Context) (s : State) (a : Args) (c : Config) (h : Coherent e s.children c) :
    loaded (rebuild e s a c).after = some (install c (inherited s.children)) := by
  have hd : ∃ v z, (update e s.children c).data = some (v,z) ∧
      z.graph = BusExpand.draw (split c.ws) := by
    rw [(independent _ _ _).1]
    split
    · exact h.1 (by assumption)
    · exact ⟨_,_,rfl,rfl⟩
  have hc : (update e s.children c).control.map BusExpand.State.graph =
      if c.enable then some (BusExpand.draw (controls c.ws.length)) else none := by
    rw [(independent _ _ _).2.1]
    cases he : controlHit e s.children c with
    | false => cases c.enable <;> rfl
    | true =>
      obtain ⟨z,hz,hg⟩ := h.2.1 he
      simp [hz,hg,((Bool.and_eq_true _ _).mp he).1]
  have hj : ∃ k, (update e s.children c).join = some (k,BusCreate.drawing c.ws.length) := by
    rw [(independent _ _ _).2.2]
    split
    · exact h.2.2 (by assumption)
    · exact ⟨_,rfl⟩
  obtain ⟨v,z,hd,hg⟩ := hd
  obtain ⟨k,hj⟩ := hj
  simp [loaded,rebuild,hd,hg,hc,hj,install]

def Contract (c : Config) (v : BusExpand.Value) (g : Installed) : Prop :=
  Legal c ∧ g.parent = required c v ∧
  g.data = BusExpand.draw (split c.ws) ∧
  g.control = (if c.enable then some (BusExpand.draw (controls c.ws.length)) else none) ∧
  g.join = bcBase c.ws.length ∧
  (∀ test, BusExpand.resolve test (dataArgs c.ws v) = some (split c.ws) ∧
    BusExpand.resolve test (controlArgs c.ws.length) = some (controls c.ws.length)) ∧
  (∀ ins t, run g ins t = busDelayDataSampleSpec c.ws c.delay c.enable ins t ::
    (if c.misc then [busDelayClockSample c.delay (BusCreate.sample ins (if c.enable then 2 else 1)) t]
     else [])) ∧
  ∀ ins x t, Present c ins x t → ∀ q < c.ws.length,
    observed g c.ws ins t q = some (if c.enable then
      enabledPipeline c.delay (busDelayMSBBits c.ws x q) (busDelayControlHistory ins q) t
      else delayed c.delay 0 (busDelayMSBBits c.ws x q) t)

theorem complete (c : Config) (v : BusExpand.Value) (h : Legal c) :
    Contract c v (install c v) :=
  ⟨h,graph_exact c v,rfl,rfl,(create_resolves c h).2.1,
    fun test => ⟨expand_resolves c h v test,control_resolves c h test⟩,all_histories c v h,
    fun ins x t hx q hq => public_field c v h ins x t q hq hx⟩

theorem delivery (e : Context) (s : State) (a : Args) (r : Prior) (c : Config)
    (hg : guarded e a = true) (hm : hit e.hash s.cache a = false)
    (hv : resolve a = some (some (describe c))) (hc : Legal c) (ok : e.interrupted = false)
    (coherent : Coherent e s.children c) :
    ∃ g, loaded (init e s "bus_delay" a r).after = some g ∧ Contract c (inherited s.children) g := by
  rw [redraw _ _ _ _ _ hg hm hv hc ok]
  exact ⟨_,assembled e s a c coherent,complete _ _ hc⟩

theorem hot_delivery (e : Context) (s : State) (a : Args) (r : Prior) (c : Config)
    (hg : guarded e a = true) (hm : hit e.hash s.cache a = false)
    (hv : resolve a = some (some (describe c))) (hc : Legal c) (ok : e.interrupted = false)
    (coherent : Coherent e s.children c) (ordinary : e.lib = false)
    (hu : (a.map Prod.fst).Nodup) :
    let first := (init e s "bus_delay" a r).after
    let next := init e first "bus_delay" a r
    next = ⟨.reused,first,[.mask,.guard,.lookup]⟩ ∧
      ∃ g, loaded next.after = some g ∧ Contract c (inherited s.children) g := by
  intro first next
  have hh : hit e.hash first.cache a = true := by
    unfold first
    rw [redraw _ _ _ _ _ hg hm hv hc ok]
    change hit e.hash (save e.hash e.lib a) a = true
    rw [ordinary]
    exact (saved_hit _ _ _ hu).mpr rfl
  unfold next
  rw [retained _ _ _ _ hg hh]
  exact ⟨rfl,delivery _ _ _ _ _ hg hm hv hc ok coherent⟩

theorem configurations_exhaustive (e : Context) (s : State) (mask : String) (a : Args) (r : Prior) :
    let z := init e s mask a r
    (mask ≠ "bus_delay" ∧ z = ⟨.rejected,s,[.mask]⟩) ∨
    (mask = "bus_delay" ∧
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
  by_cases ht : mask = "bus_delay"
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
      have stop (hf : (init e s "bus_delay" a r).status = .failed) :=
        (failed _ _ _ _ _ hf).2.2.2
      cases hv : resolve a with
      | none => exact Or.inl ⟨rfl,by simp [init,hg,hm,hv]⟩
      | some q =>
        apply Or.inr
        cases hi : e.interrupted with
        | true =>
          have hf : (init e s "bus_delay" a r).status = .failed := by
            cases q <;> simp [init,hg,hm,hv,hi,failure]
          exact Or.inl ⟨by simp,hf,stop hf⟩
        | false =>
          cases q with
          | none => exact Or.inr (Or.inl ⟨rfl,empty_redraw _ _ _ _ hg hm ((empty_iff _).mp hv) hi,
              by rw [empty_redraw _ _ _ _ hg hm ((empty_iff _).mp hv) hi]; rfl⟩)
          | some p =>
            cases hp : elaborate p with
            | none =>
              have hf : (init e s "bus_delay" a r).status = .failed := by
                rw [redraw_failure _ _ _ _ _ hg hm hv (Or.inr hp)]
              exact Or.inl ⟨by simp,hf,stop hf⟩
            | some c =>
              obtain ⟨rfl,hc⟩ := (elaborate_iff _ _).mp hp
              exact Or.inr (Or.inr ⟨c,rfl,hc,redraw _ _ _ _ _ hg hm hv hc hi,
                delivery _ _ _ _ _ hg hm hv hc hi⟩)

end Casper.Fixed.BusDelay

namespace Casper.Fixed.BusDelay
namespace Simulink
open Casper.Simulink Casper.HW Casper.Blocks

variable (c : Config) (miscTy : Ty)

def pinTypes : List Ty :=
  [packed c.ws.sum] ++ (if c.enable then [packed c.ws.length] else []) ++
    (if c.misc then [miscTy] else [])

def inputs : Ports :=
  ⟨Fin (pinTypes c miscTy).length, (pinTypes c miscTy).get, (!c.enable || c.delay == 0)⟩

def outputs : Ports :=
  ⟨Fin (1 + c.misc.toNat), fun i => if i.val = 0 then packed c.ws.sum else miscTy,
    (!c.enable || c.delay == 0)⟩

def encode (x : Stream (inputs c miscTy)) (t : Nat) : Bridge.Bank :=
  (List.ofFn fun i : Fin (pinTypes c miscTy).length =>
    Bridge.history (fun k => (x k).tv i) t).toArray

def decode (x : Stream (inputs c miscTy)) (t : Nat) (ys : List (Option TV)) :
    PortFrame (outputs c miscTy) :=
  ⟨fun i => Bridge.unpack ((outputs c miscTy).ty i) (ys.getD i.val none),
    shift c.delay false (pulses x) t⟩

def block (v : BusExpand.Value) : SimulinkBlock (inputs c miscTy) (outputs c miscTy) :=
  ⟨fun x t => decode c miscTy x t
    (run (install c v) (encode c miscTy x t) t)⟩

theorem spec (v : BusExpand.Value) (h : Legal c) :
    Spec (block c miscTy v) (fun x t =>
      let ins := encode c miscTy x t
      decode c miscTy x t (busDelayDataSampleSpec c.ws c.delay c.enable ins t ::
        (if c.misc then [busDelayClockSample c.delay
          (BusCreate.sample ins (if c.enable then 2 else 1)) t]
         else []))) := by
  intro x
  funext t
  exact congrArg (decode c miscTy x t) ((complete c v h).2.2.2.2.2.2.1 _ t)

theorem sync (v : BusExpand.Value) (h : c.enable = false ∨ c.delay = 0) :
    SyncContract (block c miscTy v) c.delay := by
  have hs : (!c.enable || c.delay == 0) = true := by simp [h]
  refine ⟨hs, hs, fun x => ?_⟩
  funext t
  simp only [pulses, PortFrame.sync, block, decode, outputs, inputs, hs, Bool.true_and]

end Simulink
end Casper.Fixed.BusDelay
