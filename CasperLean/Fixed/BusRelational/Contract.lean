import CasperLean.Fixed.BusRelational.Lifecycle
import CasperLean.Fixed.BusRelational.Timing
import CasperLean.Core.Ports
import CasperLean.Core.NetlistPorts

namespace Casper.Fixed.BusRelational
open Casper.HW Casper.Blocks
open BusDelay (controls controlArgs)

def loaded (s : State) : Option Installed := do
  let g ← s.graph
  let (_,x) ← s.children.a
  let (_,y) ← s.children.b
  let (_,j) ← s.children.join
  return ⟨g,x.graph,y.graph,s.children.control.map BusExpand.State.graph,j⟩

def Matches (p : DataChild) (ls : List BusExpand.Lane) :=
  ∃ v s, p = some (v,s) ∧ s.graph = BusExpand.draw (split ls)

/-- A matching key does not authenticate the wires in an existing child. -/
def Coherent (e : Context) (p : Prior) (c : Config) : Prop :=
  (dataHit e p.a c.a = true → Matches p.a c.a) ∧
  (dataHit e p.b c.b = true → Matches p.b c.b) ∧
  (controlHit e p c = true → ∃ z, p.control = some z ∧ z.graph = BusExpand.draw (controls c.n)) ∧
  (joinHit e p c = true → ∃ k, p.join = some (k,BusCreate.drawing c.n))

theorem vacant_coherent (e : Context) (c : Config) : Coherent e vacant c := by
  obtain ⟨_,ha,hb,hz,hj,_⟩ := fresh_children e c
  simp [Coherent,ha,hb,hz,hj]

theorem assembled (e : Context) (s : State) (a : Args) (c : Config) (h : Coherent e s.children c) :
    loaded (rebuild e s a c).after = some (install c (counts s.children)) := by
  have step (p : DataChild) (ls : List BusExpand.Lane) (ok : dataHit e p ls = true → Matches p ls) :
      Matches (updateData e p ls) ls := by
    unfold updateData
    dsimp only
    split
    · exact ok (by assumption)
    · exact ⟨_,_,rfl,rfl⟩
  have hc : (update e s.children c).control.map BusExpand.State.graph =
      if c.enable then some (BusExpand.draw (controls c.n)) else none := by
    rw [(independent _ _ _).2.2.2.2.1]
    cases he : controlHit e s.children c with
    | false => cases c.enable <;> rfl
    | true =>
      obtain ⟨z,hz,hg⟩ := h.2.2.1 he
      simp [hz,hg,((Bool.and_eq_true _ _).mp he).1]
  have hj : ∃ k, (update e s.children c).join = some (k,BusCreate.drawing c.n) := by
    rw [(independent _ _ _).2.2.2.2.2]
    split
    · exact h.2.2.2 (by assumption)
    · exact ⟨_,rfl⟩
  have ha : Matches (update e s.children c).a c.a := step _ _ h.1
  have hb : Matches (update e s.children c).b c.b := step _ _ h.2.1
  obtain ⟨_,_,ha,hx⟩ := ha
  obtain ⟨_,_,hb,hy⟩ := hb
  obtain ⟨_,hj⟩ := hj
  simp [loaded,rebuild,ha,hb,hx,hy,hc,hj,install]

def Contract (c : Config) (v : Counts) (g : Installed) : Prop :=
  ∃ h : Legal c, g.parent = required c v ∧
  g.a = BusExpand.draw (split c.a) ∧ g.b = BusExpand.draw (split c.b) ∧
  g.control = (if c.enable then some (BusExpand.draw (controls c.n)) else none) ∧
  g.join = bcBase c.n ∧
  (∀ test, BusExpand.resolve test (dataArgs (encode c.a) v.1) = some (split c.a) ∧
    BusExpand.resolve test (dataArgs (encode c.b) v.2) = some (split c.b) ∧
    BusExpand.resolve test (controlArgs c.n) = some (controls c.n)) ∧
  (∀ ins t, run g ins t = busRelationalDataSample (spec c h) (params c) ins t ::
    (if c.misc then [busDelayClockSample c.delay (BusCreate.sample ins (if c.enable then 3 else 2)) t]
     else [])) ∧
  (∀ ins i t, i < c.n → routed g ins i t = busRelationalLaneSample (spec c h) (params c) ins i t) ∧
  ∀ ins t, (∀ s ≤ t, Wide c ins s) → ∃ y, data g ins t = some y

theorem complete (c : Config) (v : Counts) (h : Legal c) : Contract c v (install c v) := by
  refine ⟨h,graph_exact _ _ h,rfl,rfl,rfl,BusCreate.drawing_exact _ (bounds c h).1,
    ?_,all_histories c v h,lane_history c v h,progress c v h⟩
  intro test
  obtain ⟨ha,hb,hz,_⟩ := children_resolve c h v.1 v.2 test
  exact ⟨ha,hb,hz⟩

theorem delivery (e : Context) (s : State) (a : Args) (r : Prior) (c : Config)
    (hv : resolve a = some (some (describe c))) (hc : Legal c)
    (hg : guarded e a = true) (hm : hit e.hash s.cache a = false) (ok : e.interrupted = false)
    (coherent : Coherent e s.children c) :
    ∃ g, loaded (init e s "bus_relational" a r).after = some g ∧ Contract c (counts s.children) g := by
  rw [redraw _ _ _ _ _ hv hc hg hm ok]
  exact ⟨_,assembled e s a c coherent,complete _ _ hc⟩

theorem restored_delivery (e : Context) (s : State) (a bad : Args) (r : Prior) (c : Config)
    (rejected : resolve bad = none) (hv : resolve a = some (some (describe c))) (hc : Legal c)
    (hg : guarded e a = true) (hm : hit e.hash s.cache a = false) (ok : e.interrupted = false)
    (coherent : Coherent e s.children c) (ordinary : e.lib = false) :
    let first := (init e s "bus_relational" a r).after
    let error := init e first "bus_relational" bad r
    let next := init e error.after "bus_relational" a r
    error.status = .rejected ∧ error.after = first ∧
    next = ⟨.reused,first,before (some (describe c))⟩ ∧
    ∃ g, loaded next.after = some g ∧ Contract c (counts s.children) g := by
  intro first error next
  have hh : hit e.hash first.cache a = true := by
    unfold first
    rw [redraw _ _ _ _ _ hv hc hg hm ok]
    change hit e.hash (save e.hash e.lib a) a = true
    rw [ordinary,saved_hit]
  unfold next error
  rw [invalid_preserved _ _ _ _ rejected]
  dsimp only
  rw [retained _ _ _ _ _ hv hg hh]
  exact ⟨rfl,rfl,rfl,delivery _ _ _ _ _ hv hc hg hm ok coherent⟩

theorem configurations_exhaustive (e : Context) (s : State) (mask : String) (a : Args) (r : Prior) :
    let z := init e s mask a r
    (mask ≠ "bus_relational" ∧ z = ⟨.rejected,s,[.mask]⟩) ∨
    (mask = "bus_relational" ∧
     ((resolve a = none ∧ z = ⟨.rejected,s,[.mask,.read,.validate]⟩) ∨
      ∃ p, resolve a = some p ∧
      ((guarded e a = false ∧ z = ⟨.rejected,s,preflight p⟩) ∨
       (guarded e a = true ∧
        ((hit e.hash s.cache a = true ∧ z = ⟨.reused,s,before p⟩) ∨
         (hit e.hash s.cache a = false ∧
          ((z.status = .failed ∧ ∀ hash b, hit hash z.after.cache b = false) ∨
           (p = none ∧ z = clear e a ∧ loaded z.after = none) ∨
           ∃ c, p = some (describe c) ∧ Legal c ∧ z = rebuild e s a c ∧
             (Coherent e s.children c → ∃ g, loaded z.after = some g ∧
               Contract c (counts s.children) g)))))))) := by
  dsimp only
  by_cases ht : mask = "bus_relational"
  case neg => exact Or.inl ⟨ht,wrong_mask _ _ _ _ _ ht⟩
  subst mask
  refine Or.inr ⟨rfl,?_⟩
  cases hv : resolve a with
  | none => exact Or.inl ⟨rfl,invalid_preserved _ _ _ _ hv⟩
  | some p =>
    refine Or.inr ⟨p,rfl,?_⟩
    cases hg : guarded e a with
    | false => exact Or.inl ⟨rfl,empty_guard _ _ _ _ _ hv hg⟩
    | true =>
      refine Or.inr ⟨rfl,?_⟩
      cases hm : hit e.hash s.cache a with
      | true => exact Or.inl ⟨rfl,retained _ _ _ _ _ hv hg hm⟩
      | false =>
        refine Or.inr ⟨rfl,?_⟩
        by_cases bad : e.interrupted = true ∨ ∃ x, p = some x ∧ elaborate x = none
        · rw [redraw_failure _ _ _ _ _ hv hg hm bad]
          exact Or.inl ⟨rfl,fun hash b => expired hash _ b⟩
        have ok : e.interrupted = false := by grind
        apply Or.inr
        cases p with
        | none =>
          rw [empty_redraw _ _ _ _ hv hg hm ok]
          exact Or.inl ⟨rfl,rfl,rfl⟩
        | some x =>
          cases hx : elaborate x with
          | none => exact (bad (Or.inr ⟨x,rfl,hx⟩)).elim
          | some c =>
            obtain ⟨rfl,hc⟩ := (elaborate_iff _ _).mp hx
            exact Or.inr ⟨c,rfl,hc,redraw _ _ _ _ _ hv hc hg hm ok,
              delivery _ _ _ _ _ hv hc hg hm ok⟩

/-- Either operand with a numerically equal saved defaults cell retains
its graph. Coherence therefore requires both graphs to be correct. -/
theorem retyped_coherent (e : Context) (c : Config) (v : Counts) (x y : BusExpand.State) :
    let a := withSingle e (dataArgs (encode c.a) v.1) x
    let b := withSingle e (dataArgs (encode c.b) v.2) y
    let p : Prior := ⟨some (v.1,a),some (v.2,b),none,none⟩
    Coherent e p c ↔ x.graph = BusExpand.draw (split c.a) ∧ y.graph = BusExpand.draw (split c.b) := by
  obtain ⟨ha,_⟩ := retyped_data e c.a v.1 x
  obtain ⟨hb,_⟩ := retyped_data e c.b v.2 y
  simp [Coherent,ha,hb,controlHit,joinHit,Matches]
  rfl

def byteEquality : Config :=
  ⟨[⟨8,0,.unsigned⟩],[⟨8,0,.unsigned⟩],.eq,0,false,false⟩

def byteCall : Args :=
  let operand : Raw := ⟨BusScale.num 8,BusScale.num 0,BusScale.num 0⟩
  call operand operand false false "a=b" (BusScale.num 0)

def staleWith (e : Context) (value : BusExpand.Value) : Prior :=
  let v := BusExpand.scalar 2
  let d := split [⟨8,0,.signed⟩]
  let a := dataArgs (encode byteEquality.a) v
  ⟨some (v,⟨withOutput e.eh a value,BusExpand.draw d,BusExpand.display d⟩),none,none,none⟩

theorem stale_source (e : Context) (v : BusExpand.Value) :
    let a := dataArgs (encode byteEquality.a) (BusExpand.scalar 2)
    let k := {expandSave e.eh false a with
      parameterCell := some (BusExpand.defaults.set 1 ("outputNum",v))}
    let d := split [⟨8,0,.signed⟩]
    staleWith e v = ⟨some (BusExpand.scalar 2,⟨k,BusExpand.draw d,BusExpand.display d⟩),
      none,none,none⟩ := rfl

theorem matching_stale (e : Context) (value : BusExpand.Value)
    (same : cellItem value = (.row,[.int 2])) :
    let p := staleWith e value
    dataHit e p.a byteEquality.a = true ∧
    (update e p byteEquality).a = p.a ∧ ¬ Coherent e p byteEquality := by
  intro p
  have hh : dataHit e p.a byteEquality.a = true :=
    (output_hit_iff e.eh (dataArgs (encode byteEquality.a) (BusExpand.scalar 2))
      (by simp [dataArgs]) value).mpr same
  refine ⟨hh,by simp [update,updateData,hh],?_⟩
  intro h
  obtain ⟨v,s,hs,hg⟩ := h.1 hh
  simp only [p,staleWith,Option.some.injEq,Prod.mk.injEq] at hs
  obtain ⟨rfl,rfl⟩ := hs
  exact (show BusExpand.draw (split [⟨8,0,.signed⟩]) ≠
    BusExpand.draw (split byteEquality.a) by decide) hg

def staleSigned (e : Context) : Prior := staleWith e (.array .single .row [.int 2])

theorem stale_retained (e : Context) :
    let p := staleSigned e
    dataHit e p.a byteEquality.a = true ∧
    (update e p byteEquality).a = p.a ∧ ¬ Coherent e p byteEquality :=
  matching_stale e (.array .single .row [.int 2]) rfl

def byteInputs : BusDelay.Inputs :=
  let ff := some (⟨{w := 8},255⟩ : TV)
  #[#[ff],#[ff]]

def byteRun (e : Context) (s : State) (p : Prior) :=
  let cold := {s with cache := expire s.cache, children := p}
  let z := init e cold "bus_relational" byteCall vacant
  (loaded z.after).map fun g => run g byteInputs 0

/-- Equal raw bytes give different packed outputs. Only the old signed
expander reads the left input as −1. Both calls miss at the parent. -/
theorem matching_result (e : Context) (s : State) (ok : e.interrupted = false)
    (value : BusExpand.Value) (same : cellItem value = (.row,[.int 2])) :
    byteRun e s (staleWith e value) = some [some ⟨{w := 1},0⟩] ∧
    byteRun e s vacant = some [some ⟨{w := 1},1⟩] := by
  let g := install byteEquality (BusExpand.scalar 2,BusExpand.scalar 2)
  let stale := {g with a := BusExpand.draw (split [⟨8,0,.signed⟩])}
  have hv : resolve byteCall = some (some (describe byteEquality)) := by decide
  have hc : Legal byteEquality := by decide
  have hg : guarded e byteCall = true := by
    simp [guarded,byteCall,call,BusScale.num,BusScale.vector,BusScale.empty,flag]
  have drawStep (p : Prior) :
      byteRun e s p = (loaded (rebuild e {s with cache := expire s.cache, children := p}
        byteCall byteEquality).after).map (fun d => run d byteInputs 0) := by
    dsimp only [byteRun]
    rw [redraw e {s with cache := expire s.cache, children := p} byteCall vacant byteEquality
      hv hc hg (expired _ _ _) ok]
    rfl
  rw [drawStep,drawStep]
  have old : loaded (rebuild e {s with cache := expire s.cache, children := staleWith e value}
      byteCall byteEquality).after = some stale := by
    simp only [loaded,rebuild,update,updateData,(matching_stale e value same).1,↓reduceIte]
    rfl
  rw [old,assembled _ _ _ _ (vacant_coherent _ _)]
  change some (run stale byteInputs 0) = _ ∧ some (run g byteInputs 0) = _
  constructor
  · let x := fun t => readPort stale.a 0 (BusCreate.sample byteInputs 0 t)
    let y := fun t => readPort stale.b 0 (BusCreate.sample byteInputs 1 t)
    change some [BusScale.pack (BusCreate.drawing 1) [compareAt .eq 0 x y 0]] = _
    have hp := BusScale.pack_correct [compareAt .eq 0 x y 0] (by decide)
    simp only [List.length_cons,List.length_nil] at hp
    rw [hp,compare_exact]
    decide
  · rw [show g = install byteEquality (BusExpand.scalar 2,BusExpand.scalar 2) from rfl,
      all_histories byteEquality _ (by decide)]
    decide

theorem stale_result (e : Context) (s : State) (ok : e.interrupted = false) :
    byteRun e s (staleSigned e) = some [some ⟨{w := 1},0⟩] ∧
    byteRun e s vacant = some [some ⟨{w := 1},1⟩] :=
  matching_result e s ok (.array .single .row [.int 2]) rfl

/-- All three witnesses use the same unmodified double(2) typed snapshot.
The coherence check must inspect the retained A graph even for char(2). -/
theorem scalar_reuse (e : Context) (s : State) (ok : e.interrupted = false) :
    let retained := fun v =>
      let p := staleWith e v
      dataHit e p.a byteEquality.a = true ∧ (update e p byteEquality).a = p.a ∧
      ¬ Coherent e p byteEquality ∧ byteRun e s p = some [some ⟨{w := 1},0⟩]
    retained (.array .single .column [.int 2]) ∧
    retained (.array .double .column [.int 2]) ∧
    retained (.text "\x02") ∧ byteRun e s vacant = some [some ⟨{w := 1},1⟩] := by
  intro retained
  have witness (v : BusExpand.Value) (h : cellItem v = (.row,[.int 2])) : retained v := by
    obtain ⟨hit,kept,bad⟩ := matching_stale e v h
    exact ⟨hit,kept,bad,(matching_result e s ok v h).1⟩
  exact ⟨witness _ rfl,witness _ rfl,witness _ rfl,(stale_result e s ok).2⟩

end Casper.Fixed.BusRelational

namespace Casper.Fixed.BusRelational
namespace Simulink
open Casper.Simulink Casper.HW Casper.Blocks

variable (c : Config) (miscTy : Ty)

def pinTypes : List Ty :=
  [packed (BusExpand.total c.a), packed (BusExpand.total c.b)] ++
    (if c.enable then [packed c.n] else []) ++
    (if c.misc then [miscTy] else [])

def inputs : Ports :=
  ⟨Fin (pinTypes c miscTy).length, (pinTypes c miscTy).get, (!c.enable || c.delay == 0)⟩

def outputs : Ports :=
  ⟨Fin (1 + c.misc.toNat), fun i => if i.val = 0 then packed c.n else miscTy,
    (!c.enable || c.delay == 0)⟩

def encode (x : Stream (inputs c miscTy)) (t : Nat) : Bridge.Bank :=
  (List.ofFn fun i : Fin (pinTypes c miscTy).length =>
    Bridge.history (fun k => (x k).tv i) t).toArray

def decode (x : Stream (inputs c miscTy)) (t : Nat) (ys : List (Option TV)) :
    PortFrame (outputs c miscTy) :=
  ⟨fun i => Bridge.unpack ((outputs c miscTy).ty i) (ys.getD i.val none),
    shift c.delay false (pulses x) t⟩

def block (v : Counts) : SimulinkBlock (inputs c miscTy) (outputs c miscTy) :=
  ⟨fun x t => decode c miscTy x t
    (run (install c v) (encode c miscTy x t) t)⟩

theorem spec (v : Counts) (h : Legal c) :
    Spec (block c miscTy v) (fun x t =>
      let ins := encode c miscTy x t
      decode c miscTy x t (busRelationalDataSample (BusRelational.spec c h) (params c) ins t ::
        (if c.misc then [busDelayClockSample c.delay
          (BusCreate.sample ins (if c.enable then 3 else 2)) t]
         else []))) := by
  intro x
  funext t
  obtain ⟨_, _, _, _, _, _, _, histories, _⟩ := complete c v h
  exact congrArg (decode c miscTy x t) (histories _ t)

theorem sync (v : Counts) (h : c.enable = false ∨ c.delay = 0) :
    SyncContract (block c miscTy v) c.delay := by
  have hs : (!c.enable || c.delay == 0) = true := by simp [h]
  refine ⟨hs, hs, fun x => ?_⟩
  funext t
  simp only [pulses, PortFrame.sync, block, decode, outputs, inputs, hs, Bool.true_and]

end Simulink
end Casper.Fixed.BusRelational
