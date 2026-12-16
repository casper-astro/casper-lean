import CasperLean.Fixed.BusRelational.Children

namespace Casper.Fixed.BusRelational

structure State where
  cache : Cache
  graph : Option Graph
  children : Prior

inductive Status where
  | rejected | reused | failed | cleared | rebuilt
  deriving DecidableEq

inductive Step where
  | mask | read | validate | normalize | guard | lookup | expire | munge | deleteLines
  | children | clean | store
  deriving DecidableEq

structure Result where
  status : Status
  after : State
  trace : List Step

def guarded (e : Context) (a : Args) :=
  a.all fun x => !BusScale.empty x.2 || e.emptyOK x.1

def preflight (p : Option Plan) : List Step :=
  [.mask,.read] ++ (if p.isSome then [.validate,.normalize] else []) ++ [.guard]

def before (p : Option Plan) := preflight p ++ [.lookup]
def beginRedraw : List Step := [.expire,.munge,.deleteLines]

def failure (s : State) (r : Prior) (p : Option Plan) : Result :=
  ⟨.failed,⟨expire s.cache,none,r⟩,before p ++ beginRedraw⟩

def clear (e : Context) (a : Args) : Result :=
  ⟨.cleared,⟨save e.hash e.lib a,some ⟨[],[]⟩,vacant⟩,
    before none ++ beginRedraw ++ [.clean,.store]⟩

def rebuild (e : Context) (s : State) (a : Args) (c : Config) : Result :=
  ⟨.rebuilt,⟨save e.hash e.lib a,some (draw c (counts s.children)),update e s.children c⟩,
    before (some (describe c)) ++ beginRedraw ++ [.children,.clean,.store]⟩

/-- r records what remains in the child slots after an interrupted edit.
An unknown partial graph has no successfully installed parent. -/
def init (e : Context) (s : State) (mask : String) (a : Args) (r : Prior) : Result :=
  if mask ≠ "bus_relational" then ⟨.rejected,s,[.mask]⟩
  else match resolve a with
    | none => ⟨.rejected,s,[.mask,.read,.validate]⟩
    | some p =>
      if !guarded e a then ⟨.rejected,s,preflight p⟩
      else if hit e.hash s.cache a then ⟨.reused,s,before p⟩
      else if e.interrupted then failure s r p
      else match p with
        | none => clear e a
        | some x => match elaborate x with
          | none => failure s r p
          | some c => rebuild e s a c

theorem guard_iff (e : Context) (a : Args) :
    guarded e a = true ↔ ∀ x ∈ a, BusScale.empty x.2 = true → e.emptyOK x.1 = true := by
  simp [guarded]
  grind

theorem order (p : Plan) :
    preflight none = [.mask,.read,.guard] ∧
    preflight (some p) = [.mask,.read,.validate,.normalize,.guard] ∧
    before none = [.mask,.read,.guard,.lookup] ∧
    before (some p) = [.mask,.read,.validate,.normalize,.guard,.lookup] ∧
    beginRedraw = [.expire,.munge,.deleteLines] := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem wrong_mask (e : Context) (s : State) (mask : String) (a : Args) (r : Prior)
    (bad : mask ≠ "bus_relational") : init e s mask a r = ⟨.rejected,s,[.mask]⟩ := by
  simp [init,bad]

theorem invalid_preserved (e : Context) (s : State) (a : Args) (r : Prior)
    (bad : resolve a = none) :
    init e s "bus_relational" a r = ⟨.rejected,s,[.mask,.read,.validate]⟩ := by
  simp [init,bad]

theorem conflict_preserved (e : Context) (s : State) (a : Args) (r : Prior) (x y : Rows)
    (ha : shutdown (left a).widths = false) (hb : shutdown (right a).widths = false)
    (hx : reshape (left a) = some x) (hy : reshape (right a) = some y) (bad : ¬Sizes x y) :
    init e s "bus_relational" a r = ⟨.rejected,s,[.mask,.read,.validate]⟩ := by
  apply invalid_preserved
  rw [rejected_iff]
  exact ⟨ha,hb,by grind⟩

theorem no_discard_edit (e : Context) (s : State) (a : Args) (r : Prior) (x y : Rows)
    (ha : shutdown (left a).widths = false) (hb : shutdown (right a).widths = false)
    (hx : reshape (left a) = some x) (hy : reshape (right a) = some y)
    (bad : .int 9 ∈ x.types ∨ .int 9 ∈ y.types) :
    init e s "bus_relational" a r = ⟨.rejected,s,[.mask,.read,.validate]⟩ :=
  invalid_preserved _ _ _ _ (discard_rejected a x y ha hb hx hy bad)

theorem empty_guard (e : Context) (s : State) (a : Args) (r : Prior) (p : Option Plan)
    (hv : resolve a = some p) (bad : guarded e a = false) :
    init e s "bus_relational" a r = ⟨.rejected,s,preflight p⟩ := by simp [init,hv,bad]

theorem retained (e : Context) (s : State) (a : Args) (r : Prior) (p : Option Plan)
    (hv : resolve a = some p) (hg : guarded e a = true) (hh : hit e.hash s.cache a = true) :
    init e s "bus_relational" a r = ⟨.reused,s,before p⟩ := by simp [init,hv,hg,hh]

theorem empty_redraw (e : Context) (s : State) (a : Args) (r : Prior)
    (hv : resolve a = some none) (hg : guarded e a = true) (hm : hit e.hash s.cache a = false)
    (ok : e.interrupted = false) :
    init e s "bus_relational" a r =
      ⟨.cleared,⟨save e.hash e.lib a,some ⟨[],[]⟩,⟨none,none,none,none⟩⟩,
        [.mask,.read,.guard,.lookup,.expire,.munge,.deleteLines,.clean,.store]⟩ := by
  simp [init,hg,hm,hv,ok]
  rfl

theorem redraw (e : Context) (s : State) (a : Args) (r : Prior) (c : Config)
    (hv : resolve a = some (some (describe c))) (hc : Legal c)
    (hg : guarded e a = true) (hm : hit e.hash s.cache a = false) (ok : e.interrupted = false) :
    init e s "bus_relational" a r =
      ⟨.rebuilt,⟨save e.hash e.lib a,some (draw c (counts s.children)),update e s.children c⟩,
        [.mask,.read,.validate,.normalize,.guard,.lookup,.expire,.munge,.deleteLines,
          .children,.clean,.store]⟩ := by
  simp [init,hv,hg,hm,ok,(elaborate_iff _ c).mpr ⟨rfl,hc⟩]
  rfl

theorem redraw_failure (e : Context) (s : State) (a : Args) (r : Prior) (p : Option Plan)
    (hv : resolve a = some p) (hg : guarded e a = true) (hm : hit e.hash s.cache a = false)
    (bad : e.interrupted = true ∨ ∃ x, p = some x ∧ elaborate x = none) :
    init e s "bus_relational" a r =
      ⟨.failed,⟨expire s.cache,none,r⟩,before p ++ [.expire,.munge,.deleteLines]⟩ := by
  rcases bad with h|⟨x,rfl,h⟩
  · simp [init,hv,hg,hm,h]; rfl
  · cases he : e.interrupted <;> simp [init,hv,hg,hm,h,he] <;> rfl

theorem failed (e : Context) (s : State) (a : Args) (r : Prior) (mask : String)
    (hf : (init e s mask a r).status = .failed) :
    let z := (init e s mask a r).after
    z.graph = none ∧ z.children = r ∧ z.cache = expire s.cache ∧ ∀ hash b, hit hash z.cache b = false := by
  by_cases ht : mask = "bus_relational"
  case neg => rw [wrong_mask _ _ _ _ _ ht] at hf; contradiction
  subst mask
  cases hv : resolve a with
  | none => rw [invalid_preserved _ _ _ _ hv] at hf; contradiction
  | some p =>
    cases hg : guarded e a with
    | false => rw [empty_guard _ _ _ _ _ hv hg] at hf; contradiction
    | true =>
      cases hh : hit e.hash s.cache a with
      | true => rw [retained _ _ _ _ _ hv hg hh] at hf; contradiction
      | false =>
        have bad : e.interrupted = true ∨ ∃ x, p = some x ∧ elaborate x = none := by
          cases he : e.interrupted
          · cases p with
            | none => rw [empty_redraw _ _ _ _ hv hg hh he] at hf; contradiction
            | some x =>
              cases hx : elaborate x with
              | none => exact Or.inr ⟨x,rfl,hx⟩
              | some c =>
                obtain ⟨rfl,hc⟩ := (elaborate_iff _ _).mp hx
                rw [redraw _ _ _ _ _ hv hc hg hh he] at hf
                contradiction
          · exact Or.inl rfl
        rw [redraw_failure _ _ _ _ _ hv hg hh bad]
        exact ⟨rfl,rfl,rfl,fun hash b => expired hash _ b⟩

/-- Restoring valid settings after a preflight error can only hit the
unchanged old graph. A changed key forces reconstruction even on collision. -/
theorem restore (e : Context) (s : State) (a bad : Args) (r : Prior) (c : Config)
    (reject : resolve bad = none) (hv : resolve a = some (some (describe c))) (hc : Legal c)
    (hg : guarded e a = true) (ok : e.interrupted = false) :
    let prior := (init e s "bus_relational" bad r).after
    let next := init e prior "bus_relational" a r
    prior = s ∧ (if hit e.hash s.cache a then next = ⟨.reused,s,before (some (describe c))⟩
      else next = rebuild e s a c) := by
  rw [invalid_preserved _ _ _ _ reject]
  dsimp only
  refine ⟨rfl,?_⟩
  split
  · exact retained _ _ _ _ _ hv hg (by assumption)
  · rw [redraw _ _ _ _ _ hv hc hg (by simpa using ‹¬ hit e.hash s.cache a = true›) ok]
    rfl

theorem retry (e f : Context) (s : State) (bad a : Args) (r : Prior) (c : Config)
    (stop : (init e s "bus_relational" bad r).status = .failed)
    (hv : resolve a = some (some (describe c))) (hc : Legal c)
    (hg : guarded f a = true) (ok : f.interrupted = false) :
    let partialState := (init e s "bus_relational" bad r).after
    init f partialState "bus_relational" a r = rebuild f partialState a c := by
  dsimp only
  rw [redraw _ _ _ _ _ hv hc hg ((failed _ _ _ _ _ stop).2.2.2 _ _) ok]
  rfl

end Casper.Fixed.BusRelational
