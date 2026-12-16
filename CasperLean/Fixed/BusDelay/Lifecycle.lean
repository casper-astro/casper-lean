import CasperLean.Fixed.BusDelay.Children

namespace Casper.Fixed.BusDelay
open BusScale (empty)

structure State where
  cache : Cache
  graph : Option Graph
  children : Prior

inductive Status where
  | rejected | reused | failed | cleared | rebuilt
  deriving DecidableEq

inductive Step where
  | mask | guard | lookup | read | validate | normalize | expire | munge | deleteLines
  | children | clean | store

structure Result where
  status : Status
  after : State
  trace : List Step

def guarded (e : Context) (a : Args) :=
  a.all fun x => !empty x.2 || e.emptyOK x.1

def before : List Step := [.mask,.guard,.lookup,.read]
def beginRedraw : List Step := [.expire,.munge,.deleteLines]

def failure (s : State) (r : Prior) (start : List Step) : Result :=
  ⟨.failed,⟨expire s.cache,none,r⟩,start ++ beginRedraw⟩

def clear (e : Context) (a : Args) : Result :=
  ⟨.cleared,⟨save e.hash e.lib a,some ⟨[],[]⟩,vacant⟩,
    before ++ beginRedraw ++ [.clean,.store]⟩

def rebuild (e : Context) (s : State) (a : Args) (c : Config) : Result :=
  ⟨.rebuilt,⟨save e.hash e.lib a,some (draw c (inherited s.children)),update e s.children c⟩,
    before ++ [.validate,.normalize] ++ beginRedraw ++ [.children,.clean,.store]⟩

/-- The caller supplies the observed remaining children on an interrupted edit.
Only the two successful completion paths write a cache. -/
def init (e : Context) (s : State) (mask : String) (a : Args) (r : Prior) : Result :=
  if mask ≠ "bus_delay" then ⟨.rejected,s,[.mask]⟩
  else if !guarded e a then ⟨.rejected,s,[.mask,.guard]⟩
  else if hit e.hash s.cache a then ⟨.reused,s,[.mask,.guard,.lookup]⟩
  else match resolve a with
    | none => ⟨.rejected,s,before ++ [.validate]⟩
    | some none => if e.interrupted then failure s r before else clear e a
    | some (some p) =>
      let stop := failure s r (before ++ [.validate,.normalize])
      if e.interrupted then stop else
        match elaborate p with
        | none => stop
        | some c => rebuild e s a c

theorem guard_iff (e : Context) (a : Args) :
    guarded e a = true ↔ ∀ x ∈ a, empty x.2 = true → e.emptyOK x.1 = true := by
  simp [guarded]
  grind

theorem wrong_mask (e : Context) (s : State) (mask : String) (a : Args) (r : Prior)
    (bad : mask ≠ "bus_delay") : init e s mask a r = ⟨.rejected,s,[.mask]⟩ := by
  simp [init,bad]

theorem empty_guard (e : Context) (s : State) (a : Args) (r : Prior)
    (bad : guarded e a = false) :
    init e s "bus_delay" a r = ⟨.rejected,s,[.mask,.guard]⟩ := by simp [init,bad]

theorem retained (e : Context) (s : State) (a : Args) (r : Prior)
    (hg : guarded e a = true) (hh : hit e.hash s.cache a = true) :
    init e s "bus_delay" a r = ⟨.reused,s,[.mask,.guard,.lookup]⟩ := by simp [init,hg,hh]

theorem invalid_preserved (e : Context) (s : State) (a : Args) (r : Prior)
    (hg : guarded e a = true) (hm : hit e.hash s.cache a = false)
    (hn : empty (get a "n_bits") = false)
    (hl : latency (get a "csp_latency") ≠ some (-1)) (bad : ¬Valid (get a "n_bits")) :
    init e s "bus_delay" a r = ⟨.rejected,s,[.mask,.guard,.lookup,.read,.validate]⟩ := by
  simp [init,hg,hm,(invalid a hn hl).mpr bad,before]

theorem invalid_no_edit (e : Context) (s : State) (a : Args) (r : Prior)
    (hn : empty (get a "n_bits") = false)
    (hl : latency (get a "csp_latency") ≠ some (-1)) (bad : ¬Valid (get a "n_bits")) :
    (init e s "bus_delay" a r).after = s := by
  cases hg : guarded e a <;> cases hm : hit e.hash s.cache a <;>
    simp [init,hg,hm,(invalid a hn hl).mpr bad]

theorem empty_redraw (e : Context) (s : State) (a : Args) (r : Prior)
    (hg : guarded e a = true) (hm : hit e.hash s.cache a = false)
    (he : empty (get a "n_bits") = true ∨ latency (get a "csp_latency") = some (-1))
    (ok : e.interrupted = false) :
    init e s "bus_delay" a r =
      ⟨.cleared,⟨save e.hash e.lib a,some ⟨[],[]⟩,⟨none,none,none⟩⟩,
        [.mask,.guard,.lookup,.read,.expire,.munge,.deleteLines,.clean,.store]⟩ := by
  simp [init,hg,hm,(empty_iff a).mpr he,ok]
  rfl

theorem redraw (e : Context) (s : State) (a : Args) (r : Prior) (c : Config)
    (hg : guarded e a = true) (hm : hit e.hash s.cache a = false)
    (hv : resolve a = some (some (describe c))) (hc : Legal c) (ok : e.interrupted = false) :
    init e s "bus_delay" a r =
      ⟨.rebuilt,⟨save e.hash e.lib a,some (draw c (inherited s.children)),update e s.children c⟩,
        [.mask,.guard,.lookup,.read,.validate,.normalize,.expire,.munge,.deleteLines,
          .children,.clean,.store]⟩ := by
  simp [init,hg,hm,hv,ok,(elaborate_iff _ c).mpr ⟨rfl,hc⟩]
  rfl

theorem collision_redraw (e : Context) (s : State) (a : Args) (r : Prior) (c : Config)
    (hg : guarded e a = true) (diff : s.cache.snapshot ≠ some (key a))
    (hv : resolve a = some (some (describe c))) (hc : Legal c) (ok : e.interrupted = false) :
    init e s "bus_delay" a r = rebuild e s a c := by
  rw [redraw _ _ _ _ _ hg (collision_miss _ _ _ diff) hv hc ok]
  rfl

theorem interrupted_clear (e : Context) (s : State) (a : Args) (r : Prior)
    (hg : guarded e a = true) (hm : hit e.hash s.cache a = false)
    (he : resolve a = some none) (stop : e.interrupted = true) :
    init e s "bus_delay" a r = ⟨.failed,⟨expire s.cache,none,r⟩,
      [.mask,.guard,.lookup,.read,.expire,.munge,.deleteLines]⟩ := by
  simp [init,hg,hm,he,stop]
  rfl

theorem redraw_failure (e : Context) (s : State) (a : Args) (r : Prior) (p : Plan)
    (hg : guarded e a = true) (hm : hit e.hash s.cache a = false)
    (hv : resolve a = some (some p)) (stop : e.interrupted = true ∨ elaborate p = none) :
    init e s "bus_delay" a r = ⟨.failed,⟨expire s.cache,none,r⟩,
      [.mask,.guard,.lookup,.read,.validate,.normalize,.expire,.munge,.deleteLines]⟩ := by
  rcases stop with hi|hp
  · simp [init,hg,hm,hv,hi]; rfl
  · cases hi : e.interrupted <;> simp [init,hg,hm,hv,hi,hp] <;> rfl

theorem failed (e : Context) (s : State) (mask : String) (a : Args) (r : Prior)
    (hf : (init e s mask a r).status = .failed) :
    let z := (init e s mask a r).after
    z.graph = none ∧ z.children = r ∧ z.cache.parameters = s.cache.parameters ∧
      ∀ hash b, hit hash z.cache b = false := by
  unfold init at hf ⊢
  split at hf <;> simp_all only [↓reduceIte] <;> try contradiction
  split at hf <;> simp_all only [↓reduceIte] <;> try contradiction
  split at hf <;> simp_all only [↓reduceIte] <;> try contradiction
  cases hv : resolve a with
  | none => simp [hv] at hf
  | some p =>
    cases p with
    | none =>
      cases hi : e.interrupted <;> simp [hv,hi,clear] at hf ⊢
      exact ⟨rfl,rfl,rfl,fun hash b => expired hash _ b⟩
    | some p =>
      cases hi : e.interrupted <;> cases hp : elaborate p <;>
        simp [hv,hi,hp,rebuild] at hf ⊢ <;> exact ⟨rfl,rfl,rfl,fun hash b => expired hash _ b⟩

end Casper.Fixed.BusDelay
