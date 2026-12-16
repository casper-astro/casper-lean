import CasperLean.Fixed.DelayComplex.Children

namespace Casper.Fixed.DelayComplex

structure State where
  cache : Cache
  ports : Ports
  diagram : Diagram
  re : Option Child
  im : Option Child
  linked : Bool

def contents (slot : Option Child) : Core :=
  (slot.map Child.circuit).getD ⟨[],[]⟩

def redraw (h : Hash) (lib : Bool) (a : Args) (p : Config) (s : State) : State :=
  let r := (install h lib a p 1 s.re).child
  let i := (install h lib a p 2 s.im).child
  ⟨save h lib (key a p),s.ports,drawing p s.ports (contents r) (contents i),r,i,lib && s.linked⟩

inductive Status
  | wrongMask | rejected | external | hit | failed | saved
  deriving DecidableEq

/-- The interrupted drawing is supplied by the environment. As in the source,
the parent clears UserData before any destructive operation. -/
def init (h : Hash) (lib : Bool) (kind : String) (a : Args) (s : State)
    (interrupted : Option State) : Status × State :=
  if kind != "delay_complex" then (.wrongMask,s) else
  match resolve a with
  | .reject => (.rejected,s)
  | .external => (.external,s)
  | .draw p =>
    if cached h s.cache a p then (.hit,s) else
    match interrupted with
    | some partialState => (.failed, { partialState with cache := { empty with persistent := s.cache.persistent } })
    | none => (.saved, redraw h lib a p s)

theorem mask_first (h : Hash) (lib : Bool) (kind : String) (a : Args) (s : State)
    (f : Option State) (hk : kind ≠ "delay_complex") :
    init h lib kind a s f = (.wrongMask,s) := by simp [init, hk]

theorem rejected_unchanged (h : Hash) (lib : Bool) (a : Args) (s : State) (f : Option State)
    (hr : resolve a = .reject) :
    init h lib "delay_complex" a s f = (.rejected,s) := by simp [init, hr]

theorem invalid_ring_preserved (h : Hash) (lib : Bool) (s : State) (f : Option State)
    (n d l : Nat) (bp : Int) (dc lc : Numeric) (hd : 0 < d)
    (bad : 2^53 < d ∨ l = 0 ∨ d < l+2) :
    init h lib "delay_complex" (callback (.num dc d) (.num .double n) (.num .double bp)
      (.num .double 1) (.num lc l)) s f = (.rejected,s) := by
  apply rejected_unchanged
  rw [callback_resolved]
  change check _ _ true _ _ = _
  rw [bram_dispatch _ _ _ d l _ (by simp [natural, integer]) (by simp [natural, integer]) hd]
  split <;> first | rfl | omega

theorem external_unchanged (h : Hash) (lib : Bool) (a : Args) (s : State) (f : Option State)
    (hr : resolve a = .external) :
    init h lib "delay_complex" a s f = (.external,s) := by simp [init, hr]

theorem hit_retains (h : Hash) (lib : Bool) (a : Args) (p : Config) (s : State) (f : Option State)
    (hr : resolve a = .draw p) (hc : cached h s.cache a p = true) :
    init h lib "delay_complex" a s f = (.hit,s) := by simp [init, hr, hc]

theorem miss_redraw (h : Hash) (lib : Bool) (a : Args) (p : Config) (s : State)
    (hr : resolve a = .draw p) (hc : cached h s.cache a p = false) :
    init h lib "delay_complex" a s none = (.saved,redraw h lib a p s) := by
  simp [init, hr, hc]

theorem retry (h : Hash) (lib : Bool) (a : Args) (p : Config) (s damaged : State)
    (hr : resolve a = .draw p) (hc : cached h s.cache a p = false) :
    init h lib "delay_complex" a s (some damaged) = (.failed,{ damaged with cache := ⟨none,none,none,none,s.cache.persistent⟩ }) ∧
    init h lib "delay_complex" a { damaged with cache := ⟨none,none,none,none,s.cache.persistent⟩ } none =
      (.saved,redraw h lib a p { damaged with cache := ⟨none,none,none,none,s.cache.persistent⟩ }) := by
  have he : cached h ⟨none,none,none,none,s.cache.persistent⟩ a p = false := by rfl
  simp [init, hr, hc, he, empty]

theorem redraw_exact (h : Hash) (lib : Bool) (a : Args) (p : Config) (s : State) :
    let r := (install h lib a p 1 s.re).child
    let i := (install h lib a p 2 s.im).child
    redraw h lib a p s =
      ⟨save h lib (key a p),s.ports,drawing p s.ports (contents r) (contents i),r,i,lib && s.linked⟩ ∧
    cached h (redraw h lib a p s).cache a p = !lib := by
  refine ⟨rfl, ?_⟩
  change cached h (save h lib (key a p)) a p = _
  apply Bool.eq_iff_iff.mpr
  simp [save_roundtrip]

theorem library_link (h : Hash) (a : Args) (p : Config) (s : State) :
    (redraw h true a p s).linked = s.linked ∧ (redraw h false a p s).linked = false := by
  simp [redraw]

theorem next_edit (h : Hash) (a b : Args) (p q : Config) (s : State)
    (ha : resolve a = .draw p) (hb : resolve b = .draw q) :
    let saved := redraw h false a p s
    init h false "delay_complex" a saved none = (.hit,saved) ∧
    (a ≠ b → init h false "delay_complex" b saved none = (.saved,redraw h false b q saved)) := by
  intro saved
  refine ⟨hit_retains _ _ _ _ _ _ ha (redraw_exact h false a p s).2, ?_⟩
  intro hne
  apply miss_redraw _ _ _ _ _ hb
  apply Bool.eq_false_iff.mpr
  intro hh
  exact hne ((save_roundtrip h false a b p q).mp hh).2.1

theorem bypass_redraw (h : Hash) (lib : Bool) (a : Args) (p : Config) (s : State)
    (hz : p.depth = 0) :
    redraw h lib a p s =
      ⟨save h lib (key a p),s.ports,
        ⟨[.input s.ports.input, .split p.bits p.point, .join, .output s.ports.output],
         [(s.ports.input,1,"c_to_ri",1), ("ri_to_c",1,s.ports.output,1),
          ("c_to_ri",1,"ri_to_c",1), ("c_to_ri",2,"ri_to_c",2)],"depth = 0\nbypass"⟩,
        none,none,lib && s.linked⟩ := by
  simp only [redraw, clear_child h lib a p _ _ hz, bypass_graph p _ _ _ hz]

theorem contents_exact (c : Child) :
    contents (some c) = c.circuit ∧ contents none = ⟨[],[]⟩ := ⟨rfl,rfl⟩

/-- A trusted snapshot or an already active child can retain an arbitrary drawing.
Only these two early returns need a coherence hypothesis. -/
def Coherent (h : Hash) (a : Args) (p : Config) (old : Option Child) : Prop :=
  ∀ c, selected p old = some c →
    (action h a p (some c) = .hit ∨ action h a p (some c) = .guarded) →
      c.circuit = core p c.dsp

theorem installed_core (h : Hash) (lib : Bool) (a : Args) (p : Config) (j : Nat)
    (old : Option Child) (hd : p.depth ≠ 0) (hc : Coherent h a p old) :
    ∃ dsp, contents (install h lib a p j old).child = core p dsp := by
  cases hs : selected p old with
  | none =>
    rw [new_child h lib a p j old hd hs]
    exact ⟨false,rfl⟩
  | some c =>
    rw [retained_child h lib a p j old c hd hs]
    refine ⟨c.dsp,?_⟩
    dsimp only
    split
    · exact hc c hs (by assumption)
    · rfl

def Ready (p : Config) (s : State) : Prop :=
  ∃ dr di, s.diagram = drawing p s.ports (core p dr) (core p di)

theorem delivered (h : Hash) (lib : Bool) (a : Args) (p : Config) (s : State)
    (hr : Coherent h a p s.re) (hi : Coherent h a p s.im) :
    Ready p (redraw h lib a p s) := by
  by_cases hz : p.depth = 0
  · refine ⟨false,false,?_⟩
    rw [bypass_redraw h lib a p s hz, bypass_graph p _ _ _ hz]
  · obtain ⟨dr,er⟩ := installed_core h lib a p 1 s.re hz hr
    obtain ⟨di,ei⟩ := installed_core h lib a p 2 s.im hz hi
    exact ⟨dr,di,by simp only [redraw, er, ei]⟩

theorem fresh (h : Hash) (lib : Bool) (a : Args) (p : Config) (s : State)
    (hr : resolve a = .draw p) :
    let start := { s with cache := empty, re := none, im := none }
    (init h lib "delay_complex" a start none).1 = .saved ∧
    Ready p (init h lib "delay_complex" a start none).2 := by
  intro start
  rw [miss_redraw h lib a p start hr (by rfl)]
  exact ⟨rfl, delivered h lib a p start (by simp [Coherent, start, selected])
                                      (by simp [Coherent, start, selected])⟩

end Casper.Fixed.DelayComplex
