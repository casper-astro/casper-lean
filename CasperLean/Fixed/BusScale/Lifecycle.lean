import CasperLean.Fixed.BusScale.Cache
import CasperLean.Fixed.BusScale.Arithmetic

namespace Casper.Fixed.BusScale

structure State where
  cache : Cache
  graph : Option Graph
  children : Prior

inductive Status where
  | rejected | reused | failed | cleared | rebuilt
  deriving DecidableEq

inductive Step where
  | check | lookup | expire | munge | deleteLines | children | clean | store

structure Result where
  status : Status
  after : State
  trace : List Step

/-- Only an empty evaluated value can trigger the mask-string reevaluation
guard. emptyOK includes successful resolution to another empty value. -/
def validated (e : Context) (mask : String) (a : Args) : Option (Option Plan) :=
  if mask = "bus_scale" then
    (resolve a).filter fun _ => a.all fun x => !empty x.2 || e.emptyOK x.1
  else none

def beginRedraw : List Step := [.check,.lookup,.expire,.munge,.deleteLines]

/-- After interruption the wiring is unknown. remaining is the independent
state actually left at the two child paths when the failure occurred. -/
def failure (old : State) (remaining : Prior) : Result :=
  ⟨.failed,⟨expire old.cache,none,remaining⟩,beginRedraw⟩

def rebuild (e : Context) (old : State) (a : Args) (c : Config) : Result :=
  ⟨.rebuilt,⟨save e.hash e.lib a,some (draw c (inherited old.children)),
    update e old.children c⟩,beginRedraw ++ [.children,.clean,.store]⟩

def clear (e : Context) (a : Args) : Result :=
  ⟨.cleared,⟨save e.hash e.lib a,some ⟨[],[]⟩,⟨none,none⟩⟩,beginRedraw ++ [.clean,.store]⟩

def init (e : Context) (old : State) (mask : String) (a : Args) (remaining : Prior) : Result :=
  match validated e mask a with
  | none => ⟨.rejected,old,[.check]⟩
  | some r =>
    if hit e.hash old.cache a then ⟨.reused,old,[.check,.lookup]⟩
    else if e.interrupted then failure old remaining
    else match r with
      | none => clear e a
      | some p =>
        match elaborate p with
        | none => failure old remaining
        | some c => rebuild e old a c

theorem validation_first (e : Context) (old : State) (mask : String) (a : Args) (r : Prior)
    (bad : mask ≠ "bus_scale" ∨ resolve a = none ∨
      ∃ x ∈ a, empty x.2 = true ∧ e.emptyOK x.1 = false) :
    init e old mask a r = ⟨.rejected,old,[.check]⟩ := by
  have hv : validated e mask a = none := by
    rcases bad with hm|ha|⟨x,hx,he,hn⟩
    · simp [validated,hm]
    · simp [validated,ha]
    · have hf : (a.all fun y => !empty y.2 || e.emptyOK y.1) = false :=
        List.all_eq_false.mpr ⟨x,hx,by simp [he,hn]⟩
      simp only [validated,hf]
      split <;> cases resolve a <;> rfl
  rw [init,hv]

theorem discard_before_cache (e : Context) (old : State) (a : Args) (r : Prior)
    (c : BusExpand.Class) (ts : List BusExpand.Scalar)
    (hn : empty (get a "n_bits_in") = false)
    (ht : row (get a "type_in") = some (c,ts)) (bad : .int 9 ∈ ts) :
    init e old "bus_scale" a r = ⟨.rejected,old,[.check]⟩ :=
  validation_first _ _ _ _ _ (Or.inr (Or.inl (discard_rejected _ _ _ hn ht bad)))

theorem retained (e : Context) (old : State) (mask : String) (a : Args) (r : Prior)
    (p : Option Plan) (hv : validated e mask a = some p) (hh : hit e.hash old.cache a = true) :
    init e old mask a r = ⟨.reused,old,[.check,.lookup]⟩ := by simp [init,hv,hh]

theorem empty_redraw (e : Context) (old : State) (mask : String) (a : Args) (r : Prior)
    (hv : validated e mask a = some none) (hm : hit e.hash old.cache a = false)
    (ok : e.interrupted = false) :
    init e old mask a r =
      ⟨.cleared,⟨save e.hash e.lib a,some ⟨[],[]⟩,⟨none,none⟩⟩,
        [.check,.lookup,.expire,.munge,.deleteLines,.clean,.store]⟩ := by
  simp [init,hv,hm,ok]
  rfl

theorem redraw (e : Context) (old : State) (mask : String) (a : Args) (r : Prior)
    (p : Plan) (c : Config) (hv : validated e mask a = some (some p))
    (hm : hit e.hash old.cache a = false) (ok : e.interrupted = false)
    (hc : elaborate p = some c) :
    init e old mask a r =
      ⟨.rebuilt,⟨save e.hash e.lib a,some (draw c (inherited old.children)),
        update e old.children c⟩,
        [.check,.lookup,.expire,.munge,.deleteLines,.children,.clean,.store]⟩ := by
  simp [init,hv,hm,ok,hc]
  rfl

/-- A concrete nonempty cold start reaches a drawn graph without assuming
that validation or child elaboration succeeds. -/
theorem nonempty_reachable (e : Context) (old : Cache) :
    let ctx := {e with interrupted := false}
    let start : State := ⟨expire old,none,⟨none,none⟩⟩
    let args := [("n_bits_in",num 4),("bin_pt_in",num 0),("type_in",num 0),
      ("scale_factor",num 1),("misc",Value.text "off")]
    let c : Config := ⟨[⟨4,0,.unsigned⟩],[1],.double,false⟩
    let result := init ctx start "bus_scale" args ⟨none,none⟩
    validated ctx "bus_scale" args = some (some (describe c)) ∧ Legal c ∧
      result.status = .rebuilt ∧ result.after.graph = some (required c (BusExpand.scalar 2)) := by
  intro ctx start args c result
  have hv : validated ctx "bus_scale" args = some (some (describe c)) := by rfl
  have hc : Legal c := by
    simp [c,Legal,BusExpand.Legal,BusExpand.maxBits,BusExpand.Lane.Valid,
      BusExpand.Lane.kept,BusExpand.total]
  refine ⟨hv,hc,?_⟩
  unfold result
  rw [redraw _ _ _ _ _ _ _ hv (expired _ old args).2 rfl (all_legal c hc)]
  exact ⟨rfl,congrArg some (graph_exact c (BusExpand.scalar 2) hc)⟩

/-- A complex column with two distinct lane formats and factors reaches
the four physical lanes in adjacent pairs, with the misc path enabled. -/
theorem complex_reachable (e : Context) (old : Cache) :
    let ctx := {e with interrupted := false}
    let start : State := ⟨expire old,none,⟨none,none⟩⟩
    let args := [("n_bits_in",vector .double true [.int 4,.int 1]),("bin_pt_in",num 0),
      ("type_in",vector .double true [.int 1,.int 2]),("cmplx",Value.text "on"),
      ("scale_factor",vector (.sint 8) true [.int (-1),.int 1]),("misc",Value.text "on")]
    let c : Config := ⟨[⟨4,0,.signed⟩,⟨4,0,.signed⟩,⟨1,0,.boolean⟩,⟨1,0,.boolean⟩],
      [-1,-1,1,1],.sint 8,true⟩
    let result := init ctx start "bus_scale" args ⟨none,none⟩
    validated ctx "bus_scale" args = some (some (describe c)) ∧ Legal c ∧
      result.status = .rebuilt ∧ result.after.graph = some (required c (BusExpand.scalar 2)) ∧
      result.after.cache = save ctx.hash ctx.lib args := by
  intro ctx start args c result
  have hv : validated ctx "bus_scale" args = some (some (describe c)) := by rfl
  have hc : Legal c := by
    simp [c,Legal,BusExpand.Legal,BusExpand.maxBits,BusExpand.Lane.Valid,
      BusExpand.Lane.kept,BusExpand.total]
  refine ⟨hv,hc,?_⟩
  unfold result
  rw [redraw _ _ _ _ _ _ _ hv (expired _ old args).2 rfl (all_legal c hc)]
  exact ⟨rfl,congrArg some (graph_exact c (BusExpand.scalar 2) hc),rfl⟩

/-- The empty-argument guard is the only extra gate on the right mask.
This covers all flag representations, both drawing and clearing. -/
theorem validation_admitted (e : Context) (a : Args)
    (ok : ∀ x ∈ a, empty x.2 = true → e.emptyOK x.1 = true) :
    validated e "bus_scale" a = resolve a := by
  have guard : (a.all fun x => !empty x.2 || e.emptyOK x.1) = true := by
    apply List.all_eq_true.mpr
    intro x hx
    cases he : empty x.2 with
    | false => rfl
    | true => exact ok x hx he
  simp only [validated,guard,↓reduceIte]
  cases resolve a <;> rfl

/-- Either interruption or a failed child elaboration consumes the old
success marker and stops before cleanup and save. -/
theorem redraw_failure (e : Context) (old : State) (a : Args) (r : Prior) (p : Option Plan)
    (hv : validated e "bus_scale" a = some p) (hm : hit e.hash old.cache a = false)
    (stop : e.interrupted = true ∨ ∃ q, p = some q ∧ elaborate q = none) :
    init e old "bus_scale" a r =
      ⟨.failed,⟨expire old.cache,none,r⟩,[.check,.lookup,.expire,.munge,.deleteLines]⟩ := by
  rcases stop with hi | ⟨q,rfl,hq⟩
  · simp [init,hv,hm,hi,failure,beginRedraw]
  · cases hi : e.interrupted <;> simp [init,hv,hm,hi,hq,failure,beginRedraw]

theorem failed (e : Context) (old : State) (mask : String) (a : Args) (r : Prior)
    (hf : (init e old mask a r).status = .failed) :
    let s := (init e old mask a r).after
    s.graph = none ∧ s.children = r ∧ s.cache.parameters = old.cache.parameters ∧
      ∀ hash b, hit hash s.cache b = false := by
  have he : init e old mask a r = failure old r := by
    cases hv : validated e mask a with
    | none => simp [init,hv] at hf
    | some q =>
      cases hh : hit e.hash old.cache a with
      | true => simp [init,hv,hh] at hf
      | false =>
        cases hi : e.interrupted with
        | true => simp [init,hv,hh,hi]
        | false =>
          cases q with
          | none => simp [init,hv,hh,hi,clear] at hf
          | some p =>
            cases hp : elaborate p with
            | none => simp [init,hv,hh,hi,hp]
            | some c => simp [init,hv,hh,hi,hp,rebuild] at hf
  rw [he]
  exact ⟨rfl,rfl,rfl,fun hash b => (expired hash old.cache b).2⟩

theorem collision_redraw (e : Context) (old : State) (mask : String) (a : Args) (r : Prior)
    (c : Config) (hc : Legal c) (hv : validated e mask a = some (some (describe c)))
    (changed : old.cache.snapshot ≠ some (key a)) (ok : e.interrupted = false) :
    init e old mask a r = rebuild e old a c := by
  rw [redraw _ _ _ _ _ _ _ hv (collision_miss _ _ _ changed) ok (all_legal c hc)]
  rfl

theorem repeat_call (e : Context) (old : State) (mask : String) (a : Args) (r : Prior)
    (c : Config) (p : Option Plan) (hv : validated e mask a = some p)
    (ordinary : e.lib = false) :
    let s := (rebuild e old a c).after
    init e s mask a r = ⟨.reused,s,[.check,.lookup]⟩ :=
  retained _ _ _ _ _ _ hv ((saved_hit e.hash e.lib a a).2.mpr ⟨ordinary,rfl⟩)

end Casper.Fixed.BusScale
