import CasperLean.Fixed.BusCreate.Children
import CasperLean.Fixed.BusCreate.Mask

namespace Casper.Fixed.BusCreate
open Casper.HW Casper.Blocks

structure State where
  cache : Cache
  graph : Option (Netlist BC)

structure Env where
  hash : Hash
  library : Bool
  children : Search
  forced : ℕ → Node → Prim
  interrupted : Bool

inductive Status
  | wrongMask | badCount | cached | failed | rebuilt

/-- The drawing plan describes requests, including ones that might never be
reached on failure. The graph is unknown after an interrupted redraw. -/
inductive Event
  | checkMask
  | checkInput (v : Value)
  | lookup (k : Key)
  | munge
  | expire (cache : Cache)
  | deleteLines
  | requests (steps : List (Node × Action))
  | clean
  | store (cache : Cache)

structure Result where
  status : Status
  after : State
  trace : List Event

def conflict (s : Search) (n : ℕ) : Bool :=
  (plan s n).any fun x => x.2 == .multiple

def redraw (e : Env) (old : State) (a : Args) (n : ℕ) : Result :=
  let events := [.munge, .expire (invalidate old.cache), .deleteLines,
    Event.requests (plan e.children n)]
  if e.interrupted || conflict e.children n then
    ⟨.failed, ⟨invalidate old.cache, none⟩, events⟩
  else
    let next := save e.hash e.library a
    ⟨.rebuilt, ⟨next, some (assemble e.children e.forced n)⟩, events ++ [.clean, .store next]⟩

def init (e : Env) (old : State) (mask : String) (a : Args) : Result :=
  if mask ≠ "bus_create" then ⟨.wrongMask, old, [.checkMask]⟩
  else
    let v := resolve a
    match validate v with
    | none => ⟨.badCount, old, [.checkMask, .checkInput v]⟩
    | some n =>
      let checks := [.checkMask, .checkInput v, Event.lookup (key a)]
      if sameState e.hash old.cache a then ⟨.cached, old, checks⟩
      else
        let r := redraw e old a n
        {r with trace := checks ++ r.trace}

theorem wrong_mask (e : Env) (old : State) (mask : String) (a : Args)
    (h : mask ≠ "bus_create") :
    init e old mask a = ⟨.wrongMask, old, [.checkMask]⟩ := by
  simp [init, h]

/-- No lookup or edit even if the old snapshot would match. -/
theorem validation_first (e : Env) (old : State) (a : Args)
    (h : ¬ ∃ c n, resolve a = .integral c (n : ℕ)) :
    init e old "bus_create" a =
      ⟨.badCount, old, [.checkMask, .checkInput (resolve a)]⟩ := by
  have hv : validate (resolve a) = none := by
    cases he : validate (resolve a) with
    | none => rfl
    | some n =>
      obtain ⟨c, hc⟩ := (validate_iff _ _).mp he
      exact (h ⟨c, n, hc⟩).elim
  simp [init, hv]

theorem negative_before_cache (e : Env) (old : State) (a : Args) (c : NumClass)
    (z : ℤ) (hv : resolve a = .integral c z) (hz : z < 0) :
    init e old "bus_create" a =
      ⟨.badCount, old, [.checkMask, .checkInput (.integral c z)]⟩ := by
  simp [init, hv, negative_rejected c z hz]

theorem hit_retains (e : Env) (old : State) (a : Args) (c : NumClass) (n : ℕ)
    (hv : resolve a = .integral c n) (hit : sameState e.hash old.cache a = true) :
    init e old "bus_create" a = ⟨.cached, old,
      [.checkMask, .checkInput (.integral c n), .lookup (key a)]⟩ := by
  have h := (validate_iff (resolve a) n).mpr ⟨c, hv⟩
  simp [init, h, hit, ← hv]

theorem miss_draws (e : Env) (old : State) (a : Args) (c : NumClass) (n : ℕ)
    (hv : resolve a = .integral c n) (miss : sameState e.hash old.cache a = false) :
    init e old "bus_create" a =
      {redraw e old a n with trace :=
        [.checkMask, .checkInput (resolve a), .lookup (key a)] ++ (redraw e old a n).trace} := by
  have h := (validate_iff (resolve a) n).mpr ⟨c, hv⟩
  simp [init, h, miss]

theorem conflict_iff (s : Search) (n : ℕ) :
    conflict s n = true ↔ ∃ v ∈ (bcBase n).blocks,
      1 < (handles s ((bcBase n).name v.1)).length := by
  rw [← proposed_exact]
  simp [conflict, plan, proposed, multiple_iff]

theorem failed_redraw (e : Env) (old : State) (a : Args) (n : ℕ)
    (h : e.interrupted = true ∨ conflict e.children n = true) :
    redraw e old a n = ⟨.failed, ⟨invalidate old.cache, none⟩,
      [.munge, .expire (invalidate old.cache), .deleteLines, .requests (plan e.children n)]⟩ ∧
    ∀ b, sameState e.hash (redraw e old a n).after.cache b = false := by
  simp [redraw, h, invalidate, sameState]

theorem redraw_exact (e : Env) (old : State) (a : Args) (n : ℕ)
    (ok : e.interrupted = false) (unique : conflict e.children n = false) :
    redraw e old a n = ⟨.rebuilt,
      ⟨save e.hash e.library a, some (assemble e.children e.forced n)⟩,
      [.munge, .expire (invalidate old.cache), .deleteLines, .requests (plan e.children n),
       .clean, .store (save e.hash e.library a)]⟩ := by
  simp [redraw, ok, unique]

theorem rebuild_contract (e : Env) (old : State) (a : Args) (c : NumClass) (n : ℕ)
    (hv : resolve a = .integral c n) (miss : sameState e.hash old.cache a = false)
    (ok : e.interrupted = false) (unique : conflict e.children n = false)
    (off : e.children.force = false) :
    init e old "bus_create" a = ⟨.rebuilt, ⟨save e.hash e.library a, some (drawing n)⟩,
      [.checkMask, .checkInput (resolve a), .lookup (key a), .munge,
       .expire (invalidate old.cache), .deleteLines, .requests (plan e.children n),
       .clean, .store (save e.hash e.library a)]⟩ := by
  rw [miss_draws e old a c n hv miss, redraw_exact e old a n ok unique,
    assemble_exact e.children off]
  rfl

/-- Two calls may see unrelated search results and interruption flags.
Only the persisted parent snapshot controls the second early return. -/
theorem repeat_call (e next : Env) (old : State) (a : Args) (c : NumClass) (n : ℕ)
    (hv : resolve a = .integral c n) (miss : sameState e.hash old.cache a = false)
    (ok : e.interrupted = false) (unique : conflict e.children n = false)
    (ordinary : e.library = false) (hash : next.hash = e.hash) :
    let saved := (init e old "bus_create" a).after
    init next saved "bus_create" a = ⟨.cached, saved,
      [.checkMask, .checkInput (.integral c n), .lookup (key a)]⟩ := by
  apply hit_retains next _ a c n hv
  rw [miss_draws e old a c n hv miss, redraw_exact e old a n ok unique, hash]
  exact (save_exact e.hash e.library a a).2.mpr ⟨ordinary, rfl⟩

theorem configuration_coverage (e : Env) (old : State) (mask : String) (a : Args) :
    let r := init e old mask a
    (mask ≠ "bus_create" ∧ r = ⟨.wrongMask, old, [.checkMask]⟩) ∨
    (mask = "bus_create" ∧
      ((¬ ∃ c n, resolve a = .integral c (n : ℕ)) ∧
        r = ⟨.badCount, old, [.checkMask, .checkInput (resolve a)]⟩ ∨
       ∃ c n, resolve a = .integral c (n : ℕ) ∧
         ((sameState e.hash old.cache a = true ∧ r.status = .cached ∧ r.after = old) ∨
          (sameState e.hash old.cache a = false ∧
            ((r.status = .failed ∧ r.after.cache.state = none) ∨
             (r.status = .rebuilt ∧ r.after =
               ⟨save e.hash e.library a, some (assemble e.children e.forced n)⟩)))))) := by
  by_cases hm : mask = "bus_create"
  · subst mask
    refine Or.inr ⟨rfl, ?_⟩
    by_cases h : ∃ c n, resolve a = .integral c (n : ℕ)
    · obtain ⟨c,n,hv⟩ := h
      refine Or.inr ⟨c,n,hv,?_⟩
      cases hs : sameState e.hash old.cache a with
      | true => simp [hit_retains e old a c n hv hs]
      | false =>
        refine Or.inr ⟨rfl, ?_⟩
        rw [miss_draws e old a c n hv hs]
        unfold redraw
        split
        · exact Or.inl ⟨rfl,rfl⟩
        · exact Or.inr ⟨rfl,rfl⟩
    · exact Or.inl ⟨h, validation_first e old a h⟩
  · exact Or.inl ⟨hm, wrong_mask e old mask a hm⟩

end Casper.Fixed.BusCreate
