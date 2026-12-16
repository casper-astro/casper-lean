import CasperLean.Fixed.BusCreate.Contract

namespace Casper.Fixed.BusCreate
open Casper.HW Casper.Blocks

/-- SLX seed, in initializer request order. The built-in ports in the SLX
inherit index 1 except for the explicit second input. -/
theorem library_seed :
    validate (resolve []) = some 2 ∧
    validate (resolve [("inputNum", .integral .double 2)]) = some 2 ∧
    (drawing 2).blocks = [(.busOut, .outport 1), (.concat, .concat 2),
      (.inp 1, .inport 1), (.reint 1, .reinterpret .unsigned 0),
      (.inp 2, .inport 2), (.reint 2, .reinterpret .unsigned 0)] ∧
    (drawing 2).wires = [⟨.concat, 1, .busOut, 1⟩, ⟨.inp 1, 1, .reint 1, 1⟩,
      ⟨.reint 1, 1, .concat, 1⟩, ⟨.inp 2, 1, .reint 2, 1⟩, ⟨.reint 2, 1, .concat, 2⟩] := by
  rw [drawing_exact 2 (by omega)]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem references (i n : ℕ) :
    reference (.inport i) = "built-in/inport" ∧ reference (.outport 1) = "built-in/outport" ∧
    reference (.concat n) = "xbsIndex_r4/Concat" ∧
    reference (.reinterpret .unsigned 0) = "xbsIndex_r4/Reinterpret" := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem reuse_or_replace (s : Search) (name : String) (p : Prim) (h : ℕ)
    (hs : handles s name = [h]) :
    let act := choose s name p
    let actual := ((s.source h).replace "\n" " ").toLower
    (actual = (reference p).toLower ∧ act = .reuse h) ∨
    (actual ≠ (reference p).toLower ∧
      ((s.force = true ∧ act = .forced h) ∨
       (s.force = false ∧ act = .replace h (s.path ++ "/" ++ name.replace "/" "//")))) := by
  rw [single_child s name p h hs]
  simp only [compatible, beq_iff_eq, childPath]
  split_ifs <;> simp_all

/-- Removing a spurious parent row leaves the entire transition unchanged,
including hit/miss, multiple-child failure, forced reuse and the saved graph. -/
theorem parent_invariant (e : Env) (old : State) (mask : String) (a : Args)
    (before after : List Candidate) (r : Candidate) (h : r.parent ≠ e.children.path) :
    init {e with children.rows := before ++ r :: after} old mask a =
    init {e with children.rows := before ++ after} old mask a := by
  simp only [init, redraw, conflict, assemble, parent_plan e.children before after r h]
  rfl

theorem fresh_plan (s : Search) (n : ℕ) :
    plan {s with rows := []} n =
      (bcBase n).blocks.map fun v => (v, Action.create (childPath s.path (nodeName v.1))) := by
  rw [← proposed_exact]
  simp [plan, proposed, choose, handles]

/-- Fresh creation is possible for every legal request, including counts
zero and one. No child or output assumption is needed. -/
theorem fresh (e : Env) (old : State) (a : Args) (c : NumClass) (n : ℕ)
    (hv : resolve a = .integral c n) :
    let cold := {e with children.rows := [], children.force := false, interrupted := false}
    let r := init cold {old with cache := invalidate old.cache} "bus_create" a
    r.status = .rebuilt ∧ r.after.graph = some (drawing n) ∧
    r.after.cache = save e.hash e.library a := by
  let cold := {e with children.rows := [], children.force := false, interrupted := false}
  have hf : conflict cold.children n = false := by
    simp [cold, conflict, plan, choose, handles]
  have hd := rebuild_contract cold {old with cache := invalidate old.cache} a c n hv
    (invalidation e.hash old.cache a).2.2 rfl hf rfl
  simp only [cold] at hd
  simp only [hd, and_self]

/-- Changes to the typed argument list force a new drawing even at an
identical hash. A verified previous save can also be safely reused. -/
theorem update_saved (e : Env) (a b : Args) (c d : NumClass) (n m : ℕ)
    (ha : resolve a = .integral c n) (hb : resolve b = .integral d m)
    (ok : e.interrupted = false) (unique : conflict e.children n = false)
    (off : e.children.force = false) :
    let prev : State := ⟨save e.hash false b, some (drawing m)⟩
    let r := init e prev "bus_create" a
    r.after.graph = some (drawing n) ∧
     ((a = b ∧ r.status = .cached) ∨ (a ≠ b ∧ r.status = .rebuilt)) := by
  let prev : State := ⟨save e.hash false b, some (drawing m)⟩
  have iffHit : sameState e.hash prev.cache a = true ↔ false = false ∧ b = a :=
    (save_exact e.hash false b a).2
  by_cases hab : a = b
  · subst b
    have he : m = n := by
      have hi := hb.symm.trans ha
      simp at hi
      exact hi.2
    have hit := hit_retains e prev a c n ha (iffHit.mpr ⟨rfl,rfl⟩)
    simp only [prev] at hit
    dsimp only
    rw [hit, he]
    exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  · have miss : sameState e.hash prev.cache a = false := by
      cases hs : sameState e.hash prev.cache a with
      | false => rfl
      | true => exact (hab (iffHit.mp hs).2.symm).elim
    have hd := rebuild_contract e prev a c n ha miss ok unique off
    simp only [prev] at hd
    simp [hd, hab]

theorem retry (e next : Env) (old : State) (a b : Args) (c d : NumClass) (n m : ℕ)
    (ha : resolve a = .integral c n) (hb : resolve b = .integral d m)
    (miss : sameState e.hash old.cache a = false)
    (fail : e.interrupted = true ∨ conflict e.children n = true)
    (ok : next.interrupted = false) (unique : conflict next.children m = false)
    (off : next.children.force = false) :
    let failed := (init e old "bus_create" a).after
    (init next failed "bus_create" b).after.graph = some (drawing m) := by
  rw [miss_draws e old a c n ha miss, (failed_redraw e old a n fail).1]
  exact congrArg (fun r : Result => r.after.graph)
    (rebuild_contract next ⟨invalidate old.cache, none⟩ b d m hb
      (invalidation next.hash old.cache b).2.2 ok unique off)

end Casper.Fixed.BusCreate
