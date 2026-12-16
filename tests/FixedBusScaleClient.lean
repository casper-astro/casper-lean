import CasperLean.Candidates

namespace FixedBusScaleClient
open Casper.Fixed
open Casper.Fixed.BusScale Casper.HW
open Casper.Fixed.BusExpand (Sample Word)

example (c : Config) (v : Casper.Fixed.BusExpand.Value) (h : Legal c) :
    Contract c v (install c v) := complete c v h

example (c : Config) (v : Casper.Fixed.BusExpand.Value) (h : Legal c)
    (xs : Nat → Sample) (side : Nat → Option TV) (t : Nat) :
    run (install c v) xs side t =
      expected c.lanes (xs t) :: (if c.misc then [side t] else []) :=
  all_histories c v h xs side t

example (e : Context) (old : State) (a : Args) (r : Prior) (p : Plan) (c : Config)
    (hv : validated e "bus_scale" a = some (some p)) (miss : hit e.hash old.cache a = false)
    (ok : e.interrupted = false) (legal : elaborate p = some c) (hc : Coherent e old.children c) :
    describe c = p ∧ ∃ g, loaded (init e old "bus_scale" a r).after = some g ∧
      Contract c (inherited old.children) g := delivery _ _ _ _ _ _ _ hv miss ok legal hc

example : resolve [("type_in", vector (.uint 8) true [.int 1,.int 9])] = none := by decide

example : resolve [("n_bits_in",vector .double true [.int 3,.int 4]),
    ("bin_pt_in",num 0), ("cmplx",.cells 1 1 ["on"]),
    ("scale_factor",vector (.sint 8) true [.int (-1),.int 2])] =
    some (some ⟨[3,3,4,4],[0,0,0,0],List.replicate 4 (.int 1),.sint 8,
      [.int (-1),.int (-1),.int 2,.int 2],true⟩) := by decide

example (hash : Hash) (a b : Args) (h : a ≠ b) :
    hit hash (save hash false a) b = false := by
  apply collision_miss
  simp [save,key,h]

example (e : Context) (c : Config) (s : BusExpand.State) :
    let v := BusExpand.scalar 7
    let previous := {s with cache := BusExpand.invalidate s.cache}
    let p : Prior := ⟨some (v,previous),none⟩
    ∃ next, (update e p c).expand = some (v,next) ∧
      BusExpand.findKey "outputNum" next.cache.parameters = some (BusExpand.scalar 7) := by
  intro v previous p
  obtain ⟨next,h,_,saved⟩ := (inherited_redraw e p c v previous rfl
    (BusExpand.invalidated_miss e.eh s.cache _).1).2
  exact ⟨next,h,saved⟩

example (e : Context) (c : Config) (s : BusExpand.State) :
    let v := BusExpand.scalar 7
    let args := expandArgs (describe c) v
    let saved := {s with cache := BusExpand.save e.eh false args}
    let p : Prior := ⟨some (v,saved),none⟩
    splitHit e p c = true ∧ (update e p c).expand = some (v,saved) := by
  intro v args saved p
  have h := expand_without_create e c v saved
    (BusExpand.saved_hit e.eh args (by simp [args,expandArgs]))
  exact ⟨h.1,h.2.2.1⟩

example (e : Context) (c : Config) (g : Netlist Casper.Blocks.BC) :
    let args := createArgs c.lanes.length
    let saved := BusCreate.save e.ch false args
    let p : Prior := ⟨none,some (saved,g)⟩
    joinHit e p c = true ∧ splitHit e p c = false ∧
      (update e p c).create = some (saved,g) := by
  intro args saved p
  have h := create_without_expand e c saved g
    ((BusCreate.save_exact e.ch false args args).2.mpr ⟨rfl,rfl⟩)
  exact ⟨h.1,h.2.1,h.2.2.1⟩

example (e : Context) (old : Cache) :
    let a := [("n_bits_in",num 4),("bin_pt_in",num 0),("type_in",num 0),
      ("scale_factor",num 1),("misc",Value.text "off")]
    (init {e with interrupted := false} ⟨expire old,none,⟨none,none⟩⟩
      "bus_scale" a ⟨none,none⟩).status = .rebuilt :=
  (nonempty_reachable e old).2.2.1

example (e : Context) (old : Cache) :
    let ctx := {e with interrupted := false}
    let a := [("n_bits_in",vector .double true [.int 4,.int 1]),("bin_pt_in",num 0),
      ("type_in",vector .double true [.int 1,.int 2]),("cmplx",Value.text "on"),
      ("scale_factor",vector (.sint 8) true [.int (-1),.int 1]),("misc",Value.text "on")]
    let result := init ctx ⟨expire old,none,⟨none,none⟩⟩ "bus_scale" a ⟨none,none⟩
    validated ctx "bus_scale" a = some (some ⟨[4,4,1,1],[0,0,0,0],
      [.int 1,.int 1,.int 2,.int 2],.sint 8,[.int (-1),.int (-1),.int 1,.int 1],true⟩) ∧
      result.status = .rebuilt ∧ result.after.cache = save ctx.hash ctx.lib a := by
  have h := complex_reachable e old
  exact ⟨h.1,h.2.2.1,h.2.2.2.2⟩

example (e : Context) (old : Cache) :
    let ctx := {e with interrupted := false, emptyOK := fun _ => true}
    let start : State := ⟨expire old,none,⟨none,none⟩⟩
    (init ctx start "bus_scale" library ⟨none,none⟩).status = .cleared := by
  intro ctx start
  have hv := (validation_admitted ctx library (by intros; rfl)).trans initializer_default.2
  rw [empty_redraw ctx start _ _ _ hv (expired _ old library).2 rfl]

example (l : Casper.Fixed.BusExpand.Lane) (bits : Nat) (f : Int) :
    decode l bits (l.bp - f) = decode l bits l.bp * (2 : ℚ)^f := power_law l bits f

example : decode ⟨4,1,.signed⟩ 13 (-1) = -6 := by
  rw [signed_decode]
  norm_num

example : decode ⟨4,1,.unsigned⟩ 13 (-1) = 26 := by
  rw [unsigned_decode]
  norm_num

example (bits : Nat) (bp : Int) :
    decode ⟨1,0,.boolean⟩ bits bp = decode ⟨1,0,.unsigned⟩ bits bp :=
  (boolean_decode 1 bits 0 bp).trans (unsigned_decode 1 bits 0 bp).symm

example : decode ⟨1,0,.boolean⟩ 1 (-1) = 2 := boolean_one

end FixedBusScaleClient
