import CasperLean.Candidates

namespace FixedBusRelationalClient
open Casper.Fixed Casper.Fixed.BusRelational Casper.HW Casper.Blocks
open Casper.Fixed.BusScale (num vector)
open Casper.Fixed.BusDelay (Inputs)

example (c : Config) (v : Counts) (h : Legal c) : Contract c v (install c v) := complete c v h

example (e : Context) (s : State) (a bad : Args) (r : Prior) (c : Config)
    (reject : resolve bad = none) (hv : resolve a = some (some (describe c))) (hc : Legal c)
    (hg : guarded e a = true) (hm : hit e.hash s.cache a = false) (ok : e.interrupted = false)
    (coherent : Coherent e s.children c) (ordinary : e.lib = false) :
    let first := (init e s "bus_relational" a r).after
    let err := init e first "bus_relational" bad r
    err.after = first ∧ ∃ g, loaded (init e err.after "bus_relational" a r).after = some g ∧
      Contract c (counts s.children) g := by
  have result := restored_delivery e s a bad r c reject hv hc hg hm ok coherent ordinary
  exact ⟨result.2.1,result.2.2.2⟩

example (e : Context) (s : State) (ca cb : Triple BusExpand.Class) (da db : Triple Bool)
    (c : Config) (h : Legal c) (ok : e.interrupted = false) :
    let cold : State := ⟨expire s.cache,s.graph,vacant⟩
    let z := init e cold "bus_relational" (rawCall c ca cb da db) vacant
    z.status = .rebuilt ∧ ∃ g, loaded z.after = some g ∧
      Contract c (BusExpand.scalar 2,BusExpand.scalar 2) g := by
  obtain ⟨hs,_,g,hg,hc,_⟩ := vector_delivery e s c h ca cb da db ok
  exact ⟨hs,g,hg,hc⟩

example (e : Context) (s : State) (r : Prior) (k : Bool) :
    let good : Raw := ⟨num 8,num 0,num 1⟩
    let bad : Raw := ⟨vector .double true [.int 2,.int 1],num 0,vector .double false [.int 0,.int 9]⟩
    let args := call (if k then good else bad) (if k then bad else good) true true "a>b" (num 1)
    init e s "bus_relational" args r = ⟨.rejected,s,[.mask,.read,.validate]⟩ := by
  cases k <;> apply invalid_preserved <;> decide

example (e : Context) (s : State) (r : Prior) (k : Bool) :
    let two : Raw := ⟨vector .double true [.int 2,.int 1],num 0,num 1⟩
    let three : Raw := ⟨num 2,vector .double false [.int 0,.int 1,.int 0],num 0⟩
    let args := call (if k then two else three) (if k then three else two) false false "a=b" (num 0)
    init e s "bus_relational" args r = ⟨.rejected,s,[.mask,.read,.validate]⟩ := by
  cases k <;> apply invalid_preserved <;> decide

example (hash : Hash) (k : String) (xs : List BusExpand.Scalar) (h : 1 < xs.length) :
    hit hash (save hash false [(k,vector .double false xs)]) [(k,vector .double true xs)] = false :=
  column_miss hash [] [] k .double xs h

example (hash : Hash) (a b : Args) :
    hit hash (save hash false a) b = true ↔ a = b := saved_hit hash a b

example (e : Context) (c : Config) (v : Counts) (x y z : BusExpand.State)
    (g : Netlist BC) (a b en j : Bool) :
    let p := seeded e c v x y z g a b en j
    dataHit e p.a c.a = a ∧ dataHit e p.b c.b = b ∧
      controlHit e p c = (c.enable && en) ∧ joinHit e p c = j := by
  obtain ⟨ha,hb,he,hj,_⟩ := independent_reachable e c v x y z g a b en j
  exact ⟨ha,hb,he,hj⟩

example (c : Config) (v : Counts) (h : Legal c) (ins : Inputs) (t : Nat) :
    run (install c v) ins t =
      busRelationalDataSample (spec c h) (params c) ins t ::
      (if c.misc then [busDelayClockSample c.delay (BusCreate.sample ins (if c.enable then 3 else 2)) t]
       else []) := all_histories c v h ins t

example (c : Config) (v : Counts) (h : Legal c) (ins : Inputs) (q t : Nat) (hq : q < c.n)
    (he : c.enable = true) (hl : 0 < c.delay) (stall : busRelationalEnableEvent ins q t = false) :
    routed (install c v) ins q (t+1) = routed (install c v) ins q t :=
  hold c v h ins q t hq he hl stall

-- The nested class can change while the typed snapshot still carries double(2).
example (e : Context) (ls : List BusExpand.Lane) (s : BusExpand.State) :
    let v := BusExpand.scalar 2
    let a := dataArgs (encode ls) v
    let cell := BusExpand.defaults.set 1 ("outputNum",.array .single .row [.int 2])
    let k := {expandSave e.eh false a with parameterCell := some cell}
    let p : DataChild := some (v,{s with cache := k})
    dataHit e p ls = true ∧ updateData e p ls = p ∧
      expandHit e.eh {k with snapshot := some ⟨cell,a⟩} a = false := by
  intro v a cell k p
  exact ⟨(retyped_data e ls v s).1,(retyped_data e ls v s).2,
    (cell_vs_snapshot e.eh a (by simp [a,dataArgs])).2.2.2⟩

-- The same class change in parameters.outputNum fails the outer class guard.
example (hash : BusExpand.Hash) :
    let a : BusExpand.Args := [("outputNum",BusExpand.scalar 2)]
    let k := {expandSave hash false a with
      parameters := [("outputNum",.array .single .row [.int 2])]}
    expandHit hash k a = false := by
  intro a k
  exact outer_class_miss hash k a "outputNum" .double .single .row .row
    [.int 2] [.int 2] (by decide) rfl (by decide)

example (e : Context) (c : Config) (s : BusExpand.State) (p : Prior) :
    let k := retyped e.eh (BusDelay.controlArgs c.n)
    let old := {p with control := some {s with cache := k}}
    controlHit e old c = c.enable ∧
      (update e old c).control = if c.enable then old.control else none :=
  retyped_control e c s p

example :
    cellView [("value",.array .single .row [.other "NaN",.int 1]),
      ("flag",.array .logical .row [.int 1])] =
    cellView [("value",.array .double .row [.other "NaN",.int 1]),
      ("flag",.array (.uint 8) .row [.int 1])] := by decide

-- Character conversion covers control codes, the full BMP and surrogate pairs.
example (c : Char) : readUnits (charUnits c) = c.toNat := char_code c

example (c : Char) (h : c.toNat < 65536) : charUnits c = [.int c.toNat] := by
  rw [char_units_exact,ite_eq_left h]

example : charUnits (Char.ofNat 65536) = [.int 55296,.int 56320] :=
  utf16_boundaries.2.1

example (s : String) : (cellItem (.text s)).2 = s.toList.flatMap charUnits := by
  rw [text_units]

example :
    cellItem (.text "\x02") = cellItem (BusExpand.scalar 2) ∧ charUnits 'O' ≠ charUnits 'o' ∧
    cellView [("x",.text "OFF")] ≠ cellView [("x",.text "off")] :=
  ⟨character_cases.2.1,character_cases.2.2.1,character_cases.2.2.2⟩

example (c d : BusExpand.Class) (xs ys : List BusExpand.Scalar) :
    cellItem (.array c .row xs) = cellItem (.array d .column ys) ↔ xs = ys ∧ xs.length = 1 :=
  row_column_iff c d xs ys

example : cellView [("x",.array .double .row [.int 1,.int 2])] ≠
    cellView [("x",.array .double .column [.int 1,.int 2])] := distinct_vectors.1

example (hash : BusExpand.Hash) (x : BusExpand.Scalar) (c : BusExpand.Class) :
    let col : BusExpand.Args := [("outputNum",.array c .column [x])]
    let row : BusExpand.Args := [("outputNum",.array c .row [x])]
    expandHit hash (expandSave hash false row) col = true ∧
      expandHit hash (expandSave hash false col) row = true := by
  obtain ⟨_,forward,back,_⟩ := singleton_key hash x c
  exact ⟨forward,back⟩

example (hash : BusExpand.Hash) (a : BusExpand.Args) (h : (a.map Prod.fst).Nodup) :
    let test := fun v => expandHit hash {expandSave hash false a with
      parameterCell := some (BusExpand.defaults.set 1 ("outputNum",v))} a
    test (.array .single .column [.int 2]) = true ∧
    test (.array .double .column [.int 2]) = true ∧ test (.text "\x02") = true :=
  scalar_hits hash a h

example (e : Context) (s : State) (ok : e.interrupted = false) :
    let check := fun v =>
      let p := staleWith e v
      dataHit e p.a byteEquality.a = true ∧ ¬ Coherent e p byteEquality ∧
        byteRun e s p = some [some ⟨{w := 1},0⟩]
    check (.array .single .column [.int 2]) ∧ check (.array .double .column [.int 2]) ∧
      check (.text "\x02") ∧ byteRun e s vacant = some [some ⟨{w := 1},1⟩] := by
  obtain ⟨x,y,z,fresh⟩ := scalar_reuse e s ok
  exact ⟨⟨x.1,x.2.2⟩,⟨y.1,y.2.2⟩,⟨z.1,z.2.2⟩,fresh⟩

-- Both raw inputs are 0xFF. The cache hit retains a signed left operand.
example (e : Context) (s : State) (ok : e.interrupted = false) :
    dataHit e (staleSigned e).a byteEquality.a = true ∧
    ¬ Coherent e (staleSigned e) byteEquality ∧
    byteRun e s (staleSigned e) = some [some ⟨{w := 1},0⟩] ∧
    byteRun e s vacant = some [some ⟨{w := 1},1⟩] :=
  ⟨(stale_retained e).1,(stale_retained e).2.2,stale_result e s ok⟩

-- Empty library defaults clear every child on a miss. A retained graph is untouched.
example (e : Context) (s : State) (r : Prior) (hg : guarded e library = true)
    (ok : e.interrupted = false) :
    let z := init e s "bus_relational" library r
    if hit e.hash s.cache library then z.status = .reused ∧ z.after = s
    else z.status = .cleared ∧ z.after.children = vacant ∧ z.after.graph = some ⟨[],[]⟩ := by
  dsimp only
  cases h : hit e.hash s.cache library with
  | true => rw [retained _ _ _ _ _ default_calls.2 hg h]; exact ⟨rfl,rfl⟩
  | false => rw [empty_redraw _ _ _ _ default_calls.2 hg h ok]; exact ⟨rfl,rfl,rfl⟩

example (e f : Context) (s : State) (a bad : Args) (r : Prior) (c : Config)
    (stop : (init e s "bus_relational" bad r).status = .failed)
    (hv : resolve a = some (some (describe c))) (hc : Legal c)
    (hg : guarded f a = true) (ok : f.interrupted = false) :
    let residual := (init e s "bus_relational" bad r).after
    hit f.hash residual.cache a = false ∧
      (init f residual "bus_relational" a r).status = .rebuilt := by
  refine ⟨(failed _ _ _ _ _ stop).2.2.2 _ _,?_⟩
  rw [retry e f s bad a r c stop hv hc hg ok]
  rfl

example (c : Config) (v : Counts) (h : Legal c) (ins : Inputs) (i t : Nat) (hi : i < c.n)
    (hz : c.delay = 0) : routed (install c v) ins i t = comparison c h ins i t :=
  zero_latency c v h ins i t hi hz

example (c : Config) (v : Counts) (h : Legal c) (q : Nat) (hq : q < c.n)
    (x y : Option TV) :
    let g := install c v
    (∃ a, (BusExpand.cycle g.a (BusDelay.word x))[q%c.a.length]? =
      some (.model (q%c.a.length+1),a)) ∧
    (∃ b, (BusExpand.cycle g.b (BusDelay.word y))[q%c.b.length]? =
      some (.model (q%c.b.length+1),b)) :=
  (no_omitted_ports c v h q hq x y).2.2

private def u (w b : Nat) : Option TV := some ⟨{w},b⟩
private def counts2 : Counts := (BusExpand.scalar 2,BusExpand.scalar 2)
private def mixedConfig (r : BusRelation) : Config :=
  ⟨[⟨3,1,.signed⟩,⟨1,0,.boolean⟩],[⟨2,0,.unsigned⟩],r,0,false,false⟩

-- 111 | 1 as two packed lanes gives signed -1/2 and Boolean 1 against scalar 1.
example (r : BusRelation) :
    run (install (mixedConfig r) counts2) #[#[u 4 15],#[u 2 1]] 0 =
      [u 2 (match r with | .eq => 1 | .ne => 2 | .lt => 2 | .gt => 0 | .le => 3 | .ge => 1)] := by
  cases r <;> rw [all_histories _ _ (by decide)] <;> decide

-- Operand A broadcasts. Only the high lane advances on the first edge.
example (t : Nat) (ht : t < 3) :
    let c : Config := ⟨[⟨1,0,.boolean⟩],[⟨2,0,.unsigned⟩,⟨2,0,.unsigned⟩],.eq,1,true,true⟩
    let xs : Inputs := #[#[u 1 1,u 1 1,u 1 0],#[u 4 4,u 4 1,u 4 0],
      #[u 2 2,u 2 1,u 2 0],#[u 4 7,u 4 8,u 4 9]]
    run (install c counts2) xs t =
      [u 2 (if t = 0 then 0 else if t = 1 then 2 else 3),u 4 (if t = 0 then 0 else t+6)] := by
  intro c xs
  rw [all_histories _ _ (show Legal c by decide)]
  interval_cases t <;> decide

example :
    let c : Config := ⟨[⟨3,1,.signed⟩],[⟨3,0,.unsigned⟩],.lt,2,false,true⟩
    let xs : Inputs := #[#[u 3 7,none,u 3 2],#[u 3 0,none,u 3 0],#[u 4 7,none,u 4 9]]
    run (install c counts2) xs 2 = [u 1 1,u 4 7] := by
  intro c xs
  rw [all_histories _ _ (show Legal c by decide)]
  decide

end FixedBusRelationalClient
