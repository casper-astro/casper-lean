import CasperLean.Candidates

namespace FixedBusMuxClient
open Casper.Fixed Casper.Fixed.BusMux Casper.HW
open Casper.Fixed.BusScale (num vector)
open Casper.Fixed.BusDelay (Inputs)

example (c : Config) (v : Values) (h : Legal c) : Contract c v (install c v) := complete c v h

example (c : Config) (v : Values) (h : Legal c) (ins : Inputs) (t : Nat) :
    run c.n (install c v) ins t = expected c ins t ::
      (if c.misc then [Casper.Blocks.busDelayClockSample c.delay
        (Casper.Blocks.busMuxRaw ins (c.n+1)) t] else []) :=
  all_histories c v h ins t

example : resolve [] = some (some ⟨1,[8,7,3,4],some 0,false⟩) ∧
    resolve library = some none := ⟨default_calls.2.1,default_calls.2.2.2⟩

example : resolve (call (num 0) (.text "invalid") true true (.text "unused")) = some none ∧
    resolve (call (num 1024) (num 8) false false (num 1)) =
      some (some ⟨1024,[8],some 1,false⟩) ∧
    resolve (call (num 1025) (num 8) false false (num 1)) = none ∧
    resolve (call (num (-1)) (num 2) true false (num 0)) = none ∧
    resolve (call (num 1) (num (2^52)) true false (num 0)) =
      some (some ⟨1,[2^53],some 0,false⟩) ∧
    resolve (call (num 1) (num (2^52+1)) true false (num 0)) = none ∧
    resolve (call (num 1) (num (2^53+1)) false false (num 0)) = none := by decide

example : resolve [("n_bits",.array .logical 2 1 [.int 1,.int 1]),("cmplx",.text "on")] =
      some (some ⟨1,[2,2],some 0,false⟩) ∧
    resolve [("n_bits",.array .logical 1 2 [.int 1,.int 0])] = none ∧
    resolve [("n_bits",.array .double 2 2 [.int 1,.int 2,.int 3,.int 4])] = none ∧
    resolve [("n_bits",.array .double 1 0 [])] = none ∧
    resolve [("n_bits",.array .double 1 1 [.other "Inf"])] = none ∧
    resolve [("n_inputs",.array .single 1 1 [.other "fraction"])] = none ∧
    resolve [("n_inputs",.text "1")] = none ∧
    resolve [("n_bits",.text "8")] = none ∧
    elaborate ⟨1,[8],some (-1),false⟩ = none := by decide

example (e : Context) (s : State) (a : Args) (r : Prior) (hm : resolve a = none) :
    (init e s "bus_mux" a r).after = s := invalid_no_edit e s a r hm

example (e : Context) (s : State) (r : Prior) (a : Args) (p : Plan)
    (hg : guarded e a = true) (hm : hit e.hash s.cache a = false)
    (hv : resolve a = some (some p)) (hf : e.interrupted = true ∨ elaborate p = none) :
    (init e s "bus_mux" a r).after.cache.state = none := by
  rw [redraw_failure _ _ _ _ _ hg hm hv hf]; rfl

example (hash : Hash) (a b : Args) (h : a ≠ b) : hit hash (save hash false a) b = false := by
  apply collision_miss
  simp [save,key,h]

example : hit (fun _ => 0) (save (fun _ => 0) false [("n_bits",vector .double true [.int 1,.int 2])])
    [("n_bits",vector .double false [.int 1,.int 2])] = false :=
  typed_miss (fun _ => 0) [] [] "n_bits" .double .double 2 1 1 2 [.int 1,.int 2] [.int 1,.int 2]
    (by decide)

example :
    cellForm [("misc",.text "on"),("misc",.text "off"),("misc",num 1)] =
      [("misc",.text "on"),("misc",.text "off"),("misc",num 1)] :=
  (cell_values "misc" "on" 1 1 [] []).2

example (hash : Hash) (a : Args) :
    let old := save hash false a
    hit hash {old with cell := some (defaults.set 4 ("misc",.text "on"))} a = false ∧
    hit hash {old with cell := some (defaults.set 4 ("misc",num 1))} a = false :=
  misc_default_miss hash (save hash false a) a

example (c : Char) (h : c.toNat < 65536) :
    charRow (String.singleton c) = .array .double 1 1 [.int c.toNat] :=
  (character_codepoint c).1 h

example (a b : Char) (ha : a.toNat < 65536) (hb : b.toNat < 65536) :
    charRow (String.ofList [a,b]) = .array .double 1 2 [.int a.toNat,.int b.toNat] := by
  have hn : String.ofList [a,b] ≠ "" := by
    intro h
    have bad := congrArg String.toList h
    simp at bad
  rw [character_row]
  simp only [String.isEmpty_iff,hn,↓reduceIte,String.toList_ofList,List.flatMap_cons,List.flatMap_nil,
    (character_codepoint a).1 ha,(character_codepoint b).1 hb]
  rfl

example : charRow "O" = .array .double 1 1 [.int 79] ∧
    charRow "o" = .array .double 1 1 [.int 111] ∧ charRow "OFF" ≠ charRow "off" :=
  ⟨character_codes.1,character_codes.2.1,character_codes.2.2.2.2.1⟩

example (hash : Hash) (a : Args) :
    let old := save hash false a
    hit hash {old with cell := some (defaults.set 4 ("misc",.text "OFF"))} a = false ∧
    hit hash {old with cell := some (defaults.set 3 ("cmplx",.text "OFF"))} a = false :=
  parent_case_miss hash (save hash false a) a

example (e : Context) (c : Config) (v : BusExpand.Value) (d z : BusExpand.State) (i : Nat) :
    let x := BusExpand.defaults.set 5 ("outputToWorkspace",.text "OFF")
    let y := BusExpand.defaults.set 7 ("outputToModelAsWell",.text "OFF")
    let p := withCells e c v d z x y
    let q := withCells e c v d z y x
    dataHit e p c i = false ∧ controlHit e p c = false ∧
      dataHit e q c i = false ∧ controlHit e q c = false :=
  expander_case_miss e c v d z i

-- Direct evaluation also tests the cache with all the other fields intact.
example :
    let hash : Hash := fun _ => 0
    let old := save hash false []
    hit hash old [] = true ∧
    hit hash {old with cell := some (defaults.set 4 ("misc",.text "OFF"))} [] = false ∧
    hit hash {old with cell := some (defaults.set 4 ("misc",.text "on"))} [] = false ∧
    hit hash {old with cell := some (defaults.set 4 ("misc",num 1))} [] = false := by decide

example (hash : Hash) (a : Args) (h : (a.map Prod.fst).Nodup) :
    hit hash {save hash false a with cell := some (defaults.set 4
      ("misc",.array (.uint 8) 1 3 [.int 111,.int 102,.int 102]))} a = true := by
  rw [misc_default_codes hash (save hash false a)]
  exact (saved_hit _ _ _ h).mpr rfl

example (hash : BusExpand.Hash) (k : BusExpand.Cache) (a : BusExpand.Args)
    (h : k.parameterCell = some BusExpand.defaults) :
    expandExact hash k a = BusExpand.sameExact hash k a := canonical_bridge hash k a h

example : childCell [("flag",.array .logical .row [.int 1]),("tag",.text "off"),
      ("nan",.array .single .row [.other "NaN"])] =
    childCell [("flag",BusExpand.scalar 1),("tag",.array (.uint 8) .row [.int 111,.int 102,.int 102]),
      ("nan",.array .double .row [.other "NaN"])] := child_isequaln.1

example (e : Context) (c : Config) (v : BusExpand.Value) (d z : BusExpand.State)
    (i : Nat) (hi : i < c.n) (hb : fan c ≠ 1) :
    let x := BusExpand.defaults.set 1 ("outputNum",.array (.uint 8) .row [.int 2])
    let p : Prior := ⟨fun _ => some (v,{d with cache :=
      {BusExpand.save e.eh false (BusDelay.dataArgs c.ws v) with parameterCell := some x}}),
      some {z with cache := {BusExpand.save e.eh false (selArgs c) with parameterCell := some x}},
      none⟩
    dataHit e p c i = true ∧ controlHit e p c = true :=
  outputNum_hits e c v d z i hi hb

example (e : Context) (c : Config) (v : BusExpand.Value) (d z : BusExpand.State) (i : Nat) :
    let x := BusExpand.defaults.set 1 ("outputNum",.array (.uint 8) .row [.int 3])
    let p := withCells e c v d z x x
    dataHit e p c i = false ∧ controlHit e p c = false :=
  outputNum_misses e c v d z i 3 (by decide)

example (e : Context) (c : Config) (v : BusExpand.Value) (d z : BusExpand.State)
    (i : Nat) (hi : i < c.n) (hb : fan c ≠ 1) :
    let x := BusExpand.defaults.set 1 ("outputNum",.array (.uint 8) .row [.int 2])
    let y := BusExpand.defaults.set 1 ("outputNum",.array (.uint 8) .row [.int 3])
    let p := withCells e c v d z x y
    let q := withCells e c v d z y x
    dataHit e p c i = true ∧ controlHit e p c = false ∧
      dataHit e q c i = false ∧ controlHit e q c = true := by
  intro x y p q
  have hp := expander_cells e c v d z x y i
  have hq := expander_cells e c v d z y x i
  have yes := (outputNum_test (.uint 8) 2).mpr rfl
  have no := mt (outputNum_test (.uint 8) 3).mp (by decide)
  exact ⟨hp.1.mpr ⟨hi,yes⟩,Bool.eq_false_iff.mpr fun h => no (hp.2.mp h).2,
    Bool.eq_false_iff.mpr fun h => no (hq.1.mp h).2,hq.2.mpr ⟨hb,yes⟩⟩

example (hash : BusExpand.Hash) (a : BusExpand.Args) :
    let x := BusExpand.defaults.set 1 ("outputNum",.array (.uint 8) .row [.int 2])
    expandExact hash {BusExpand.save hash false a with
      parameterCell := some x, snapshot := some ⟨x,a⟩} a = false := outputNum_snapshot_miss hash a

example (e : Context) (s : State) (a : Args) (h : (a.map Prod.fst).Nodup)
    (hg : guarded e a = true) :
    let start := {s with cache := save e.hash false a}
    init e start "bus_mux" a vacant = ⟨.reused,start,[.mask,.guard,.lookup]⟩ :=
  retained _ _ _ _ hg ((saved_hit _ _ _ h).mpr rfl)

example (e : Context) (c : Config) (v : Values) (d : Nat → BusExpand.State) (z : BusExpand.State)
    (g : Netlist Casper.Blocks.BC) (a : Nat → Bool) (b j : Bool) (i : Nat) :
    let p := seeded e c v d z g a b j
    dataHit e p c i = (decide (i < c.n) && a i) ∧ controlHit e p c = (!bypass c && b) ∧
      joinHit e p c = j := by
  have h := independent_reachable e c v d z g a b j i
  exact ⟨h.1,h.2.1,h.2.2.1⟩

example (e : Context) (s : State) (ok : e.interrupted = false) (cx m col : Bool) (l : Nat) :
    let a := call (num 1) (vector (.uint 8) col [.int 3]) cx m (num l)
    let z := init e ⟨expire s.cache,s.graph,vacant⟩ "bus_mux" a vacant
    z.status = .rebuilt ∧ z.after.children.control = none ∧
      ∃ g, loaded z.after = some g ∧ (Id.term,Block.terminator) ∈ g.parent.nodes := by
  have h := singleton_fixed e s .double (.uint 8) col cx m 3 l (by decide)
    (by cases cx <;> decide) ok
  obtain ⟨g,hg,ht,_⟩ := h.2.2
  exact ⟨h.1,h.2.1,g,hg,ht⟩

example (c : Config) (v : Values) (h : Legal c) (x y : Inputs) (t : Nat)
    (hn : c.n = 1) (hw : c.ws.length = 1)
    (same : ∀ u ≤ t, Casper.Blocks.busMuxRaw x 1 u = Casper.Blocks.busMuxRaw y 1 u) :
    data c.n (install c v) x t = data c.n (install c v) y t :=
  selector_irrelevant _ _ h hn hw _ _ _ same

def u (w x : Nat) : Option TV := some ⟨{w},x⟩
def fresh : Values := fun _ => BusExpand.scalar 2

/-- A disconnected selector has no influence on either singleton route. -/
example :
    let xs : Inputs := #[#[],#[u 8 0xab,u 8 0xcd,u 8 0xef],#[u 5 7,u 5 8,u 5 9]]
    let c : Config := ⟨1,[8],2,true⟩
    run 1 (install c fresh) xs 0 = [u 8 0,u 5 0] ∧
    run 1 (install c fresh) xs 2 = [u 8 0xab,u 5 7] ∧
    run 1 (install ⟨1,[8],0,false⟩ fresh) xs 1 = [u 8 0xcd] := by
  intro xs c
  have hc : Legal c := by simp [c,Legal]
  change run c.n _ _ _ = _ ∧ run c.n _ _ _ = _ ∧ run (Config.n ⟨1,[8],0,false⟩) _ _ _ = _
  rw [all_histories _ _ hc,all_histories _ _ hc,
    all_histories _ _ (show Legal ⟨1,[8],0,false⟩ by simp [Legal])]
  decide

example :
    let c : Config := ⟨1,[3,5],0,false⟩
    let xs : Inputs := #[#[u 1 0,u 1 1],#[u 8 0xab,u 8 0xab]]
    run c.n (install c fresh) xs 0 = [u 5 5] ∧ run c.n (install c fresh) xs 1 = [u 5 11] := by
  intro c xs
  have hc : Legal c := by simp [c,Legal]
  rw [all_histories _ _ hc,all_histories _ _ hc]
  decide

example :
    let c : Config := ⟨2,[4,4],1,true⟩
    let xs : Inputs := #[#[u 2 1,u 2 2,u 2 3,u 2 0],#[u 8 0xab,u 8 0xcd,u 8 0xef,u 8 0],
      #[u 8 0x12,u 8 0x34,u 8 0x56,u 8 0x78],#[u 5 7,u 5 8,u 5 9,u 5 10]]
    let g := install c fresh
    run c.n g xs 0 = [u 8 0,u 5 0] ∧ run c.n g xs 1 = [u 8 0xa2,u 5 7] ∧
    run c.n g xs 2 = [u 8 0x3d,u 5 8] ∧ run c.n g xs 3 = [u 8 0x56,u 5 9] := by
  intro c xs g
  have hc : Legal c := by simp [c,Legal]
  unfold g
  rw [all_histories _ _ hc,all_histories _ _ hc,all_histories _ _ hc,all_histories _ _ hc]
  decide

example :
    let c : Config := ⟨3,[4],1,true⟩
    let xs : Inputs := #[#[u 2 0,u 2 3],#[u 4 1,u 4 2],#[u 4 3,u 4 4],#[u 4 5,u 4 6],#[u 5 7,u 5 8]]
    run c.n (install c fresh) xs 1 = [none,u 5 7] := by
  intro c xs
  rw [all_histories _ _ (show Legal c by simp [c,Legal])]
  decide

end FixedBusMuxClient
