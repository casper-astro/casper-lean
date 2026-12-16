import CasperLean.Candidates

namespace FixedBusDelayClient
open Casper.Fixed Casper.Fixed.BusDelay Casper.HW
open Casper.Fixed.BusScale (num vector)

example (c : Config) (v : BusExpand.Value) (h : Legal c) :
    Contract c v (install c v) := complete c v h

example (c : Config) (v : BusExpand.Value) (h : Legal c) (ins : Inputs) (t : Nat) :
    run (install c v) ins t =
      Casper.Blocks.busDelayDataSampleSpec c.ws c.delay c.enable ins t ::
      (if c.misc then [Casper.Blocks.busDelayClockSample c.delay
        (BusCreate.sample ins (if c.enable then 2 else 1)) t] else []) :=
  all_histories c v h ins t

example (c : Config) (v : BusExpand.Value) (h : Legal c)
    (ins : Inputs) (x : Nat → TV) (n : Nat) (hx : Present c ins x (n+c.delay))
    (hw : (x n).ty.w = c.ws.sum)
    (full : c.enable = true → ∀ q < c.ws.length, ∀ s, n ≤ s → s < n+c.delay →
      Casper.Blocks.busDelayControlHistory ins q s = true) :
    ∃ y, (run (install c v) ins (n+c.delay)).head? = some (some y) ∧
      ∀ j < c.ws.sum, y.bits.testBit j = (x n).bits.testBit j := by
  obtain ⟨y,hy,_,_,bits⟩ := packed_bits c v h ins x n hx hw full
  exact ⟨y,hy,bits⟩

example (c : Config) (v : BusExpand.Value) (h : Legal c) (ins : Inputs) (t : Nat) :
    run (install {c with retime := false} v) ins t = run (install {c with retime := true} v) ins t :=
  (retiming_invariant c v h ins t false).trans (retiming_invariant c v h ins t true).symm

example (e : Context) (s : State) (col cx en m r : Bool) (ok : e.interrupted = false) :
    let a := call (vector (.uint 8) col [.int 3,.int 5]) 2 cx en m r
    let out := init e ⟨expire s.cache,s.graph,vacant⟩ "bus_delay" a vacant
    out.status = .rebuilt ∧
      ∃ g, loaded out.after = some g ∧
        Contract ⟨if cx then [6,10] else [3,5],2,en,m,r⟩ (BusExpand.scalar 2) g := by
  have h := vector_delivery e s (.uint 8) col cx en m r [3,5] 2 (by decide)
    (by simp) (by cases cx <;> simp [Legal]) ok
  obtain ⟨g,hg,hc,_⟩ := h.2.2
  exact ⟨h.1,g,hg,hc⟩

example : resolve [("n_bits",.array .logical 3 1 [.int 1,.int 1,.int 1]),
    ("cmplx",.text "on"),("misc",.text "on"),("reg_retiming",.text "off")] =
    some (some ⟨[2,2,2],some 1,true,true,false⟩) := by decide

example : resolve [("n_bits",.array .single 1 2 [.int 2,.int 7]),
    ("enable",.text "off"),("csp_latency",num 0)] =
    some (some ⟨[2,7],some 0,false,false,true⟩) := by decide

example : resolve [("n_bits",.array .double 2 2 [.int 1,.int 2,.int 3,.int 4])] = none ∧
    resolve [("n_bits",.array .logical 1 2 [.int 1,.int 0])] = none ∧
    resolve [("n_bits",.array .double 1 1 [.other "complex"])] = none ∧
    resolve [("n_bits",.array .double 1 1 [.other "Inf"])] = none ∧
    resolve [("n_bits",.array .double 1 1 [.other "1.5"])] = none ∧
    resolve [("n_bits",.text "8")] = none ∧
    elaborate ⟨[4],some 0,true,true,false⟩ = none ∧
    elaborate ⟨[4],some (-2),false,false,true⟩ = none := by decide

example (e : Context) (s : State) :
    let a := call (num 0) 2 false true true false
    (init e s "bus_delay" a vacant).after = s := by
  apply invalid_no_edit _ _ _ _ rfl (by decide)
  rw [← widths_iff false]
  decide

example (e : Context) (s : State) (l : Int) (ok : e.interrupted = false)
    (guard : e.emptyOK "n_bits" = true) :
    let a := call (.array .double 0 1 []) l true false true true
    let out := init e {s with cache := expire s.cache} "bus_delay" a vacant
    out.status = .cleared ∧ out.after.graph = some ⟨[],[]⟩ ∧
      out.after.children = vacant ∧ loaded out.after = none ∧ out.after.cache = save e.hash e.lib a := by
  have h := cleared_call e {s with cache := expire s.cache} (.array .double 0 1 []) l
    true false true true (Or.inl rfl) (fun _ => guard) ok (expired _ s.cache _)
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩

example (e : Context) (s : State) (ok : e.interrupted = false) :
    let a := call (.text "invalid") (-1) true true false false
    let out := init e {s with cache := expire s.cache} "bus_delay" a vacant
    out.status = .cleared ∧ out.after.graph = some ⟨[],[]⟩ ∧ loaded out.after = none := by
  have h := cleared_call e {s with cache := expire s.cache} (.text "invalid") (-1)
    true true false false (Or.inr rfl) (by intro h; contradiction) ok (expired _ s.cache _)
  exact ⟨h.1,h.2.1,h.2.2.2.1⟩

example (hash : Hash) (a b : Args) (h : a ≠ b) : hit hash (save hash false a) b = false := by
  apply collision_miss
  simp [save,key,h]

example : hit (fun _ => 0) (save (fun _ => 0) false [("n_bits",vector .double true [.int 1,.int 2])])
    [("n_bits",vector .double false [.int 1,.int 2])] = false :=
  typed_miss (fun _ => 0) [] [] "n_bits" .double .double 2 1 1 2 [.int 1,.int 2] [.int 1,.int 2]
    (by decide)

example (e : Context) (s : State) (a : Args) (h : (a.map Prod.fst).Nodup)
    (hg : guarded e a = true) :
    let start := {s with cache := save e.hash false a}
    init e start "bus_delay" a vacant = ⟨.reused,start,[.mask,.guard,.lookup]⟩ :=
  retained _ _ _ _ hg ((saved_hit _ _ _ h).mpr rfl)

example (e : Context) (c : Config) (v : BusExpand.Value) (d z : BusExpand.State)
    (g : Netlist Casper.Blocks.BC) (a b j : Bool) :
    let p := seeded e c v d z g a b j
    let out := update e p c
    out.data.map (fun y => y.2.graph) = some (if a then d.graph else BusExpand.draw (split c.ws)) ∧
    out.control.map BusExpand.State.graph =
      (if c.enable then some (if b then z.graph else BusExpand.draw (controls c.ws.length)) else none) ∧
    out.join.map Prod.snd = some (if j then g else BusCreate.drawing c.ws.length) :=
  (independent_reachable e c v d z g a b j).2.2.2

def u (w x : Nat) : Option TV := some ⟨{w},x⟩
def ins : Inputs := #[#[u 8 0xab,u 8 0xcd,u 8 0xef,u 8 0],#[u 2 2,u 2 1,u 2 0,u 2 3],
  #[u 5 7,u 5 8,u 5 9,u 5 10]]

/-- Independent nibbles advance on different edges. The side channel always advances. -/
example :
    let c : Config := ⟨[4,4],1,true,true,false⟩
    let g := install c (BusExpand.scalar 2)
    run g ins 0 = [u 8 0,u 5 0] ∧ run g ins 1 = [u 8 0xa0,u 5 7] ∧
    run g ins 2 = [u 8 0xad,u 5 8] ∧ run g ins 3 = [u 8 0xad,u 5 9] := by
  intro c g
  have hc : Legal c := by simp [c,Legal]
  unfold g
  rw [all_histories _ _ hc,all_histories _ _ hc,all_histories _ _ hc,all_histories _ _ hc]
  decide

example :
    let c : Config := ⟨[8],0,false,false,true⟩
    run (install c (BusExpand.scalar 2)) ins 1 = [u 8 0xcd] := by
  intro c
  rw [all_histories _ _ (show Legal c by simp [c,Legal])]
  decide

example :
    let c : Config := ⟨[3,5],2,false,true,false⟩
    let xs : Inputs := #[#[u 8 0xab,u 8 0xcd,u 8 0xef],#[u 5 7,u 5 8,u 5 9]]
    run (install c (BusExpand.scalar 2)) xs 2 = [u 8 0xab,u 5 7] := by
  intro c xs
  rw [all_histories _ _ (show Legal c by simp [c,Legal])]
  decide

example (c : Config) (v : BusExpand.Value) (h : Legal c)
    (xs : Inputs) (x : Nat → TV) (t i : Nat) (hi : i < c.ws.length)
    (hx : Present c xs x (t+1)) (en : c.enable = true)
    (low : Casper.Blocks.busDelayControlHistory xs i t = false) :
    observed (install c v) c.ws xs (t+1) i = observed (install c v) c.ws xs t i :=
  hold c v h xs x t i hi hx en low

example (c : Config) (v : BusExpand.Value) (h : Legal c)
    (xs : Inputs) (x : Nat → TV) (i : Nat) (hi : i < c.ws.length) (hx : Present c xs x 0)
    (hp : 0 < c.delay) : observed (install c v) c.ws xs 0 i = some 0 := by
  apply startup c v h xs x 0 i hi hx
  cases c.enable <;> exact hp

example (e : Context) (s : State) (a : Args) (r : Prior) (c : Config)
    (hg : guarded e a = true) (hm : hit e.hash s.cache a = false)
    (hv : resolve a = some (some (describe c))) (hc : Legal c) (ok : e.interrupted = false)
    (coherent : Coherent e s.children c) (ordinary : e.lib = false)
    (hu : (a.map Prod.fst).Nodup) :
    let first := (init e s "bus_delay" a r).after
    (init e first "bus_delay" a r).after = first := by
  dsimp only
  rw [(hot_delivery e s a r c hg hm hv hc ok coherent ordinary hu).1]

end FixedBusDelayClient
