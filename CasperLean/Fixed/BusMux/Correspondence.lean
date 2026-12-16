import CasperLean.Fixed.BusMux.Contract
import CasperLean.Fixed.BusMux.Timing

namespace Casper.Fixed.BusMux
open BusExpand (Class Scalar)
open BusScale (num vector on empty)
open Casper.HW Casper.Blocks

theorem guard_call (e : Context) (n w l : Value) (cx m : Bool) :
    guarded e (call n w cx m l) = true ↔
      (empty n = true → e.emptyOK "n_inputs" = true) ∧
      (empty w = true → e.emptyOK "n_bits" = true) ∧
      (empty l = true → e.emptyOK "mux_latency" = true) := by
  cases cx <;> cases m <;> simp [guard_iff,call,empty]

theorem call_resolves (cn cw : Class) (col cx m : Bool) (n : Nat) (ws : List Nat) (l : Value)
    (hn : 0 < n) (hb : n ≤ 1024) (hw : ws ≠ []) (hl : ws.length ≤ 1024)
    (hp : ∀ w ∈ ws, 0 < w) (hs : (scaled cx ws).sum ≤ 2^53) :
    resolve (call (.array cn 1 1 [.int n]) (vector cw col (ws.map fun w : Nat => .int w)) cx m l) =
      some (some ⟨n,scaled cx ws,BusDelay.latency l,m⟩) := by
  let a := call (.array cn 1 1 [.int n]) (vector cw col (ws.map fun w : Nat => .int w)) cx m l
  have hc : count (get a "n_inputs") = some n := (count_iff _ _).mpr ⟨cn,rfl⟩
  have hv : widths (get a "n_bits") = some ws := by
    apply (widths_iff _ _).mpr
    refine ⟨?_,hw,hp⟩
    change ∃ _ _ _, vector cw col _ = _ ∧ _
    cases col <;> exact ⟨cw,_,_,rfl,by simp⟩
  have hc' : on (get a "cmplx") = cx := by cases cx <;> rfl
  have hm : on (get a "misc") = m := by cases m <;> rfl
  apply (active_iff a _).mpr
  refine ⟨n,ws,⟨hc,hn,hb,hv,hl,by rw [hc']; exact hs⟩,?_⟩
  rw [hc',hm]
  rfl

theorem cleared_call (e : Context) (s : State) (cls : Class) (w l : Value) (cx m : Bool)
    (hg : guarded e (call (.array cls 1 1 [.int 0]) w cx m l) = true)
    (hm : hit e.hash s.cache (call (.array cls 1 1 [.int 0]) w cx m l) = false)
    (ok : e.interrupted = false) :
    let a := call (.array cls 1 1 [.int 0]) w cx m l
    init e s "bus_mux" a vacant = ⟨.cleared,⟨save e.hash e.lib a,some ⟨[],[]⟩,vacant⟩,
      [.mask,.guard,.lookup,.read,.validate,.munge,.expire,.deleteLines,.clean,.store]⟩ :=
  empty_redraw _ _ _ _ hg hm rfl ok

theorem refused_limits (e : Context) (s : State) (r : Prior) (a : Args)
    (n : Nat) (ws : List Nat) (hn : count (get a "n_inputs") = some n) (ha : 0 < n)
    (hw : widths (get a "n_bits") = some ws)
    (bad : 1024 < n ∨ 1024 < ws.length ∨ 2^53 < (scaled (on (get a "cmplx")) ws).sum) :
    resolve a = none ∧ (init e s "bus_mux" a r).after = s := by
  have he : resolve a = none := by
    rw [rejected_iff]
    refine ⟨by simp [hn,ha.ne'],?_⟩
    rintro ⟨n',ws',h,hv,hb,h',hl,hs⟩
    rw [hn] at h
    rw [hw] at h'
    obtain rfl := Option.some.inj h
    obtain rfl := Option.some.inj h'
    omega
  exact ⟨he,invalid_no_edit _ _ _ _ he⟩

theorem vector_delivery (e : Context) (s : State) (cn cw : Class) (col cx m : Bool)
    (n : Nat) (ws : List Nat) (l : Nat)
    (hn : 0 < n) (hb : n ≤ 1024) (hw : ws ≠ []) (hl : ws.length ≤ 1024)
    (hp : ∀ w ∈ ws, 0 < w) (hs : (scaled cx ws).sum ≤ 2^53) (ok : e.interrupted = false) :
    let a := call (.array cn 1 1 [.int n]) (vector cw col (ws.map fun w : Nat => .int w)) cx m (num l)
    let c : Config := ⟨n,scaled cx ws,l,m⟩
    let start : State := ⟨expire s.cache,s.graph,vacant⟩
    let z := init e start "bus_mux" a vacant
    z.status = .rebuilt ∧ z.after.cache = save e.hash e.lib a ∧
      ∃ g, loaded z.after = some g ∧ Contract c (fun _ => BusExpand.scalar 2) g ∧
        ∀ i < n, (Id.expand i,Block.expand (BusDelay.dataArgs c.ws (BusExpand.scalar 2))) ∈
          g.parent.nodes := by
  intro a c start z
  have hg : guarded e a = true := by
    rw [guard_call]
    cases col <;> simp [empty,vector,hw,num]
  have hv : resolve a = some (some (describe c)) :=
    call_resolves cn cw col cx m n ws (num l) hn hb hw hl hp hs
  have hc := resolved_legal _ _ hv
  unfold z
  rw [redraw _ _ _ _ c hg (expired _ s.cache a) hv ok]
  refine ⟨rfl,rfl,install c (inherited vacant),assembled e start a c (cold e c),
    complete _ _ hc,?_⟩
  intro i hi
  have hi' : i < c.n := hi
  simp [install,draw,generatedNodes,hi',inherited,vacant]

theorem singleton_fixed (e : Context) (s : State) (cn cw : Class) (col cx m : Bool)
    (w l : Nat) (hw : 0 < w) (hs : w * (if cx then 2 else 1) ≤ 2^53)
    (ok : e.interrupted = false) :
    let a := call (.array cn 1 1 [.int 1]) (vector cw col [.int w]) cx m (num l)
    let z := init e ⟨expire s.cache,s.graph,vacant⟩ "bus_mux" a vacant
    z.status = .rebuilt ∧ z.after.children.control = none ∧
      ∃ g, loaded z.after = some g ∧ (Id.term,Block.terminator) ∈ g.parent.nodes ∧
        (∀ q, Id.mux q ∉ g.parent.nodes.map Prod.fst) ∧
        (Id.select ∉ g.parent.nodes.map Prod.fst) ∧
        ∀ ins t, data 1 g ins t = busPackOptional [busDelayClockSample l
          (fun u => busDelaySourceField [w * (if cx then 2 else 1)] 0 (busMuxRaw ins 1 u)) t] := by
  intro a z
  let c : Config := ⟨1,scaled cx [w],l,m⟩
  have hc : (scaled cx [w]).sum ≤ 2^53 := by simpa only [scaled,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,Nat.add_zero] using hs
  have hv : resolve a = some (some (describe c)) :=
    call_resolves cn cw col cx m 1 [w] (num l) (by decide) (by decide) (by simp)
      (by simp) (by simpa using hw) hc
  have hg : guarded e a = true := by
    rw [guard_call]; cases col <;> simp [empty,vector,num]
  let start : State := ⟨expire s.cache,s.graph,vacant⟩
  have hz : z = rebuild e start a c := redraw e start a vacant c hg (expired _ s.cache a) hv ok
  have hb : bypass c = true := rfl
  obtain ⟨_,_,_,noSel,noMux,_⟩ := singleton_path c (inherited vacant) hb
  rw [hz]
  exact ⟨rfl,((cleanup e vacant c).2 rfl).2,_,assembled e start a c (cold e c),
    (terminated _ _).mpr hb,noMux,noSel,direct_output c _ (resolved_legal a c hv) rfl rfl⟩

end Casper.Fixed.BusMux
