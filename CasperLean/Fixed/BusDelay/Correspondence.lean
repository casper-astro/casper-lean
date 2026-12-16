import CasperLean.Fixed.BusDelay.Contract

namespace Casper.Fixed.BusDelay
open BusScale (vector num)
open BusExpand (Class Scalar)
open Casper.HW Casper.Blocks

def flag (b : Bool) : Value := .text (if b then "on" else "off")

/-- Same order as the generated MaskInitialization, including disabled switches. -/
def call (w : Value) (l : Int) (cx en m r : Bool) : Args :=
  [("enable",flag en),("cmplx",flag cx),("n_bits",w),("csp_latency",num l),
   ("reg_retiming",flag r),("misc",flag m)]

theorem flag_exact (b : Bool) : BusScale.on (flag b) = b ∧ BusScale.empty (flag b) = false := by
  cases b <;> exact ⟨rfl,rfl⟩

theorem mask_call (w : Value) (l : Int) (cx en m r : Bool) :
    call w l cx en m r =
      [("enable",.text (if en then "on" else "off")),("cmplx",.text (if cx then "on" else "off")),
       ("n_bits",w),("csp_latency",num l),("reg_retiming",.text (if r then "on" else "off")),
       ("misc",.text (if m then "on" else "off"))] := rfl

theorem guard_call (e : Context) (w : Value) (l : Int) (cx en m r : Bool) :
    guarded e (call w l cx en m r) = true ↔
      (BusScale.empty w = true → e.emptyOK "n_bits" = true) := by
  simp [guard_iff,call,(flag_exact _).2,show BusScale.empty (num l) = false from rfl]

theorem call_resolves (cls : Class) (col cx en m r : Bool) (ws : List Nat) (l : Nat)
    (hn : ws ≠ []) (hw : ∀ w ∈ ws, 0 < w ∧ w ≤ 2^53) :
    resolve (call (vector cls col (ws.map fun w : Nat => .int w)) l cx en m r) =
      some (some ⟨if cx then ws.map (2 * ·) else ws,some l,en,m,r⟩) := by
  let zs := ws.map Int.ofNat
  let a := call (vector cls col (zs.map Scalar.int)) l cx en m r
  have hp : ∀ z ∈ zs, 0 < z ∧ z ≤ 2^53 := by
    intro z hz
    obtain ⟨w,hm,rfl⟩ := List.mem_map.mp hz
    have := hw w hm
    change 0 < (w : Int) ∧ (w : Int) ≤ 2^53
    omega
  have he := raw_vectors a cls col zs rfl (by simp [zs,hn]) hp
    (show some (Int.ofNat l) ≠ some (-1) by simp)
  have hf : BusScale.on (get a "cmplx") = cx := (flag_exact cx).1
  have hg : BusScale.on (get a "enable") = en := (flag_exact en).1
  have hm : BusScale.on (get a "misc") = m := (flag_exact m).1
  have hr : BusScale.on (get a "reg_retiming") = r := (flag_exact r).1
  have hl : latency (get a "csp_latency") = some (Int.ofNat l) := rfl
  rw [hf,hg,hm,hr,hl] at he
  cases cx <;> simpa [a,zs,Function.comp_def] using he

theorem vector_delivery (e : Context) (s : State) (cls : Class) (col cx en m r : Bool)
    (ws : List Nat) (l : Nat) (hn : ws ≠ []) (hw : ∀ w ∈ ws, 0 < w ∧ w ≤ 2^53)
    (hc : Legal ⟨if cx then ws.map (2 * ·) else ws,l,en,m,r⟩) (ok : e.interrupted = false) :
    let a := call (vector cls col (ws.map fun w : Nat => .int w)) l cx en m r
    let c : Config := ⟨if cx then ws.map (2 * ·) else ws,l,en,m,r⟩
    let cold : State := ⟨expire s.cache,s.graph,vacant⟩
    let result := init e cold "bus_delay" a vacant
    result.status = .rebuilt ∧ result.after.cache = save e.hash e.lib a ∧
      ∃ g, loaded result.after = some g ∧ Contract c (BusExpand.scalar 2) g ∧
        (Id.data,Block.expand (dataArgs c.ws (BusExpand.scalar 2))) ∈ g.parent.nodes ∧
        BusExpand.getVar (dataArgs c.ws (BusExpand.scalar 2)) "outputWidth" =
          some (.array .double .row (c.ws.map fun w : Nat => .int w)) := by
  intro a c cold result
  have hg : guarded e a = true := by
    rw [guard_call]
    cases col <;> simp [BusScale.empty,vector,hn]
  have hv : resolve a = some (some (describe c)) := call_resolves _ _ _ _ _ _ _ _ hn hw
  have ho : Coherent e vacant c := by
    obtain ⟨hd,he,hj,_⟩ := fresh_children e c
    simp [Coherent,hd,he,hj]
  unfold result
  rw [redraw _ _ _ _ c hg (expired _ s.cache a) hv hc ok]
  refine ⟨rfl,rfl,install c (BusExpand.scalar 2),assembled e cold a c ho,complete _ _ hc,?_,rfl⟩
  simp [install,draw,generatedNodes]

theorem cleared_call (e : Context) (s : State) (w : Value) (l : Int) (cx en m r : Bool)
    (emptyOrSentinel : BusScale.empty w = true ∨ l = -1)
    (guard : BusScale.empty w = true → e.emptyOK "n_bits" = true)
    (ok : e.interrupted = false)
    (miss : hit e.hash s.cache (call w l cx en m r) = false) :
    let a := call w l cx en m r
    let z := init e s "bus_delay" a vacant
    z.status = .cleared ∧ z.after.graph = some ⟨[],[]⟩ ∧ z.after.children = ⟨none,none,none⟩ ∧
      loaded z.after = none ∧ z.after.cache = save e.hash e.lib a ∧
      z.trace = [.mask,.guard,.lookup,.read,.expire,.munge,.deleteLines,.clean,.store] := by
  intro a z
  have he : BusScale.empty (get a "n_bits") = true ∨ latency (get a "csp_latency") = some (-1) := by
    change BusScale.empty w = true ∨ some l = some (-1)
    simpa using emptyOrSentinel
  unfold z
  rw [empty_redraw _ _ _ _ ((guard_call _ _ _ _ _ _ _).mpr guard) miss he ok]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem invalid_call (e : Context) (s : State) (w : Value) (l : Int) (cx en m r : Bool)
    (hn : BusScale.empty w = false) (bad : ¬ Valid w) (hl : l ≠ -1)
    (miss : hit e.hash s.cache (call w l cx en m r) = false) :
    init e s "bus_delay" (call w l cx en m r) vacant =
      ⟨.rejected,s,[.mask,.guard,.lookup,.read,.validate]⟩ := by
  exact invalid_preserved _ _ _ _ ((guard_call _ _ _ _ _ _ _).mpr (by simp [hn])) miss hn
    (show some l ≠ some (-1) by simpa using hl) bad

/-- Materialize all eight cache combinations with arbitrary prior graphs.
The same control cache is unconditionally dropped when enable is off. -/
def seeded (e : Context) (c : Config) (v : BusExpand.Value) (d z : BusExpand.State)
    (g : Netlist BC) (a b j : Bool) : Prior :=
  ⟨some (v,{d with cache := BusExpand.save e.eh (!a) (dataArgs c.ws v)}),
   some {z with cache := BusExpand.save e.eh (!b) (controlArgs c.ws.length)},
   some (BusCreate.save e.ch (!j) (createArgs c.ws.length),g)⟩

theorem independent_reachable (e : Context) (c : Config) (v : BusExpand.Value) (d z : BusExpand.State)
    (g : Netlist BC) (a b j : Bool) :
    let p := seeded e c v d z g a b j
    dataHit e p c = a ∧ controlHit e p c = (c.enable && b) ∧ joinHit e p c = j ∧
    (update e p c).data.map (fun y => y.2.graph) =
      some (if a then d.graph else BusExpand.draw (split c.ws)) ∧
    (update e p c).control.map BusExpand.State.graph =
      (if c.enable then some (if b then z.graph else BusExpand.draw (controls c.ws.length)) else none) ∧
    (update e p c).join.map Prod.snd = some (if j then g else BusCreate.drawing c.ws.length) := by
  intro p
  have test (x : Bool) (args : BusExpand.Args) (h : (args.map Prod.fst).Nodup) :
      BusExpand.sameExact e.eh (BusExpand.save e.eh (!x) args) args = x := by
    cases x
    · exact BusExpand.library_miss _ _ _
    · exact BusExpand.saved_hit _ _ h
  have hd : dataHit e p c = a := test a (dataArgs c.ws v) (by simp [dataArgs])
  have hz : controlHit e p c = (c.enable && b) :=
    congrArg (c.enable && ·) (test b (controlArgs c.ws.length) (by simp [controlArgs]))
  have hj : joinHit e p c = j := by
    apply Bool.eq_iff_iff.mpr
    change BusCreate.sameState e.ch (BusCreate.save e.ch (!j) (createArgs c.ws.length))
      (createArgs c.ws.length) = true ↔ _
    rw [(BusCreate.save_exact _ _ _ _).2]
    simp
  refine ⟨hd,hz,hj,?_,?_,?_⟩
  · simp only [update,hd]; cases a <;> rfl
  · simp only [update,hz]; cases c.enable <;> cases b <;> rfl
  · simp only [update,hj]; cases j <;> rfl

end Casper.Fixed.BusDelay
