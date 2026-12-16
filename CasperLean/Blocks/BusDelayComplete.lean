import CasperLean.Blocks.BusDelayCompleteHistory
import CasperLean.Blocks.BusDelayRunProofs
import CasperLean.Blocks.BusDelayEnabledComplexProofs
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Independent per-field enabled-event selection and packing. Each field has
its own admission history; complex pairs are represented by doubled widths. -/
def BusDelayEnabledSpec (ws : List ℕ) (L : ℕ) (x e : ℕ → TV) (t : ℕ) : TV :=
  ⟨{w:=((List.range ws.length).map (fun q => ws.getD q 0)).sum},
    Casper.concat ((List.range ws.length).map fun q =>
      ((if L=0 then Casper.field ws (x t).bits q else
        (enabledHistory (fun s => Casper.field ws (x s).bits q)
          (busDelayEnabledEnable ws e q) t)[L-1]?.getD 0),ws.getD q 0))⟩

theorem busDelayEnabled_contract (ws : List ℕ) (L : ℕ) (x e : ℕ → TV) (t : ℕ) :
    busDelayEnabledOutput ws L x e t = BusDelayEnabledSpec ws L x e t := by
  simp only [busDelayEnabledOutput,busDelayEnabledLaneValue,BusDelayEnabledSpec,
    List.map_map,Function.comp_def,enabledPipeline_history]

/-- All real enabled configurations, all arbitrary independent lane-control
histories and every finite horizon. Metadata and missing-value semantics are
covered by the separately imported exact full optional-stream run theorem. -/
theorem busDelay_enabled_complete (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hL : 0<L) (hn : 0<ws.length) (hw : ∀ w∈ws, 0<w)
    (fuel T t : ℕ) (ins : Array BdeStream) (ht : t≤T) (x e : ℕ → TV)
    (hxw : ∀ s≤T, (x s).ty.w=ws.sum) (hew : ∀ s≤T, (e s).ty.w=ws.length)
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some (x s))
    (he : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some (e s)) :
    ((Netlist.sem fuel (busDelay (busDelayEnabledParams ws L m r)) ins T)[0]?.bind
      (·[t]?)).getD none = some (BusDelayEnabledSpec ws L x e t) := by
  rw [busDelayEnabled_sem_value ws L m r hL hn hw fuel T t ins ht x e hxw hew hx he,
    busDelayEnabled_contract]

/-- Complex pairs use the same admission identity and enable for both halves. -/
theorem busDelay_complex_enabled_complete (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hL : 0<L) (hn : 0<ws.length) (hw : ∀ w∈ws, 0<w)
    (fuel T t : ℕ) (ins : Array BdeStream) (ht : t≤T) (x e : ℕ → TV)
    (hxw : ∀ s≤T, (x s).ty.w=(busDelayComplexWidths ws).sum)
    (hew : ∀ s≤T, (e s).ty.w=ws.length)
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some (x s))
    (he : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some (e s)) :
    ((Netlist.sem fuel (busDelay (busDelayEnabledComplexParams ws L m r)) ins T)[0]?.bind
      (·[t]?)).getD none = some (BusDelayEnabledSpec (busDelayComplexWidths ws) L x e t) := by
  rw [busDelayEnabledComplex_sem_value ws L m r hL hn hw fuel T t ins ht x e hew hx he hxw,
    busDelayEnabled_contract]

/-- The complex enabled branch's optional misc output remains a plain delay;
its service is independent of every complex-pair enable. -/
theorem busDelay_complex_enabled_misc (ws : List ℕ) (L : ℕ) (r : Bool) (hL : 0<L)
    (fuel T t : ℕ) (ins : Array BdeStream) (ht : t≤T) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T,(ins[2]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (busDelay (busDelayEnabledComplexParams ws L true r)) ins T)[1]?.bind
      (·[t]?)).getD none = some ⟨ty,delayed L 0 x t⟩ := by
  rw [busDelayEnabledComplex_eq_real]
  exact busDelayEnabled_sem_misc_value _ L r hL fuel T t ins ht ty x hx

/-- Independent clock-indexed ordinary-delay contract: exact declared-width
low bits, unsigned output metadata, zero startup and no numerical rounding. -/
def BusDelaySyncSpec (ws : List ℕ) (L : ℕ) (x : ℕ → ℕ) (t : ℕ) : TV :=
  ⟨{w:=ws.sum},if t<L then 0 else x (t-L) % 2^ws.sum⟩

theorem busDelay_sync_contract (ws : List ℕ) (L : ℕ) (x : ℕ → ℕ) (t : ℕ) :
    busDelayRunOutput ws L x t = BusDelaySyncSpec ws L x t := by
  unfold busDelayRunOutput BusDelaySyncSpec delayed
  split_ifs <;> first | rfl | omega

/-- Ordinary real data: zero, one and arbitrary large latency are quantified. -/
theorem busDelay_sync_complete (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hn : 0<ws.length) (hw : ∀ w∈ws, 0<w)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ)
    (ht : t≤T) (hxw : ty.w=ws.sum)
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (busDelay (busDelaySyncParams ws L m r)) ins T)[0]?.bind
      (·[t]?)).getD none = some (BusDelaySyncSpec ws L x t) := by
  rw [busDelaySync_sem_value ws L m r hn hw fuel T t ins ty x ht hxw hx,
    busDelay_sync_contract]

/-- Ordinary complex field widths are doubled, with unchanged sample identity. -/
theorem busDelay_complex_sync_complete (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hn : 0<ws.length) (hw : ∀ w∈ws, 0<w)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ)
    (ht : t≤T) (hxw : ty.w=(busDelayComplexWidths ws).sum)
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (busDelay (busDelayComplexParams ws L m r)) ins T)[0]?.bind
      (·[t]?)).getD none = some (BusDelaySyncSpec (busDelayComplexWidths ws) L x t) := by
  rw [busDelayComplex_sem_value ws L m r hn hw fuel T t ins ty x ht hxw hx,
    busDelay_sync_contract]

/-- Exhaustive source-domain parameterization across complex/real and
per-lane enabled/ordinary branches. Cosmetic retiming and misc remain quantified. -/
def busDelayCompleteParams (ws : List ℕ) (L : ℕ) (c en m r : Bool) : BusDelayP :=
  if c then if en then busDelayEnabledComplexParams ws L m r else busDelayComplexParams ws L m r
  else if en then busDelayEnabledParams ws L m r else busDelaySyncParams ws L m r

theorem busDelay_parameter_coverage (p : BusDelayP) (hw : ∀ w∈p.nBits,0<w)
    (hL : 0≤p.latency) :
    ∃ ws L, (∀ w∈ws,0<w) ∧
      p = busDelayCompleteParams ws L p.cmplx p.enable p.misc p.regRetiming := by
  let ws := p.nBits.map Int.toNat
  have hws : ∀ w∈ws,0<w := by
    intro w hm
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm
    have := hw z hz
    omega
  have heq : ws.map (fun w : ℕ => (w : ℤ)) = p.nBits := by
    have hm : p.nBits.map (fun z => (z.toNat : ℤ)) = p.nBits.map id := by
      apply List.map_congr_left
      intro z hz
      exact Int.toNat_of_nonneg (by have := hw z hz; omega)
    dsimp only [ws]
    rw [List.map_map]
    exact hm.trans (List.map_id p.nBits)
  have hl : (p.latency.toNat : ℤ) = p.latency := Int.toNat_of_nonneg hL
  refine ⟨ws,p.latency.toNat,hws,?_⟩
  cases p with
  | mk nb c en lat m r =>
    cases c <;> cases en <;>
      simp only [busDelayCompleteParams,busDelayEnabledComplexParams,busDelayComplexParams,
        busDelayEnabledParams,busDelaySyncParams,Bool.false_eq_true,↓reduceIte] <;>
      simp_all [← List.map_eq_flatMap]

/-- Exact source sentinel behavior precedes all other parameter validation. -/
theorem busDelay_sentinel (p : BusDelayP) (h : p.latency = -1) :
    ∃ nl, busDelay p = .ok nl ∧ nl.blocks = [] ∧ nl.wires = [] := by
  simp only [busDelay,h,↓reduceIte]
  exact ⟨_,rfl,rfl,rfl⟩

theorem busDelay_sentinel_sem (p : BusDelayP) (h : p.latency = -1)
    (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (busDelay p) ins T = #[] := by
  obtain ⟨nl,hg,hb,_⟩ := busDelay_sentinel p h
  rw [hg]
  simp [Netlist.sem,Netlist.run,hb,Prim.outPorts]

/-- Negative non-sentinel latency rejects whenever at least one lane exists. -/
theorem busDelay_negative (p : BusDelayP) (hn : p.nBits ≠ [])
    (hm : p.latency ≠ -1) (hz : p.latency < 0) :
    busDelay p = .error s!"Delay: Latency is set to a value of {p.latency}, but the value must be greater than or equal to 0" := by
  have hlen : 0 < p.nBits.length := List.length_pos_iff.mpr hn
  cases hc : p.cmplx <;> simp [busDelay,hm,hz,hc,hlen] <;> rfl

/-- Captured vendor Delay mask legality rejects enabled latency0 for nonempty lanes;
see the exact historical vendor errors in enabled-zero-legality.json. Source/vendor
implementation correspondence remains a separate boundary. -/
theorem busDelay_enabled_zero_reject (p : BusDelayP) (hn : p.nBits ≠ [])
    (hz : p.latency = 0) (he : p.enable = true) :
    busDelay p = .error "Delay: Latency must be a positive integer if an enable port is specified" := by
  have hlen : 0 < p.nBits.length := List.length_pos_iff.mpr hn
  cases hc : p.cmplx <;> simp [busDelay,hz,he,hc,hlen] <;> rfl

private theorem busDelay_empty_pack_sem (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (busCreate 0) ins T = #[] := by
  rw [show busCreate (0 : ℤ) = .ok ((bcBase 0).clean) by rfl]
  simp [bcBase,Netlist.clean,Netlist.remove,Netlist.driver,Prim.arity,Prim.outPorts,
    Netlist.sem,Netlist.run]

/-- Exact formal-generator empty-lane extension: no invented width0 identity.
This does not establish source initialization succeeds: source still connects
bus_create0's removed child output, and child wiring can fail. -/
theorem busDelay_empty_sync (L fuel T t : ℕ) (m r : Bool)
    (ins : Array (Array (Option TV))) :
    ((Netlist.sem fuel (busDelay (busDelaySyncParams [] L m r)) ins T)[0]?.bind
      (·[t]?)).getD none = none := by
  rw [busDelaySync_sem]
  exact busDelayRunStreams_empty_sample L T t m ins

theorem busDelay_empty_enabled_generate (L : ℕ) (m r : Bool) :
    busDelay (busDelayEnabledParams [] L m r) = .ok (busDelayEnabledDrawing [] L m r) := by
  have hn : (L : ℤ) ≠ -1 := by omega
  have hz : ¬ (L : ℤ) < 0 := by omega
  cases m <;> simp [busDelay,busDelayEnabledParams,hn,hz] <;> rfl

/-- Empty enabled data has no lane word at any clock, with any enable history. -/
theorem busDelay_empty_enabled (L fuel T t : ℕ) (m r : Bool)
    (ins : Array (Array (Option TV))) :
    ((Netlist.sem fuel (busDelay (busDelayEnabledParams [] L m r)) ins T)[0]?.bind
      (·[t]?)).getD none = none := by
  rw [busDelay_empty_enabled_generate]
  change (((busDelayEnabledDrawing [] L m r).run ins T)[0]?.bind (·[t]?)).getD none = none
  rw [busDelayEnabledDrawing_run]
  cases m <;> simp [bdeRunOutputs,bdeRunJoin,bdeRunPrim,bdeRunPort,bdeRunNone,
    runBlockStreams,bussifyPrim,busDelay_empty_pack_sem]
  all_goals by_cases ht : t<T+1 <;> simp [Array.getElem?_replicate,ht]

/-- The executable Lean generator retains empty-width cases at zero and negative
non-sentinel latencies, with Int.toNat misc delay. These are formal extensions,
not a source-init success claim: bus_create0 output wiring can fail, and negative
raw misc latency can additionally fail vendor validation. -/
theorem busDelay_empty_normalize (p : BusDelayP) (hn : p.nBits=[])
    (hm : p.latency ≠ -1) :
    busDelay p = busDelay (if p.enable then
      busDelayEnabledParams [] p.latency.toNat p.misc p.regRetiming else
      busDelaySyncParams [] p.latency.toNat p.misc p.regRetiming) := by
  cases hl : p.latency <;> cases he : p.enable <;> cases hc : p.cmplx <;>
    simp_all [busDelay,busDelayEnabledParams,busDelaySyncParams] <;> rfl

theorem busDelay_empty_complete (p : BusDelayP) (hn : p.nBits=[])
    (hm : p.latency ≠ -1) (fuel T t : ℕ) (ins : Array (Array (Option TV))) :
    ((Netlist.sem fuel (busDelay p) ins T)[0]?.bind (·[t]?)).getD none = none := by
  rw [busDelay_empty_normalize p hn hm]
  cases he : p.enable
  · simp only [he,Bool.false_eq_true,↓reduceIte]
    exact busDelay_empty_sync _ fuel T t p.misc p.regRetiming ins
  · simp only [he,↓reduceIte]
    exact busDelay_empty_enabled _ fuel T t p.misc p.regRetiming ins

/-- Optional misc is present at empty enabled latency0 and uses ordinary clocks,
independently of enables. This closes the source branch positive-lane checks skip. -/
theorem busDelay_empty_enabled_misc (L fuel T t : ℕ) (r : Bool)
    (ins : Array BdeStream) (ht : t≤T) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (busDelay (busDelayEnabledParams [] L true r)) ins T)[1]?.bind
      (·[t]?)).getD none = some ⟨ty,delayed L 0 x t⟩ := by
  rw [busDelay_empty_enabled_generate]
  change (((busDelayEnabledDrawing [] L true r).run ins T)[1]?.bind (·[t]?)).getD none = _
  rw [busDelayEnabledDrawing_run]
  simpa [bdeRunOutputs] using bdeRunMisc_value [] L r ins T t ht ty x hx

/-- Per-lane progress is an admission/service property, with no restriction on
other lanes. Distinct enable bits may deliver different source clocks. -/
theorem busDelay_lane_progress (ws : List ℕ) (L : ℕ) (hL : 0<L)
    (x e : ℕ → TV) (i n t : ℕ) (hnt : n+1≤t)
    (hen : busDelayEnabledEnable ws e i n=true)
    (hservice : enabledCount (busDelayEnabledEnable ws e i) (n+1)+(L-1) ≤
      enabledCount (busDelayEnabledEnable ws e i) t) :
    ∃ u, n<u ∧ u≤t ∧ (busDelayEnabledLaneValue ws L x e u i).bits =
      Casper.field ws (x n).bits i :=
  enabledPipeline_progress L hL _ _ n t hnt hen hservice

/-- Actual public enabled data output eventually contains the admitted lane
sample under only its finite physical input and service conditions. -/
theorem busDelay_public_lane_progress (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hL : 0<L) (hn : 0<ws.length) (hw : ∀ w∈ws,0<w)
    (fuel T i n : ℕ) (ins : Array BdeStream) (hi : i<ws.length) (hnt : n+1≤T)
    (x e : ℕ → TV) (hxw : ∀ s≤T,(x s).ty.w=ws.sum)
    (hew : ∀ s≤T,(e s).ty.w=ws.length)
    (hx : ∀ s≤T,(ins[0]?.bind (·[s]?)).getD none=some (x s))
    (he : ∀ s≤T,(ins[1]?.bind (·[s]?)).getD none=some (e s))
    (hen : busDelayEnabledEnable ws e i n=true)
    (hservice : enabledCount (busDelayEnabledEnable ws e i) (n+1)+(L-1) ≤
      enabledCount (busDelayEnabledEnable ws e i) T) :
    ∃ u, n<u ∧ u≤T ∧
      (((Netlist.sem fuel (busDelay (busDelayEnabledParams ws L m r)) ins T)[0]?.bind
        (·[u]?)).getD none).map (fun v => Casper.field ws v.bits i) =
          some (Casper.field ws (x n).bits i) := by
  obtain ⟨u,hnu,hu,hval⟩ := enabledPipeline_progress L hL
    (fun s => Casper.field ws (x s).bits i) (busDelayEnabledEnable ws e i) n T hnt hen hservice
  refine ⟨u,hnu,hu,?_⟩
  rw [busDelayEnabled_sem_field ws L m r hL hn hw fuel T u ins hu x e hxw hew hx he i hi,hval]

/-- Ordinary delay delivery gives the same source field at its exact clock. -/
theorem busDelay_sync_delivery (ws : List ℕ) (L n : ℕ) (x : ℕ → ℕ) :
    (BusDelaySyncSpec ws L x (n+L)).bits = x n % 2^ws.sum := by
  simp [BusDelaySyncSpec]

/-- A serviced nonzero input separates initialized state from delivered data
at every positive enabled latency, rather than merely producing startup zeros. -/
theorem busDelay_enabled_nonidentity (L : ℕ) (hL : 0<L) :
    busDelayEnabledOutput [1] L (fun _ => ⟨{w:=1},1⟩) (fun _ => ⟨{w:=1},1⟩) 0 =
      ⟨{w:=1},0⟩ ∧
    busDelayEnabledOutput [1] L (fun _ => ⟨{w:=1},1⟩) (fun _ => ⟨{w:=1},1⟩) L =
      ⟨{w:=1},1⟩ := by
  have hp : enabledPipeline L (fun _ => 1) (fun _ => true) L = 1 := by
    rw [enabledPipeline_always L (fun _ => 1) (fun _ => true) (by intros; rfl)]
    simp [delayed]
  have he : busDelayEnabledEnable [1] (fun _ => ⟨{w:=1},1⟩) 0 = (fun _ => true) := by
    funext t
    simp [busDelayEnabledEnable]
  constructor
  · simp [busDelayEnabledOutput,busDelayEnabledLaneValue,busDelayEnabledEnable,
      Casper.field,Casper.concat,he,enabledPipeline_initial L _ _ hL]
  · simpa [busDelayEnabledOutput,busDelayEnabledLaneValue,busDelayEnabledEnable,
      Casper.field,Casper.concat,he] using congrArg (fun n : ℕ => (⟨{w:=1},n⟩ : TV)) hp

theorem busDelay_enabled_productive (L fuel : ℕ) (hL : 0<L) (m r : Bool) :
    ((Netlist.sem fuel (busDelay (busDelayEnabledParams [1] L m r))
      #[(List.range (L+1)).toArray.map (fun _ => some (⟨{w:=1},1⟩ : TV)),
        (List.range (L+1)).toArray.map (fun _ => some (⟨{w:=1},1⟩ : TV))]
      L)[0]?.bind (·[L]?)).getD none = some ⟨{w:=1},1⟩ := by
  rw [busDelayEnabled_sem_value [1] L m r hL (by decide) (by simp)
    fuel L L _ (by omega) (fun _ => ⟨{w:=1},1⟩) (fun _ => ⟨{w:=1},1⟩)
    (by intros; rfl) (by intros; rfl)
    (by intro t ht; simp [show t<L+1 by omega])
    (by intro t ht; simp [show t<L+1 by omega])]
  rw [(busDelay_enabled_nonidentity L hL).2]

/-- Every supported positive field vector and ordinary latency admits an actual
nonzero delivered output under a concrete legal finite input trace. -/
theorem busDelay_sync_productive (ws : List ℕ) (L fuel : ℕ) (m r : Bool)
    (hn : 0<ws.length) (hw : ∀ w∈ws,0<w) :
    ((Netlist.sem fuel (busDelay (busDelaySyncParams ws L m r))
      #[(List.range (L+1)).toArray.map (fun _ => some (⟨{w:=ws.sum},1⟩ : TV))]
      L)[0]?.bind (·[L]?)).getD none = some ⟨{w:=ws.sum},1⟩ := by
  have hp : (1 : ℕ) < 2^ws.sum := Nat.one_lt_two_pow (by
    have hs : 0<ws.sum := List.sum_pos ws hw (by intro h; simp [h] at hn)
    omega)
  rw [busDelaySync_sem_value ws L m r hn hw fuel L L _ {w:=ws.sum} (fun _ => 1)
    (by omega) rfl (by intro t ht; simp [show t<L+1 by omega])]
  simp [busDelayRunOutput,delayed,Nat.mod_eq_of_lt hp]

/-- Legal productive nonzero streams exist for every positive vector of widths. -/
theorem busDelay_admissible (ws : List ℕ) (hn : 0<ws.length)
    (hw : ∀ w∈ws,0<w) : 0 < ws.sum ∧ (1 : ℕ) < 2^ws.sum := by
  have hs : 0 < ws.sum := List.sum_pos ws hw (by intro h; simp [h] at hn)
  exact ⟨hs,Nat.one_lt_two_pow (by omega)⟩

end Casper.Blocks
