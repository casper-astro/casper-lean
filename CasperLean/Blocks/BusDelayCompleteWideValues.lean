import CasperLean.Blocks.BusDelayCompleteAllWidths
namespace Casper.Blocks
open Casper.HW

/-- MSB-relative numeric source payload, with the ACTUAL per-cycle width. -/
def busDelayMSBBits (ws : List ℕ) (x : ℕ → TV) (q t : ℕ) : ℕ :=
  (x t).bits / 2^((x t).ty.w-(ws.take q).sum-ws.getD q 0) % 2^(ws.getD q 0)

private theorem bdw_offset_le (ws : List ℕ) (q : ℕ) (hq : q<ws.length) :
    (ws.take q).sum+ws.getD q 0≤ws.sum := by
  have hs := congrArg List.sum (List.take_append_drop (q+1) ws)
  rw [List.sum_append,List.sum_take_succ ws q hq] at hs
  simp only [List.getD,List.getElem?_eq_getElem hq,Option.getD_some]
  omega

theorem busDelay_wide_source (ws : List ℕ) (ins : Array BdeStream) (x : ℕ → TV)
    (T q : ℕ) (hq : q<ws.length)
    (hx : ∀ s≤T,(ins[0]?.bind (·[s]?)).getD none=some (x s))
    (hw : ∀ s≤T,ws.sum≤(x s).ty.w) :
    ∀ s≤T,busDelayDataHistory ws ins q s = some ⟨{w:=ws.getD q 0},busDelayMSBBits ws x q s⟩ := by
  intro s hs
  have hbound := le_trans (bdw_offset_le ws q hq) (hw s hs)
  simp only [List.getD] at hbound
  simp [busDelayDataHistory,hx s hs,busDelaySourceField,busDelayMSBBits,hbound]

def busDelayWideLaneValue (ws : List ℕ) (L : ℕ) (enabled : Bool)
    (x : ℕ → TV) (ins : Array BdeStream) (t q : ℕ) : TV :=
  ⟨{w:=ws.getD q 0},if enabled then
    enabledPipeline L (busDelayMSBBits ws x q) (busDelayControlHistory ins q) t else
    delayed L 0 (busDelayMSBBits ws x q) t⟩

def busDelayWideOutput (ws : List ℕ) (L : ℕ) (enabled : Bool)
    (x : ℕ → TV) (ins : Array BdeStream) (t : ℕ) : TV :=
  ⟨{w:=ws.sum},Casper.concat ((List.range ws.length).map fun q =>
    ((busDelayWideLaneValue ws L enabled x ins t q).bits,ws.getD q 0))⟩

theorem busDelay_wide_lane (ws : List ℕ) (L : ℕ) (enabled : Bool)
    (ins : Array BdeStream) (x : ℕ → TV) (T t q : ℕ) (ht : t≤T) (hq : q<ws.length)
    (hx : ∀ s≤T,(ins[0]?.bind (·[s]?)).getD none=some (x s))
    (hw : ∀ s≤T,ws.sum≤(x s).ty.w) :
    busDelayLaneSampleSpec ws L enabled ins q t = some (busDelayWideLaneValue ws L enabled x ins t q) := by
  have hd := busDelay_wide_source ws ins x T q hq hx hw
  unfold busDelayLaneSampleSpec busDelayWideLaneValue
  cases enabled
  · by_cases hL : L≤t <;>
      simp [busDelayClockSample,hd t ht,hd (t-L) (by omega),delayed,hL]
  · simp only [↓reduceIte,hd 0 (by omega),optionalBootTy]
    rw [servicedOutput_congr L _ (busDelayDataHistory ws ins q)
      (fun s => some (⟨{w:=ws.getD q 0},busDelayMSBBits ws x q s⟩ : TV))
      (busDelayControlHistory ins q) (busDelayControlHistory ins q) t
      (by intro s hs; exact hd s (by omega)) (by intros; rfl)]
    exact servicedOutput_some L _ _ _ t

private theorem bdw_widths (ws : List ℕ) :
    (List.range ws.length).map (fun q => ws.getD q 0)=ws := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp [List.getD,List.getElem?_eq_getElem hi']

private theorem bdw_widths_option (ws : List ℕ) :
    (List.range ws.length).map (fun q => ws[q]?.getD 0)=ws := by
  simpa [List.getD] using bdw_widths ws

theorem busDelay_wide_spec_value (ws : List ℕ) (L : ℕ) (enabled : Bool)
    (hn : 0<ws.length) (ins : Array BdeStream) (x : ℕ → TV) (T t : ℕ) (ht : t≤T)
    (hx : ∀ s≤T,(ins[0]?.bind (·[s]?)).getD none=some (x s))
    (hw : ∀ s≤T,ws.sum≤(x s).ty.w) :
    busDelayDataSampleSpec ws L enabled ins t = some (busDelayWideOutput ws L enabled x ins t) := by
  have hs := bc_mapM_some (List.range ws.length) (fun q => busDelayLaneSampleSpec ws L enabled ins q t)
    (busDelayWideLaneValue ws L enabled x ins t) (by
      intro q hq
      exact busDelay_wide_lane ws L enabled ins x T t q ht (List.mem_range.mp hq) hx hw)
  unfold busDelayDataSampleSpec busPackOptional
  simp only [show ws≠[] by intro he; simp [he] at hn,↓reduceIte,List.mapM_map,Function.comp_def,id]
  rw [hs]
  simp [busDelayWideOutput,busDelayWideLaneValue,List.map_map,Function.comp_def,bdw_widths,bdw_widths_option]

/-- Wider data may have arbitrary metadata and widths varying by cycle. Raw
enable buses have NO width/presence requirement; their actual MSB fields control
each lane, with short/missing fields holding that lane. -/
theorem busDelay_enabled_wide_value (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hL : 0<L) (hn : 0<ws.length) (hws : ∀ w∈ws,0<w) (fuel T t : ℕ)
    (ins : Array BdeStream) (x : ℕ → TV) (ht : t≤T)
    (hx : ∀ s≤T,(ins[0]?.bind (·[s]?)).getD none=some (x s))
    (hw : ∀ s≤T,ws.sum≤(x s).ty.w) :
    ((Netlist.sem fuel (busDelay (busDelayEnabledParams ws L m r)) ins T)[0]?.bind
      (·[t]?)).getD none = some (busDelayWideOutput ws L true x ins t) := by
  rw [busDelay_enabled_optional_allwidth ws L m r hL hn hws fuel T t ins ht,
    busDelay_wide_spec_value ws L true hn ins x T t ht hx hw]

theorem busDelay_sync_wide_value (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hn : 0<ws.length) (hws : ∀ w∈ws,0<w) (fuel T t : ℕ)
    (ins : Array BdeStream) (x : ℕ → TV) (ht : t≤T)
    (hx : ∀ s≤T,(ins[0]?.bind (·[s]?)).getD none=some (x s))
    (hw : ∀ s≤T,ws.sum≤(x s).ty.w) :
    ((Netlist.sem fuel (busDelay (busDelaySyncParams ws L m r)) ins T)[0]?.bind
      (·[t]?)).getD none = some (busDelayWideOutput ws L false x ins t) := by
  rw [busDelay_sync_optional_allwidth ws L m r hn hws fuel T t ins ht,
    busDelay_wide_spec_value ws L false hn ins x T t ht hx hw]

theorem busDelayWideLaneValue_fitted (ws : List ℕ) (L : ℕ) (enabled : Bool)
    (x : ℕ → TV) (ins : Array BdeStream) (t q : ℕ) :
    (busDelayWideLaneValue ws L enabled x ins t q).bits<2^(ws.getD q 0) := by
  have hp : 0<2^(ws.getD q 0) := Nat.pow_pos (by decide)
  have hd : ∀ s,busDelayMSBBits ws x q s<2^(ws.getD q 0) := fun s => Nat.mod_lt _ hp
  cases enabled
  · unfold busDelayWideLaneValue
    simp only [Bool.false_eq_true,↓reduceIte]
    unfold delayed
    split_ifs
    · exact hd _
    · exact hp
  · exact enabledPipeline_lt L _ _ _ hp hd t

theorem busDelayWideOutput_field (ws : List ℕ) (L : ℕ) (enabled : Bool)
    (x : ℕ → TV) (ins : Array BdeStream) (t q : ℕ) (hq : q<ws.length) :
    Casper.field ws (busDelayWideOutput ws L enabled x ins t).bits q =
      (busDelayWideLaneValue ws L enabled x ins t q).bits := by
  let vals := (List.range ws.length).map fun i =>
    ((busDelayWideLaneValue ws L enabled x ins t i).bits,ws.getD i 0)
  have hf : Casper.Fits vals := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    exact busDelayWideLaneValue_fitted ws L enabled x ins t i
  have hh := Casper.field_concat vals hf q (by simpa [vals] using hq)
  simpa [vals,busDelayWideOutput,List.map_map,Function.comp_def,bdw_widths,bdw_widths_option,hq] using hh

/-- Actual public delivery on arbitrary wider buses: finite service of one
lane delivers its admitted actual-MSB payload. Other lane enables are arbitrary. -/
theorem busDelay_enabled_wide_progress (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hL : 0<L) (hn : 0<ws.length) (hws : ∀ w∈ws,0<w) (fuel T q n : ℕ)
    (ins : Array BdeStream) (x : ℕ → TV) (hq : q<ws.length) (hnt : n+1≤T)
    (hx : ∀ s≤T,(ins[0]?.bind (·[s]?)).getD none=some (x s))
    (hw : ∀ s≤T,ws.sum≤(x s).ty.w)
    (hen : busDelayControlHistory ins q n=true)
    (hservice : enabledCount (busDelayControlHistory ins q) (n+1)+(L-1) ≤
      enabledCount (busDelayControlHistory ins q) T) :
    ∃ u, n<u ∧ u≤T ∧
      (((Netlist.sem fuel (busDelay (busDelayEnabledParams ws L m r)) ins T)[0]?.bind
        (·[u]?)).getD none).map (fun v => Casper.field ws v.bits q) =
        some (busDelayMSBBits ws x q n) := by
  obtain ⟨u,hnu,hu,hv⟩ := enabledPipeline_progress L hL (busDelayMSBBits ws x q)
    (busDelayControlHistory ins q) n T hnt hen hservice
  refine ⟨u,hnu,hu,?_⟩
  rw [busDelay_enabled_wide_value ws L m r hL hn hws fuel T u ins x hu hx hw]
  simp only [Option.map_some,busDelayWideOutput_field ws L true x ins u q hq,
    busDelayWideLaneValue,↓reduceIte,hv]

/-- Every ordinary admitted clock has exactly one fixed-latency delivery clock. -/
theorem busDelay_sync_wide_delivery (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hn : 0<ws.length) (hws : ∀ w∈ws,0<w) (fuel T q n : ℕ)
    (ins : Array BdeStream) (x : ℕ → TV) (hq : q<ws.length) (hnt : n+L≤T)
    (hx : ∀ s≤T,(ins[0]?.bind (·[s]?)).getD none=some (x s))
    (hw : ∀ s≤T,ws.sum≤(x s).ty.w) :
    (((Netlist.sem fuel (busDelay (busDelaySyncParams ws L m r)) ins T)[0]?.bind
      (·[n+L]?)).getD none).map (fun v => Casper.field ws v.bits q) =
      some (busDelayMSBBits ws x q n) := by
  rw [busDelay_sync_wide_value ws L m r hn hws fuel T (n+L) ins x hnt hx hw]
  simp [busDelayWideOutput_field ws L false x ins (n+L) q hq,busDelayWideLaneValue,delayed]

theorem busDelay_complex_enabled_wide_progress (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hL : 0<L) (hn : 0<ws.length) (hws : ∀ w∈ws,0<w) (fuel T q n : ℕ)
    (ins : Array BdeStream) (x : ℕ → TV) (hq : q<ws.length) (hnt : n+1≤T)
    (hx : ∀ s≤T,(ins[0]?.bind (·[s]?)).getD none=some (x s))
    (hw : ∀ s≤T,(busDelayComplexWidths ws).sum≤(x s).ty.w)
    (hen : busDelayControlHistory ins q n=true)
    (hservice : enabledCount (busDelayControlHistory ins q) (n+1)+(L-1) ≤
      enabledCount (busDelayControlHistory ins q) T) :
    ∃ u, n<u ∧ u≤T ∧
      (((Netlist.sem fuel (busDelay (busDelayEnabledComplexParams ws L m r)) ins T)[0]?.bind
        (·[u]?)).getD none).map (fun v => Casper.field (busDelayComplexWidths ws) v.bits q) =
        some (busDelayMSBBits (busDelayComplexWidths ws) x q n) := by
  rw [busDelayEnabledComplex_eq_real]
  have hp : ∀ w∈busDelayComplexWidths ws,0<w := by
    intro w hm
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
    have := hws v hv
    omega
  exact busDelay_enabled_wide_progress _ L m r hL (by simpa [busDelayComplexWidths] using hn)
    hp fuel T q n ins x (by simpa [busDelayComplexWidths] using hq) hnt hx hw hen hservice

theorem busDelay_complex_sync_wide_delivery (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hn : 0<ws.length) (hws : ∀ w∈ws,0<w) (fuel T q n : ℕ)
    (ins : Array BdeStream) (x : ℕ → TV) (hq : q<ws.length) (hnt : n+L≤T)
    (hx : ∀ s≤T,(ins[0]?.bind (·[s]?)).getD none=some (x s))
    (hw : ∀ s≤T,(busDelayComplexWidths ws).sum≤(x s).ty.w) :
    (((Netlist.sem fuel (busDelay (busDelayComplexParams ws L m r)) ins T)[0]?.bind
      (·[n+L]?)).getD none).map (fun v => Casper.field (busDelayComplexWidths ws) v.bits q) =
      some (busDelayMSBBits (busDelayComplexWidths ws) x q n) := by
  rw [busDelayComplex_eq_real]
  have hp : ∀ w∈busDelayComplexWidths ws,0<w := by
    intro w hm
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
    have := hws v hv
    omega
  exact busDelay_sync_wide_delivery _ L m r (by simpa [busDelayComplexWidths] using hn)
    hp fuel T q n ins x (by simpa [busDelayComplexWidths] using hq) hnt hx hw

/-- Genuine productive wider-data/wider-enable trace: data2 at width2 has MSB1,
and control2 at width2 enables the only field. The declared lane width is1. -/
theorem busDelay_wider_productive (fuel : ℕ) :
    ((Netlist.sem fuel (busDelay (busDelayEnabledParams [1] 1 false true))
      #[#[some ⟨{w:=2},2⟩,some ⟨{w:=2},2⟩],#[some ⟨{w:=2},2⟩,some ⟨{w:=2},2⟩]] 1)[0]?.bind
      (·[1]?)).getD none = some ⟨{w:=1},1⟩ := by
  rw [busDelay_enabled_optional_allwidth [1] 1 false true (by decide) (by decide) (by simp)
    fuel 1 1 _ (by omega)]
  decide

end Casper.Blocks
