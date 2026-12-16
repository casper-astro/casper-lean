import CasperLean.Blocks.BusRegisterProperties

namespace Casper.Blocks.BusRegister
open Casper.HW Casper.HW.Netlist

private theorem originValue_metadata (d : ℕ → Option TV) (w : ℕ)
    (hd : ∀ k y,d k=some y → y.ty={w:=w} ∧ y.bits<2^w)
    (o : BusRegisterHistory.Origin) (y : TV)
    (hy : BusRegisterHistory.originValue d o=some y) :
    y.ty={w:=w} ∧ y.bits<2^w := by
  cases o with
  | loadedAt k => exact hd k y hy
  | startup =>
    cases hs : d 0 with
    | none => simp [BusRegisterHistory.originValue,hs] at hy
    | some v =>
      have hv : BusRegisterHistory.zero v=y := by
        simpa [BusRegisterHistory.originValue,hs] using hy
      subst y
      exact ⟨(hd 0 v hs).1,by simp [BusRegisterHistory.zero]⟩
  | resetAt k =>
    cases hs : d k with
    | none => simp [BusRegisterHistory.originValue,hs] at hy
    | some v =>
      have hv : BusRegisterHistory.zero v=y := by
        simpa [BusRegisterHistory.originValue,hs] using hy
      subst y
      exact ⟨(hd k v hs).1,by simp [BusRegisterHistory.zero]⟩

/-- Every present stored field has its declared unsigned, binary-point-zero,
non-Boolean type and fits its width. Source input tags and oversized raw Nats do
not weaken this property: the actual splitter masks each selected field. -/
theorem lane_metadata (ws : List ℕ) (r e : Bool) (ins : Outputs) (q t : ℕ)
    (y : TV) (hy : laneSpec ws r e ins q t=some y) :
    y.ty={w:=ws.getD q 0} ∧ y.bits<2^(ws.getD q 0) := by
  unfold laneSpec BusRegisterHistory.historySpec at hy
  split at hy
  · exact originValue_metadata _ _ (fun k v hv => dataSample_metadata ws q _ v hv) _ y hy
  · simp at hy

def laneValue (ws : List ℕ) (r e : Bool) (ins : Outputs) (q t : ℕ) : TV :=
  (laneSpec ws r e ins q t).getD ⟨{w:=ws.getD q 0},0⟩

theorem laneValue_metadata (ws : List ℕ) (r e : Bool) (ins : Outputs) (q t : ℕ) :
    (laneValue ws r e ins q t).ty={w:=ws.getD q 0} ∧
    (laneValue ws r e ins q t).bits<2^(ws.getD q 0) := by
  cases hs : laneSpec ws r e ins q t with
  | none => simp [laneValue,hs]
  | some v => simpa [laneValue,hs] using lane_metadata ws r e ins q t v hs

theorem laneValue_present (ws : List ℕ) (r e : Bool) (ins : Outputs) (q t : ℕ)
    (hl : laneLive ws r e ins q t=true) :
    laneSpec ws r e ins q t=some (laneValue ws r e ins q t) := by
  have hh := lane_presence ws r e ins q t
  cases hs : laneSpec ws r e ins q t with
  | none => simp [hs,hl] at hh
  | some v => simp [laneValue,hs]

private theorem collect_presence (xs : List (Option TV)) :
    (xs.mapM id).isSome=xs.all Option.isSome := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | none => simp [List.mapM_cons]
    | some v =>
      cases hh : xs.mapM id <;> simp_all [List.mapM_cons]

/-- Exact packed output presence: all lanes must have a live input history.
One absent lane suppresses the packed word even if the other lanes are live. -/
theorem data_presence (ws : List ℕ) (r e : Bool) (ins : Outputs) (t : ℕ) :
    (dataSpec ws r e ins t).isSome=true ↔
      ∀ q<ws.length,laneLive ws r e ins q t=true := by
  unfold dataSpec packSample
  rw [Option.isSome_map,collect_presence]
  simp [List.all_eq_true,lane_presence]

def laneValues (ws : List ℕ) (r e : Bool) (ins : Outputs) (t : ℕ) : List TV :=
  (List.range ws.length).map fun q => laneValue ws r e ins q t

theorem data_of_live (ws : List ℕ) (r e : Bool) (ins : Outputs) (t : ℕ)
    (hl : ∀ q<ws.length,laneLive ws r e ins q t=true) :
    dataSpec ws r e ins t=some (packValues (laneValues ws r e ins t)) := by
  have hm : (List.range ws.length).map (fun q => laneSpec ws r e ins q t)=
      (laneValues ws r e ins t).map some := by
    simp only [laneValues,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro q hq
    exact laneValue_present ws r e ins q t (hl q (List.mem_range.mp hq))
  rw [dataSpec,hm,packSample_present]

private theorem width_range (ws : List ℕ) :
    (List.range ws.length).map (fun q => ws.getD q 0)=ws := by
  apply List.ext_getElem
  · simp
  · intro q hq hq'
    simp [List.getD,List.getElem?_eq_getElem hq']

theorem laneValues_widths (ws : List ℕ) (r e : Bool) (ins : Outputs) (t : ℕ) :
    (laneValues ws r e ins t).map (·.ty.w)=ws := by
  simp only [laneValues,List.map_map,Function.comp_def]
  have hm : (List.range ws.length).map (fun q => (laneValue ws r e ins q t).ty.w)=
      (List.range ws.length).map (fun q => ws.getD q 0) := by
    apply List.map_congr_left
    intro q hq
    rw [(laneValue_metadata ws r e ins q t).1]
  exact hm.trans (width_range ws)

theorem laneValues_fit (ws : List ℕ) (r e : Bool) (ins : Outputs) (t : ℕ) :
    ∀ v∈laneValues ws r e ins t,v.bits<2^v.ty.w := by
  intro v hv
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hv
  have hm := laneValue_metadata ws r e ins q t
  rw [hm.1]
  exact hm.2

/-- Packed words have exactly the sum of the configured effective widths,
unsigned integer metadata, and no arithmetic error or overflow. -/
theorem packed_metadata (ws : List ℕ) (r e : Bool) (ins : Outputs) (t : ℕ) :
    (packValues (laneValues ws r e ins t)).ty={w:=ws.sum} ∧
    (packValues (laneValues ws r e ins t)).bits<2^ws.sum := by
  constructor
  · rw [packValues_metadata,laneValues_widths]
  · have hf : Casper.Fits ((laneValues ws r e ins t).map fun v => (v.bits,v.ty.w)) := by
      intro p hp
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
      exact laneValues_fit ws r e ins t v hv
    have h := Casper.concat_lt _ hf
    simpa [packValues,List.map_map,Function.comp_def,laneValues_widths] using h

/-- MSB-first decoding returns each stored lane, with no permutation, cross-lane
mixing, truncation of the registered field, or change of its bits. -/
theorem packed_fields (ws : List ℕ) (r e : Bool) (ins : Outputs) (t q : ℕ)
    (hq : q<ws.length) :
    Casper.field ws (packValues (laneValues ws r e ins t)).bits q=
      (laneValue ws r e ins q t).bits := by
  have h := packValues_fields (laneValues ws r e ins t) (laneValues_fit ws r e ins t)
    q (by simpa [laneValues] using hq)
  rw [laneValues_widths] at h
  simpa [laneValues,hq] using h

/-- Numerical and field-order clauses for the actual runner. The sole presence
hypothesis is a finite input-side predicate, and the general contract separately
covers all histories that do not satisfy it. -/
theorem run_values (ws : List ℕ) (hn : 0<ws.length) (hw : ∀ w∈ws,0<w)
    (r e m : Bool) (ins : Outputs) (T t : ℕ) (ht : t≤T)
    (hl : ∀ q<ws.length,laneLive ws r e ins q t=true) :
    let y := packValues (laneValues ws r e ins t)
    (((drawing ws r e m).run ins T)[0]?.bind (·[t]?)).getD none=some y ∧
    y.ty={w:=ws.sum} ∧ y.bits<2^ws.sum ∧
    ∀ q<ws.length,Casper.field ws y.bits q=(laneValue ws r e ins q t).bits := by
  refine ⟨?_,(packed_metadata ws r e ins t).1,(packed_metadata ws r e ins t).2,?_⟩
  · rw [data_output ws hn hw r e m ins T t ht,data_of_live ws r e ins t hl]
  · exact fun q hq => packed_fields ws r e ins t q hq

/-- Public progress under arbitrary legal control histories. Every captured
lane event is present in the packed output exactly one clock later, even when
other lanes reset or stall. The hypotheses concern supplied input prefixes,
not a presumed output or internal child contract. -/
theorem public_load_delivery (ws : List ℕ) (hn : 0<ws.length) (hw : ∀ w∈ws,0<w)
    (r e m : Bool) (ins : Outputs) (T q t : ℕ) (hq : q<ws.length) (ht : t+1≤T)
    (hl : ∀ j<ws.length,laneLive ws r e ins j t=true)
    (hs : ∀ j<ws.length,laneSupplied ws r e ins j t=true)
    (hr : resetAt ws.length r ins q t=false) (he : enableAt ws.length r e ins q t=true) :
    ∃ y v,(((drawing ws r e m).run ins T)[0]?.bind (·[t+1]?)).getD none=some y ∧
      dataHistory ws ins q t=some v ∧ Casper.field ws y.bits q=v.bits ∧
      laneOrigin ws.length r e ins q (t+1)=.loadedAt t := by
  have hl' : ∀ j<ws.length,laneLive ws r e ins j (t+1)=true := by
    intro j hj
    simp [laneLive_succ,hl j hj,hs j hj]
  have hp := run_values ws hn hw r e m ins T (t+1) ht hl'
  have hd := lane_load_delivery ws r e ins q t (hl q hq) (hs q hq) hr he
  refine ⟨packValues (laneValues ws r e ins (t+1)),laneValue ws r e ins q (t+1),
    hp.1,?_,hp.2.2.2 q hq,hd.2⟩
  exact hd.1.symm.trans (laneValue_present ws r e ins q (t+1) (hl' q hq))

/-- A captured event's public output field and operational tag agree on the
same input clock. The tag is carried through the actual primitive branches,
not reconstructed by matching payload values. -/
theorem public_causal_load_delivery (ws : List ℕ) (hn : 0<ws.length) (hw : ∀ w∈ws,0<w)
    (r e m : Bool) (ins : Outputs) (T q t : ℕ) (hq : q<ws.length) (ht : t+1≤T)
    (hl : ∀ j<ws.length,laneLive ws r e ins j t=true)
    (hs : ∀ j<ws.length,laneSupplied ws r e ins j t=true)
    (hr : resetAt ws.length r ins q t=false) (he : enableAt ws.length r e ins q t=true) :
    ∃ y v,(((drawing ws r e m).run ins T)[0]?.bind (·[t+1]?)).getD none=some y ∧
      dataHistory ws ins q t=some v ∧ Casper.field ws y.bits q=v.bits ∧
      laneAnnotated ws r e ins q (t+1)=some (v,BusRegisterHistory.Origin.loadedAt t) ∧
      laneOrigin ws.length r e ins q (t+1)=.loadedAt t := by
  obtain ⟨y,v,hy,hv,hf,ho⟩ :=
    public_load_delivery ws hn hw r e m ins T q t hq ht hl hs hr he
  refine ⟨y,v,hy,hv,hf,?_,ho⟩
  rw [lane_annotated_load ws r e ins q t (hl q hq) (hs q hq) hr he, hv]
  rfl

/-- A loaded identity selects exactly that clock's original input field. Reset
and startup identities instead select zero, as specified by historySpec. -/
theorem loaded_field (ws : List ℕ) (r e : Bool) (ins : Outputs) (q t k : ℕ)
    (hl : laneLive ws r e ins q t=true)
    (ho : laneOrigin ws.length r e ins q t=.loadedAt k) :
    laneSpec ws r e ins q t=dataHistory ws ins q k := by
  change BusRegisterHistory.historySpec _ _ _ _ _ _ = _
  simp only [BusRegisterHistory.historySpec,show BusRegisterHistory.live r e
    (dataHistory ws ins q) (resetHistory ws.length ins q)
    (enableHistory ws.length r ins q) t=true from hl,↓reduceIte]
  change BusRegisterHistory.originValue _ (laneOrigin ws.length r e ins q t)=_
  rw [ho]
  rfl

/-- Complex mode registers a doubled field atomically. The source itself does
not name real/imaginary halves; these are its upper and lower w-bit components. -/
def halves (w : ℕ) (v : TV) : ℕ × ℕ := (v.bits/2^w % 2^w,v.bits%2^w)

theorem complex_halves (ws : List ℕ) (r e : Bool) (ins : Outputs) (q t k w : ℕ)
    (heff : ws.getD q 0=2*w) (hl : laneLive ws r e ins q t=true)
    (ho : laneOrigin ws.length r e ins q t=.loadedAt k) (v : TV)
    (hv : dataHistory ws ins q k=some v) :
    laneSpec ws r e ins q t=some v ∧ v.ty={w:=2*w} ∧
    halves w (laneValue ws r e ins q t)=halves w v ∧
    (halves w v).1<2^w ∧ (halves w v).2<2^w := by
  have hs : laneSpec ws r e ins q t=some v := (loaded_field ws r e ins q t k hl ho).trans hv
  have hm := lane_metadata ws r e ins q t v hs
  refine ⟨hs,by rw [hm.1,heff],by simp [laneValue,hs],?_,?_⟩
  · exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · exact Nat.mod_lt _ (Nat.two_pow_pos _)

end Casper.Blocks.BusRegister
