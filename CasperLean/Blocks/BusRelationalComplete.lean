import CasperLean.Blocks.BusRelationalCompleteDelivery

namespace Casper.Blocks
open Casper.HW

/-- Primary effective-graph API: arbitrary checked nonempty component lists,
including every scalar/vector broadcast and raw array orientation after source
expansion. The row-vector raw adapter is a separately stated boundary. -/
def busRelationalFull (p : BusRelationalP) : Except String (Netlist ℕ) := do
  match ← busRelationalFullResolve p with
  | .cleared => return ⟨[],[],fun _ => ""⟩
  | .unwired => return ⟨[],[],fun _ => ""⟩
  | .configured r => return busRelationalCompleteDrawing r p

/-- Exact hierarchy/error/early-return partition of the resolved initialization.
Unwired represents the canonical fresh state, not a mutable prior drawing. -/
theorem busRelational_full_sem (p : BusRelationalP) (fuel T : ℕ)
    (ins : Array (Array (Option TV))) :
    match busRelationalFullResolve p with
    | .error err => busRelationalFull p=.error err
    | .ok .cleared => Netlist.sem fuel (busRelationalFull p) ins T=#[]
    | .ok .unwired => Netlist.sem fuel (busRelationalFull p) ins T=#[]
    | .ok (.configured r) => Netlist.sem fuel (busRelationalFull p) ins T=
        (busRelationalCompleteDrawing r p).run ins T := by
  cases h : busRelationalFullResolve p with
  | error err => simp [busRelationalFull,h,bind,Except.bind]
  | ok result =>
    cases result <;> simp [busRelationalFull,h,bind,pure,Except.bind,Except.pure,Netlist.sem,Netlist.run] <;> rfl

/-- Six source comparison strings each resolve to their corresponding canonical
numeric relation; invalid strings are explicit initialization errors. -/
theorem busRelational_modes :
    busRelationalDecodeMode "a=b"=.ok .eq ∧
    busRelationalDecodeMode "a!=b"=.ok .ne ∧
    busRelationalDecodeMode "a<b"=.ok .lt ∧
    busRelationalDecodeMode "a>b"=.ok .gt ∧
    busRelationalDecodeMode "a<=b"=.ok .le ∧
    busRelationalDecodeMode "a>=b"=.ok .ge := by decide

/-- The effective checked domain is inhabited at EVERY two positive component
counts and each of the six modes, with arbitrary valid non-discard lane formats. -/
theorem busRelational_effective_admissible (a b : BusExpandCheckedLane)
    (ha : a.val.kind≠.ignored) (hb : b.val.kind≠.ignored)
    (na nb : ℕ) (hna : 0<na) (hnb : 0<nb) (mode : BusRelation) :
    ∃ r : BusRelationalChecked, r.a=List.replicate na a ∧ r.b=List.replicate nb b ∧
      r.relation=mode ∧ r.components=max na nb := by
  refine ⟨⟨List.replicate na a,List.replicate nb b,by simpa using hna,by simpa using hnb,
    ?_,?_,mode⟩,rfl,rfl,rfl,?_⟩
  · intro l hl; have he := List.eq_of_mem_replicate hl; subst l; exact ha
  · intro l hl; have he := List.eq_of_mem_replicate hl; subst l; exact hb
  · simp [BusRelationalChecked.components]

/-- Every checked configured operand domain admits bounded physical words that
cover all source divisions. No assumed result/output is used in this witness. -/
theorem busRelational_input_admissible (r : BusRelationalChecked) :
    ∃ a b : TV, 0<a.ty.w ∧ a.bits<2^a.ty.w ∧ 0<b.ty.w ∧ b.bits<2^b.ty.w ∧
      (∀ q, q < r.a.length → busExpandMixedOffset (r.a.map Subtype.val) q+
        (busExpandMixedLane (r.a.map Subtype.val) q).width≤a.ty.w) ∧
      (∀ q, q < r.b.length → busExpandMixedOffset (r.b.map Subtype.val) q+
        (busExpandMixedLane (r.b.map Subtype.val) q).width≤b.ty.w) := by
  obtain ⟨a,ha,hab,has⟩ := busExpand_admissible_word (r.a.map Subtype.val)
  obtain ⟨b,hb,hbb,hbs⟩ := busExpand_admissible_word (r.b.map Subtype.val)
  exact ⟨a,b,ha,hab,hb,hbb,by simpa using has,by simpa using hbs⟩

/-- Full independent output histories, with exact optional slots and ungated
misc delay. No graph callbacks occur in this mathematical specification. -/
def busRelationalIndependentStreams (r : BusRelationalChecked) (p : BusRelationalP)
    (ins : RelStreams) (T : ℕ) : RelStreams :=
  let data := (List.range (T+1)).toArray.map (busRelationalDataSample r p ins)
  if p.misc then #[data,(List.range (T+1)).toArray.map fun t=>
    busDelayClockSample p.latency (busRelationalRaw ins (2+(if p.en then 1 else 0))) t]
  else #[data]

/-- Actual optimized graph equals the independent packed arithmetic/event
history specification for every optional raw input and finite horizon. -/
theorem busRelational_complete_prefix (r : BusRelationalChecked) (p : BusRelationalP)
    (ins : RelStreams) (T : ℕ) :
    (busRelationalCompleteDrawing r p).run ins T=busRelationalIndependentStreams r p ins T := by
  have hpack : ∃stream,busRelationalFullRunPack r p ins T=#[stream] ∧ stream.size=T+1 := by
    unfold busRelationalFullRunPack bussifyPrim
    obtain ⟨stream,hs,hsize⟩:=busCreate_output_shape r.components r.components_positive 64 T
      (((List.range r.components).map fun q=>busRelationalFullRunAt (busRelationalFullRunCompare r p ins T q) T 0).toArray)
    exact ⟨stream,by simp [Casper.HW.Netlist.runBlockStreams,hs],hsize⟩
  obtain ⟨packed,hpacked,hpackedsize⟩:=hpack
  have hd : busRelationalFullRunAt (busRelationalFullRunOut r p ins T) T 0=
      (List.range (T+1)).toArray.map (busRelationalDataSample r p ins) := by
    apply Array.ext
    · simp [busRelationalFullRunAt,busRelationalFullRunOut,Casper.HW.Netlist.runBlockStreams,hpacked,hpackedsize]
    · intro t ht ht'
      have hT : t≤T := by simp only [Array.size_map,List.size_toArray,List.length_range] at ht';omega
      simpa [show t<T+1 by omega,Array.getElem?_eq_getElem ht] using
        busRelational_out_sample r p ins T t hT
  have hm : busRelationalFullRunAt (busRelationalFullRunMiscOut p ins T) T 0=
      (List.range (T+1)).toArray.map (fun t=>busDelayClockSample p.latency
        (busRelationalRaw ins (2+(if p.en then 1 else 0))) t) := by
    apply Array.ext
    · simp [busRelationalFullRunAt,busRelationalFullRunMiscOut,busRelationalFullRunMisc,Casper.HW.Netlist.runBlockStreams]
    · intro t ht ht'
      have hT : t≤T := by simp only [Array.size_map,List.size_toArray,List.length_range] at ht';omega
      simpa [show t<T+1 by omega,Array.getElem?_eq_getElem ht] using
        busRelational_miscOut_sample p ins T t hT
  rw [busRelational_complete_run]
  cases he : p.misc <;> simp [busRelationalFullRunStreams,busRelationalIndependentStreams,he,hd,hm]

/-- Successful resolved source configurations refine the complete independent
prefix at arbitrary hierarchy fuel. The success premise computes mask data only. -/
theorem busRelational_full_complete (p : BusRelationalP) (r : BusRelationalChecked)
    (hr : busRelationalFullResolve p=.ok (.configured r)) (fuel T : ℕ) (ins : RelStreams) :
    Netlist.sem fuel (busRelationalFull p) ins T=busRelationalIndependentStreams r p ins T := by
  simpa [busRelationalFull,hr,bind,pure,Except.bind,Except.pure,Netlist.sem] using
    busRelational_complete_prefix r p ins T

theorem busRelational_full_data (p : BusRelationalP) (r : BusRelationalChecked)
    (hr : busRelationalFullResolve p=.ok (.configured r)) (fuel T t : ℕ)
    (ins : RelStreams) (ht : t≤T) :
    ((Netlist.sem fuel (busRelationalFull p) ins T)[0]?.bind (·[t]?)).getD none=
      busRelationalDataSample r p ins t := by
  simpa [busRelationalFull,hr,bind,pure,Except.bind,Except.pure,Netlist.sem] using
    busRelational_complete_data r p ins T t ht

/-- Input-only progress is bound to the actual full hierarchy, not an assumed
child correctness/output law. No condition is imposed on CE presence or values. -/
theorem busRelational_full_progress (p : BusRelationalP) (r : BusRelationalChecked)
    (hr : busRelationalFullResolve p=.ok (.configured r)) (fuel T t : ℕ)
    (ins : RelStreams) (ht : t≤T)
    (ha : ∀s≤t,∃v,busRelationalRaw ins 0 s=some v ∧
      (busExpandMixedWidths (r.a.map Subtype.val)).sum≤v.ty.w)
    (hb : ∀s≤t,∃v,busRelationalRaw ins 1 s=some v ∧
      (busExpandMixedWidths (r.b.map Subtype.val)).sum≤v.ty.w) :
    ∃y,((Netlist.sem fuel (busRelationalFull p) ins T)[0]?.bind (·[t]?)).getD none=some y := by
  rw [busRelational_full_data p r hr fuel T t ins ht]
  exact busRelational_data_progress r p ins t ha hb

/-- Every successful source configuration has legal bounded physical operand
histories producing a real public result at every arbitrary selected clock. -/
theorem busRelational_full_admissible_productive (p : BusRelationalP) (r : BusRelationalChecked)
    (hr : busRelationalFullResolve p=.ok (.configured r)) (fuel T t : ℕ) (ht : t≤T) :
    ∃a b y : TV,0<a.ty.w ∧ a.bits<2^a.ty.w ∧ 0<b.ty.w ∧ b.bits<2^b.ty.w ∧
      ((Netlist.sem fuel (busRelationalFull p)
        #[(List.range (T+1)).toArray.map (fun _=>some a),
          (List.range (T+1)).toArray.map (fun _=>some b)] T)[0]?.bind (·[t]?)).getD none=some y := by
  obtain ⟨a,b,y,ha,hab,hb,hbb,hy⟩:=busRelational_admissible_productive r p T t ht
  refine ⟨a,b,y,ha,hab,hb,hbb,?_⟩
  rw [busRelational_full_data p r hr fuel T t _ ht]
  exact hy

/-- Exact horizon/interface slots follow from the independent prefix contract. -/
theorem busRelational_complete_shape (r : BusRelationalChecked) (p : BusRelationalP)
    (ins : RelStreams) (T : ℕ) :
    ((busRelationalCompleteDrawing r p).run ins T).size=(if p.misc then 2 else 1) ∧
      ∀s∈(busRelationalCompleteDrawing r p).run ins T,s.size=T+1 := by
  rw [busRelational_complete_prefix]
  cases he : p.misc <;> simp [busRelationalIndependentStreams,he]

/-- Every six-mode source string is accepted, at any latency/CE/misc choice. -/
theorem busRelational_mode_inverse (mode : BusRelation) :
    busRelationalDecodeMode mode.mode=.ok mode := by cases mode <;> rfl

/-- A legal actual resolved source configuration, used solely as a constructive
nonempty-domain witness. Main coverage is universal over raw/effective inputs. -/
def busRelationalWitness (mode : BusRelation) : BusRelationalChecked :=
  ⟨[⟨⟨1,0,.unsigned⟩,by norm_num [BusExpandMixedLane.Valid]⟩],[⟨⟨1,0,.unsigned⟩,by norm_num [BusExpandMixedLane.Valid]⟩],by decide,by decide,
    by intro l hl;simp only [List.mem_singleton] at hl;subst l;decide,
    by intro l hl;simp only [List.mem_singleton] at hl;subst l;decide,mode⟩

theorem busRelational_raw_admissible (mode : BusRelation) (L : ℕ) (en misc : Bool) :
    busRelationalFullResolve ⟨[1],[0],[0],[1],[0],[0],mode.mode,L,misc,en⟩=
      .ok (.configured (busRelationalWitness mode)) := by
  have hdup : ([1,1,1,1,1,1]:List ℕ).eraseDups=[1] := by decide
  simp [busRelationalFullResolve,busRelationalWidthShutdown,repTo,busExpandDecodeVector,hdup,
    busExpandDecodeLane,busRelational_mode_inverse,busRelationalWitness,
    bind,pure,Except.bind,Except.pure]

/-- Actual run nonidentity: comparison of two zero inputs yields the UInt1 true
bit1, rather than merely copying either input payload0. -/
theorem busRelational_full_nonidentity :
    let p : BusRelationalP := ⟨[1],[0],[0],[1],[0],[0],"a=b",0,false,false⟩
    let v : TV := ⟨{w:=1},0⟩
    ((Netlist.sem 0 (busRelationalFull p) #[#[some v],#[some v]] 0)[0]?.bind (·[0]?)).getD none=
      some ⟨{w:=1},1⟩ ∧ v.val≠(⟨{w:=1},1⟩:TV).val := by
  dsimp only
  constructor
  · have h:=busRelational_full_data _ _ (busRelational_raw_admissible .eq 0 false false) 0 0 0
      #[#[some (⟨{w:=1},0⟩:TV)],#[some (⟨{w:=1},0⟩:TV)]] (by omega)
    exact h.trans (by rfl)
  · decide

/-- All optional PUBLIC word/value/metadata/order clauses are discharged from
actual execution and independently computed input/event histories. -/
theorem busRelational_complete_word (r : BusRelationalChecked) (p : BusRelationalP)
    (ins : RelStreams) (T t : ℕ) (ht : t≤T) :
    let samples := (List.range r.components).map fun q=>busRelationalLaneSample r p ins q t
    match samples.mapM id with
    | none => (((busRelationalCompleteDrawing r p).run ins T)[0]?.bind (·[t]?)).getD none=none
    | some vs => ∃y,(((busRelationalCompleteDrawing r p).run ins T)[0]?.bind (·[t]?)).getD none=some y ∧
        BusCreateWord vs y ∧ y.ty={w:=r.components} ∧ y.bits<2^r.components ∧ y.val=(y.bits:ℤ) ∧
        ∀v∈vs,v.ty={w:=1,bool:=true} := by
  rw [busRelational_complete_data r p ins T t ht]
  exact busRelational_data_word r p ins t

theorem busRelational_full_misc (p : BusRelationalP) (r : BusRelationalChecked)
    (hr : busRelationalFullResolve p=.ok (.configured r)) (fuel T t : ℕ)
    (ins : RelStreams) (ht : t≤T) (hm : p.misc=true) :
    ((Netlist.sem fuel (busRelationalFull p) ins T)[1]?.bind (·[t]?)).getD none=
      busDelayClockSample p.latency (busRelationalRaw ins (2+(if p.en then 1 else 0))) t := by
  simpa [busRelationalFull,hr,bind,pure,Except.bind,Except.pure,Netlist.sem] using
    busRelational_complete_misc r p ins T t ht hm

/-- Full source-wrapper public identity delivery after per-lane service events. -/
theorem busRelational_full_enabled_delivery (p : BusRelationalP) (r : BusRelationalChecked)
    (hr : busRelationalFullResolve p=.ok (.configured r)) (fuel T t : ℕ)
    (ins : RelStreams) (ht : t≤T) (n : ℕ→ℕ) (hen : p.en=true) (hL : 0<p.latency)
    (hnt : ∀q<r.components,n q<t)
    (he : ∀q<r.components,busRelationalEnableEvent ins q (n q)=true)
    (hc : ∀q<r.components,enabledCount (busRelationalEnableEvent ins q) t=
      enabledCount (busRelationalEnableEvent ins q) (n q+1)+(p.latency-1)) :
    ((Netlist.sem fuel (busRelationalFull p) ins T)[0]?.bind (·[t]?)).getD none=
      busPackOptional ((List.range r.components).map fun q=>busRelationalCompareSample r.relation
        (busRelationalOperandA r ins q (n q)) (busRelationalOperandB r ins q (n q))) := by
  simpa [busRelationalFull,hr,bind,pure,Except.bind,Except.pure,Netlist.sem] using
    busRelational_public_enabled_delivery r p ins T t ht n hen hL hnt he hc

/-- Full source-wrapper exact ordinary-L public identity under input-only guard. -/
theorem busRelational_full_disabled_delivery (p : BusRelationalP) (r : BusRelationalChecked)
    (hr : busRelationalFullResolve p=.ok (.configured r)) (fuel T t : ℕ)
    (ins : RelStreams) (ht : t≤T) (hen : p.en=false) (hL : p.latency≤t)
    (ha : ∃v,busRelationalRaw ins 0 t=some v ∧ (busExpandMixedWidths (r.a.map Subtype.val)).sum≤v.ty.w)
    (hb : ∃v,busRelationalRaw ins 1 t=some v ∧ (busExpandMixedWidths (r.b.map Subtype.val)).sum≤v.ty.w) :
    ((Netlist.sem fuel (busRelationalFull p) ins T)[0]?.bind (·[t]?)).getD none=
      busPackOptional ((List.range r.components).map fun q=>busRelationalCompareSample r.relation
        (busRelationalOperandA r ins q (t-p.latency)) (busRelationalOperandB r ins q (t-p.latency))) := by
  simpa [busRelationalFull,hr,bind,pure,Except.bind,Except.pure,Netlist.sem] using
    busRelational_public_disabled_delivery r p ins T t ht hen hL ha hb

end Casper.Blocks
