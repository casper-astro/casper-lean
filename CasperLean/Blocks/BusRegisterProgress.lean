import CasperLean.Blocks.BusRegisterContract
import CasperLean.Blocks.BusRegisterProperties

namespace Casper.Blocks.BusRegister
open Casper.HW Casper.HW.Netlist

/-! Productive public-port witnesses. These construct the environment, rather
than assume a child or parent output contract. Every theorem quantifies over
arbitrary finite horizons; the payload function itself has unbounded domain. -/

def serviceSamples (T : ℕ) (values : ℕ → TV) : Stream :=
  (List.range (T+1)).toArray.map fun t => some (values t)

/-- A canonical packed Boolean bus, with one identical bit per control lane. -/
def serviceControl (N b : ℕ) : TV :=
  ⟨{w:=N},Casper.concat (List.replicate N (b,1))⟩

/-- A complete finite public input environment for every port configuration.
Reset is low and every provided enable is high. Raw data words are arbitrary;
the exact-value corollary states the canonical-width fit condition separately. -/
def serviceInputs (ws : List ℕ) (r e m : Bool) (x : ℕ → ℕ)
    (misc : ℕ → TV) (T : ℕ) : Outputs :=
  #[serviceSamples T (fun t => ⟨{w:=ws.sum},x t⟩)] ++
  (if r then #[serviceSamples T (fun _ => serviceControl ws.length 0)] else #[]) ++
  (if e then #[serviceSamples T (fun _ => serviceControl ws.length 1)] else #[]) ++
  (if m then #[serviceSamples T misc] else #[])

@[simp] theorem serviceSamples_sample (T t : ℕ) (values : ℕ → TV) (ht : t≤T) :
    (serviceSamples T values)[t]?.getD none=some (values t) := by
  simp [serviceSamples,show t<T+1 by omega]

theorem service_sample_data (ws : List ℕ) (r e m : Bool) (x : ℕ → ℕ)
    (misc : ℕ → TV) (T t : ℕ) (ht : t≤T) :
    sample (serviceInputs ws r e m x misc T) 1 t=some ⟨{w:=ws.sum},x t⟩ := by
  cases r <;> cases e <;> cases m <;>
    simp [sample,serviceInputs,serviceSamples,show t<T+1 by omega]

theorem service_sample_reset (ws : List ℕ) (e m : Bool) (x : ℕ → ℕ)
    (misc : ℕ → TV) (T t : ℕ) (ht : t≤T) :
    sample (serviceInputs ws true e m x misc T) resetPort t=
      some (serviceControl ws.length 0) := by
  cases e <;> cases m <;>
    simp [sample,serviceInputs,serviceSamples,resetPort,show t<T+1 by omega]

theorem service_sample_enable (ws : List ℕ) (r m : Bool) (x : ℕ → ℕ)
    (misc : ℕ → TV) (T t : ℕ) (ht : t≤T) :
    sample (serviceInputs ws r true m x misc T) (enablePort r) t=
      some (serviceControl ws.length 1) := by
  cases r <;> cases m <;>
    simp [sample,serviceInputs,serviceSamples,enablePort,show t<T+1 by omega]

theorem service_sample_misc (ws : List ℕ) (r e : Bool) (x : ℕ → ℕ)
    (misc : ℕ → TV) (T t : ℕ) (ht : t≤T) :
    sample (serviceInputs ws r e true x misc T) (miscPort r e) t=some (misc t) := by
  cases r <;> cases e <;>
    simp [sample,serviceInputs,serviceSamples,miscPort,show t<T+1 by omega]

theorem service_dataHistory (ws : List ℕ) (r e m : Bool) (x : ℕ → ℕ)
    (misc : ℕ → TV) (T q t : ℕ) (hq : q<ws.length) (ht : t≤T) :
    dataHistory ws (serviceInputs ws r e m x misc T) q t=
      some ⟨{w:=ws.getD q 0},Casper.field ws (x t) q⟩ := by
  rw [dataHistory,service_sample_data ws r e m x misc T t ht]
  exact dataSample_full ws q (x t) hq

theorem service_resetHistory (ws : List ℕ) (e m : Bool) (x : ℕ → ℕ)
    (misc : ℕ → TV) (T q t : ℕ) (hq : q<ws.length) (ht : t≤T) :
    resetHistory ws.length (serviceInputs ws true e m x misc T) q t=
      some (BusRegisterHistory.control false) := by
  rw [resetHistory,service_sample_reset ws e m x misc T t ht]
  simpa [serviceControl,BusRegisterHistory.control] using
    controlSample_constant ws.length q 0 hq (by decide)

theorem service_enableHistory (ws : List ℕ) (r m : Bool) (x : ℕ → ℕ)
    (misc : ℕ → TV) (T q t : ℕ) (hq : q<ws.length) (ht : t≤T) :
    enableHistory ws.length r (serviceInputs ws r true m x misc T) q t=
      some (BusRegisterHistory.control true) := by
  rw [enableHistory,service_sample_enable ws r m x misc T t ht]
  simpa [serviceControl,BusRegisterHistory.control] using
    controlSample_constant ws.length q 1 hq (by decide)

theorem service_controls (ws : List ℕ) (r e m : Bool) (x : ℕ → ℕ)
    (misc : ℕ → TV) (T q t : ℕ) (hq : q<ws.length) (ht : t≤T) :
    BusRegisterHistory.resetActive r
        (resetHistory ws.length (serviceInputs ws r e m x misc T) q t)=false ∧
    BusRegisterHistory.enableActive e
        (enableHistory ws.length r (serviceInputs ws r e m x misc T) q t)=true := by
  constructor
  · cases r with
    | false => simp [BusRegisterHistory.resetActive]
    | true =>
      rw [service_resetHistory ws e m x misc T q t hq ht]
      simp [BusRegisterHistory.resetActive]
  · cases e with
    | false => simp [BusRegisterHistory.enableActive]
    | true =>
      rw [service_enableHistory ws r m x misc T q t hq ht]
      simp [BusRegisterHistory.enableActive]

theorem service_supplied (ws : List ℕ) (r e m : Bool) (x : ℕ → ℕ)
    (misc : ℕ → TV) (T q t : ℕ) (hq : q<ws.length) (ht : t≤T) :
    BusRegisterHistory.supplied r e
      (dataHistory ws (serviceInputs ws r e m x misc T) q t)
      (resetHistory ws.length (serviceInputs ws r e m x misc T) q t)
      (enableHistory ws.length r (serviceInputs ws r e m x misc T) q t)=true := by
  apply BusRegisterHistory.supplied_of_present
  · rw [service_dataHistory ws r e m x misc T q t hq ht]
    rfl
  · intro hr
    subst r
    rw [service_resetHistory ws e m x misc T q t hq ht]
    rfl
  · intro he
    subst e
    rw [service_enableHistory ws r m x misc T q t hq ht]
    rfl

theorem service_live (ws : List ℕ) (r e m : Bool) (x : ℕ → ℕ)
    (misc : ℕ → TV) (T q t : ℕ) (hq : q<ws.length) (ht : t≤T+1) :
    BusRegisterHistory.live r e
      (dataHistory ws (serviceInputs ws r e m x misc T) q)
      (resetHistory ws.length (serviceInputs ws r e m x misc T) q)
      (enableHistory ws.length r (serviceInputs ws r e m x misc T) q) t=true := by
  rw [BusRegisterHistory.live_eq_true_iff]
  constructor
  · rw [service_dataHistory ws r e m x misc T q 0 hq (Nat.zero_le T)]
    rfl
  · intro k hk
    exact service_supplied ws r e m x misc T q k hq (by omega)

/-- The captured event is clock t for every lane, independent of all payloads. -/
theorem service_lane_origin (ws : List ℕ) (r e m : Bool) (x : ℕ → ℕ)
    (misc : ℕ → TV) (T q t : ℕ) (hq : q<ws.length) (ht : t≤T) :
    laneOrigin ws.length r e (serviceInputs ws r e m x misc T) q (t+1)=
      .loadedAt t := by
  apply BusRegisterHistory.origin_load
  · exact (service_controls ws r e m x misc T q t hq ht).1
  · exact (service_controls ws r e m x misc T q t hq ht).2

/-- Every lane is present and contains its own field of the preceding input. -/
theorem service_laneSpec (ws : List ℕ) (r e m : Bool) (x : ℕ → ℕ)
    (misc : ℕ → TV) (T q t : ℕ) (hq : q<ws.length) (ht : t≤T) :
    laneSpec ws r e (serviceInputs ws r e m x misc T) q (t+1)=
      some ⟨{w:=ws.getD q 0},Casper.field ws (x t) q⟩ := by
  have hl := service_live ws r e m x misc T q (t+1) hq (by omega)
  have ho := service_lane_origin ws r e m x misc T q t hq ht
  unfold laneOrigin at ho
  simp only [laneSpec,BusRegisterHistory.historySpec,hl,↓reduceIte,ho,
    BusRegisterHistory.originValue]
  exact service_dataHistory ws r e m x misc T q t hq ht

private theorem service_pack_fields (ws : List ℕ) (x : ℕ) :
    packValues ((List.range ws.length).map fun q =>
      (⟨{w:=ws.getD q 0},Casper.field ws x q⟩ : TV))=
      ⟨{w:=ws.sum},x % 2^ws.sum⟩ := by
  have hwidths : (List.range ws.length).map (fun q => ws.getD q 0)=ws := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [List.getElem?_eq_getElem hj]
  have hwords : (List.range ws.length).map (fun q => (Casper.field ws x q,ws.getD q 0))=
      Casper.busFields ws x := by
    apply List.ext_getElem
    · simp [Casper.busFields]
    · intro i hi hj
      have hi' : i<ws.length := by simpa using hi
      simp [Casper.busFields,List.getElem?_eq_getElem hi']
  simp only [packValues,List.map_map,Function.comp_def]
  rw [hwidths,hwords,Casper.concat_busFields]

theorem service_dataSpec (ws : List ℕ) (r e m : Bool) (x : ℕ → ℕ)
    (misc : ℕ → TV) (T t : ℕ) (ht : t≤T) :
    dataSpec ws r e (serviceInputs ws r e m x misc T) (t+1)=
      some ⟨{w:=ws.sum},x t % 2^ws.sum⟩ := by
  have hlanes : ((List.range ws.length).map fun q =>
      laneSpec ws r e (serviceInputs ws r e m x misc T) q (t+1))=
      (List.range ws.length).map (fun q =>
        some (⟨{w:=ws.getD q 0},Casper.field ws (x t) q⟩ : TV)) := by
    apply List.map_congr_left
    intro q hq
    exact service_laneSpec ws r e m x misc T q t (List.mem_range.mp hq) ht
  unfold dataSpec
  rw [hlanes]
  have hp := packSample_present ((List.range ws.length).map fun q =>
    (⟨{w:=ws.getD q 0},Casper.field ws (x t) q⟩ : TV))
  simp only [List.map_map,Function.comp_def] at hp
  rw [hp,service_pack_fields]

/-- Productive whole-parent theorem: every input event produces a present
canonical packed word exactly one clock later. Arbitrary raw words are retained
modulo the declared width; no input-side equality to the implementation is assumed. -/
theorem service_run_data (ws : List ℕ) (hn : 0<ws.length) (hw : ∀ w∈ws, 0<w)
    (r e m : Bool) (x : ℕ → ℕ) (misc : ℕ → TV) (T t : ℕ) (ht : t+1≤T) :
    sample ((drawing ws r e m).run (serviceInputs ws r e m x misc T) T) 1 (t+1)=
      some ⟨{w:=ws.sum},x t % 2^ws.sum⟩ := by
  change (((drawing ws r e m).run (serviceInputs ws r e m x misc T) T)[0]?.bind
    (·[t+1]?)).getD none=_
  rw [data_output ws hn hw r e m _ T (t+1) ht]
  exact service_dataSpec ws r e m x misc T t (by omega)

/-- On legal full-width words there is no numerical error, loss or bit change. -/
theorem service_run_data_exact (ws : List ℕ) (hn : 0<ws.length) (hw : ∀ w∈ws, 0<w)
    (r e m : Bool) (x : ℕ → ℕ) (misc : ℕ → TV) (T t : ℕ) (ht : t+1≤T)
    (hfit : x t<2^ws.sum) :
    sample ((drawing ws r e m).run (serviceInputs ws r e m x misc T) T) 1 (t+1)=
      some ⟨{w:=ws.sum},x t⟩ := by
  simpa only [Nat.mod_eq_of_lt hfit] using service_run_data ws hn hw r e m x misc T t ht

/-- Distinct clock events remain distinct even when their data words are equal. -/
theorem service_identity (ws : List ℕ) (r e m : Bool) (x : ℕ → ℕ)
    (misc : ℕ → TV) (T q a b : ℕ) (hq : q<ws.length)
    (ha : a+1≤T) (hb : b+1≤T) :
    laneOrigin ws.length r e (serviceInputs ws r e m x misc T) q (a+1)=
      laneOrigin ws.length r e (serviceInputs ws r e m x misc T) q (b+1) ↔ a=b := by
  rw [service_lane_origin ws r e m x misc T q a hq (by omega),
    service_lane_origin ws r e m x misc T q b hq (by omega)]
  simp

/-- Delivery and event identity hold together for the actual public runner. -/
theorem service_event_progress (ws : List ℕ) (hn : 0<ws.length) (hw : ∀ w∈ws, 0<w)
    (r e m : Bool) (x : ℕ → ℕ) (misc : ℕ → TV) (T t : ℕ) (ht : t+1≤T) :
    sample ((drawing ws r e m).run (serviceInputs ws r e m x misc T) T) 1 (t+1)=
        some ⟨{w:=ws.sum},x t % 2^ws.sum⟩ ∧
    ∀ q<ws.length,
      laneOrigin ws.length r e (serviceInputs ws r e m x misc T) q (t+1)=.loadedAt t ∧
      laneSpec ws r e (serviceInputs ws r e m x misc T) q (t+1)=
        some ⟨{w:=ws.getD q 0},Casper.field ws (x t) q⟩ := by
  refine ⟨service_run_data ws hn hw r e m x misc T t ht,?_⟩
  intro q hq
  exact ⟨service_lane_origin ws r e m x misc T q t hq (by omega),
    service_laneSpec ws r e m x misc T q t hq (by omega)⟩

/-- Service carries the capture clock through the actual primitive branches.
The annotation is proof-only; its erasure is the existing lane execution. -/
theorem service_laneAnnotated (ws : List ℕ) (r e m : Bool) (x : ℕ → ℕ)
    (misc : ℕ → TV) (T q t : ℕ) (hq : q<ws.length) (ht : t≤T) :
    laneAnnotated ws r e (serviceInputs ws r e m x misc T) q (t+1)=
      some (⟨{w:=ws.getD q 0},Casper.field ws (x t) q⟩,
        BusRegisterHistory.Origin.loadedAt t) := by
  rw [lane_annotated_load ws r e (serviceInputs ws r e m x misc T) q t
    (service_live ws r e m x misc T q t hq (by omega))
    (service_supplied ws r e m x misc T q t hq ht)
    (service_controls ws r e m x misc T q t hq ht).1
    (service_controls ws r e m x misc T q t hq ht).2]
  rw [service_dataHistory ws r e m x misc T q t hq ht]
  rfl

/-- Actual public delivery and operational capture identity are productive
for every positive configuration and every finite service horizon. -/
theorem service_causal_progress (ws : List ℕ) (hn : 0<ws.length)
    (hw : ∀ w∈ws,0<w) (r e m : Bool) (x : ℕ → ℕ) (misc : ℕ → TV)
    (T t : ℕ) (ht : t+1≤T) :
    sample ((drawing ws r e m).run (serviceInputs ws r e m x misc T) T) 1 (t+1)=
        some ⟨{w:=ws.sum},x t % 2^ws.sum⟩ ∧
    ∀ q<ws.length,
      laneAnnotated ws r e (serviceInputs ws r e m x misc T) q (t+1)=
        some (⟨{w:=ws.getD q 0},Casper.field ws (x t) q⟩,
          BusRegisterHistory.Origin.loadedAt t) := by
  refine ⟨service_run_data ws hn hw r e m x misc T t ht,?_⟩
  intro q hq
  exact service_laneAnnotated ws r e m x misc T q t hq (by omega)

/-- Equal payloads cannot collapse operationally distinct capture clocks. -/
theorem service_causal_identity (ws : List ℕ) (r e m : Bool) (x : ℕ → ℕ)
    (misc : ℕ → TV) (T q a b : ℕ) (hq : q<ws.length)
    (ha : a+1≤T) (hb : b+1≤T) :
    (laneAnnotated ws r e (serviceInputs ws r e m x misc T) q (a+1)).map Prod.snd =
      (laneAnnotated ws r e (serviceInputs ws r e m x misc T) q (b+1)).map Prod.snd ↔ a=b := by
  rw [service_laneAnnotated ws r e m x misc T q a hq (by omega),
    service_laneAnnotated ws r e m x misc T q b hq (by omega)]
  simp

theorem service_run_misc (ws : List ℕ) (hn : 0<ws.length) (hw : ∀ w∈ws, 0<w)
    (r e : Bool) (x : ℕ → ℕ) (misc : ℕ → TV) (T t : ℕ) (ht : t+1≤T) :
    sample ((drawing ws r e true).run (serviceInputs ws r e true x misc T) T) 2 (t+1)=
      some (misc t) := by
  change (((drawing ws r e true).run (serviceInputs ws r e true x misc T) T)[1]?.bind
    (·[t+1]?)).getD none=_
  rw [misc_output ws hn hw r e _ T (t+1) ht]
  simp only [miscSpec,service_sample_misc ws r e x misc T (t+1) ht,
    Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,↓reduceIte,Nat.add_sub_cancel]
  exact service_sample_misc ws r e x misc T t (by omega)

theorem serviceControl_fits (N b : ℕ) (hb : b<2) :
    (serviceControl N b).bits<2^(serviceControl N b).ty.w := by
  have hf : Casper.Fits (List.replicate N (b,1)) := by
    intro p hp
    have he : p=(b,1) := (List.mem_replicate.mp hp).2
    subst p
    simpa using hb
  simpa [serviceControl] using Casper.concat_lt (List.replicate N (b,1)) hf

/-- Each source array in the constructed environment is full-length and every
clock carries a fitted value. Thus the productive domain has legal witnesses. -/
theorem serviceInputs_legal (ws : List ℕ) (r e m : Bool) (x : ℕ → ℕ)
    (misc : ℕ → TV) (T : ℕ) (hx : ∀ t≤T, x t<2^ws.sum)
    (hm : ∀ t≤T, (misc t).bits<2^(misc t).ty.w) :
    ∀ source∈serviceInputs ws r e m x misc T,
      source.size=T+1 ∧ ∀ t≤T, ∃ v, source[t]?.getD none=some v ∧ v.bits<2^v.ty.w := by
  let good := fun source : Stream => source.size=T+1 ∧
    ∀ t≤T, ∃ v, source[t]?.getD none=some v ∧ v.bits<2^v.ty.w
  have hall : ∀ values : ℕ → TV, (∀ t≤T, (values t).bits<2^(values t).ty.w) →
      good (serviceSamples T values) := by
    intro values hvalues
    refine ⟨by simp [serviceSamples],?_⟩
    intro t ht
    exact ⟨values t,serviceSamples_sample T t values ht,hvalues t ht⟩
  have hd := hall (fun t => (⟨{w:=ws.sum},x t⟩ : TV)) hx
  have hr := hall (fun _ => serviceControl ws.length 0)
    (fun _ _ => serviceControl_fits ws.length 0 (by decide))
  have he := hall (fun _ => serviceControl ws.length 1)
    (fun _ _ => serviceControl_fits ws.length 1 (by decide))
  have hmi := hall misc hm
  change ∀ source∈serviceInputs ws r e m x misc T, good source
  cases r <;> cases e <;> cases m <;> simp [serviceInputs,hd,hr,he,hmi]

private theorem service_widthSum_pos (ws : List ℕ) (hn : 0<ws.length)
    (hw : ∀ w∈ws, 0<w) : 0<ws.sum := by
  cases ws with
  | nil => simp at hn
  | cons w ws =>
    have h := hw w (by simp)
    simp only [List.sum_cons]
    omega

/-- A concrete nonzero legal producer exists for every positive configuration,
all reset/enable/misc combinations, and every horizon containing one transition. -/
theorem service_nonzero (ws : List ℕ) (hn : 0<ws.length) (hw : ∀ w∈ws, 0<w)
    (r e m : Bool) (T : ℕ) (hT : 1≤T) :
    sample ((drawing ws r e m).run
      (serviceInputs ws r e m (fun _ => 1) (fun _ => ⟨{w:=1},1⟩) T) T) 1 1=
      some ⟨{w:=ws.sum},1⟩ := by
  have hfit : 1<2^ws.sum := Nat.one_lt_pow (Nat.ne_of_gt (service_widthSum_pos ws hn hw)) (by decide)
  exact service_run_data_exact ws hn hw r e m (fun _ => 1)
    (fun _ => ⟨{w:=1},1⟩) T 0 hT hfit

/-- Nonvacuity is constructive for every positive family configuration: a full,
fitted public input environment actually produces a nonzero output word. -/
theorem productive_environment (ws : List ℕ) (hn : 0<ws.length) (hw : ∀ w∈ws, 0<w)
    (r e m : Bool) (T : ℕ) (hT : 1≤T) :
    ∃ ins : Outputs,
      (∀ source∈ins, source.size=T+1 ∧
        ∀ t≤T, ∃ v, source[t]?.getD none=some v ∧ v.bits<2^v.ty.w) ∧
      sample ((drawing ws r e m).run ins T) 1 1=some ⟨{w:=ws.sum},1⟩ := by
  refine ⟨serviceInputs ws r e m (fun _ => 1) (fun _ => ⟨{w:=1},1⟩) T,?_,
    service_nonzero ws hn hw r e m T hT⟩
  apply serviceInputs_legal
  · intro t ht
    exact Nat.one_lt_pow (Nat.ne_of_gt (service_widthSum_pos ws hn hw)) (by decide)
  · intro t ht
    decide

/-! Closed distinguishing witnesses use the proved parent bridge and kernel
reduction of the independent specification. They are not substituted for the
quantified theorems above. -/

def controlWitnessInputs : Outputs :=
  #[#[some ⟨{w:=4},9⟩,some ⟨{w:=4},6⟩,some ⟨{w:=4},15⟩,some ⟨{w:=4},0⟩],
    #[some ⟨{w:=2},0⟩,some ⟨{w:=2},2⟩,some ⟨{w:=2},0⟩,some ⟨{w:=2},0⟩],
    #[some ⟨{w:=2},3⟩,some ⟨{w:=2},1⟩,some ⟨{w:=2},0⟩,some ⟨{w:=2},3⟩],
    #[some ⟨{w:=8},10⟩,some ⟨{w:=8},20⟩,some ⟨{w:=8},30⟩,some ⟨{w:=8},40⟩]]

/-- Reset of the MSB lane wins over its disabled enable; the other lane loads.
At the next all-disabled cycle data holds while the independent misc path advances. -/
theorem control_priority_stall_misc_witness :
    let output := (drawing [2,2] true true true).run controlWitnessInputs 3
    sample output 1 0=some ⟨{w:=4},0⟩ ∧
    sample output 1 1=some ⟨{w:=4},9⟩ ∧
    sample output 1 2=some ⟨{w:=4},2⟩ ∧
    sample output 1 3=some ⟨{w:=4},2⟩ ∧
    sample output 2 2=some ⟨{w:=8},20⟩ ∧
    sample output 2 3=some ⟨{w:=8},30⟩ := by
  rw [drawing_run_contract [2,2] (by decide) (by simp) true true true]
  decide +kernel

/-- The source slices relative to the actual input MSB. A wider input therefore
does not behave as an unconditional low-four-bit mask. -/
theorem wider_input_witness :
    sample ((drawing [2,2] false false false).run
      #[#[some ⟨{w:=5},23⟩,some ⟨{w:=5},23⟩]] 1) 1 1=some ⟨{w:=4},11⟩ := by
  rw [drawing_run_contract [2,2] (by decide) (by simp) false false false]
  decide +kernel

/-- An undersized data bus makes the low lane absent, so packing cannot produce
a complete public word, even when the upper lane has a value. -/
theorem short_input_witness :
    sample ((drawing [2,2] false false false).run
      #[#[some ⟨{w:=3},7⟩,some ⟨{w:=3},7⟩]] 1) 1 1=none := by
  rw [drawing_run_contract [2,2] (by decide) (by simp) false false false]
  decide +kernel

end Casper.Blocks.BusRegister
