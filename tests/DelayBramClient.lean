import CasperLean.Candidates

/- Public client: every assertion states its expected result type and uses only
the generated public import. No direct family-module import is permitted here. -/
namespace Casper.DelayBram.Client

open Casper.Blocks Casper.HW

-- Signed configuration and the source's validation order.
example (p : Config) : classify p = .productive ↔ HasOutput p :=
  classify_productive_iff p

example (L : Int) (a dsp : Bool) :
    checked ⟨0,L,dsp,a⟩ = .ok emptyDrawing :=
  zero_priority L a dsp

example (L : Nat) (hL : 1 ≤ L ∧ L+1 ≤ 2^53) (a dsp : Bool) :
    checked ⟨(L : Int)+1,L,dsp,a⟩ = .error sourceError :=
  rejected_boundary L hL a dsp

example :
    checked ⟨-1,2,false,false⟩ = .error addressError ∧
    checked ⟨-1,-4,false,false⟩ = .error addressError ∧
    checked ⟨4,-1,false,false⟩ = .error latencyError ∧
    checked ⟨4,0,false,true⟩ = .error latencyError :=
  negative_witnesses

-- The principal theorem has no input-presence or child-correctness premise.
example (p : Config) (fuel T : Nat) (ins : Inputs) :
    Netlist.sem fuel (checked p) ins T = specification p ins T :=
  complete_contract p fuel T ins

example (p : Config) (nl : Netlist DelayBramV)
    (hnl : checked p = .ok nl) (ins : Inputs) (T : Nat) :
    nl.run ins T = specification p ins T :=
  checked_run_contract p nl hnl ins T

example (p : Config) (ins : Inputs) (T : Nat) :
    (execute p ins T).size = (if HasOutput p then 1 else 0) ∧
      (HasOutput p → ((execute p ins T)[0]!).size = T+1) :=
  ⟨(output_shape p ins T).1,(output_shape p ins T).2.1⟩

-- Arbitrary optional-prefix causality, including inactive configurations.
example (p : Config) (horizon T U t : Nat) (ins ins' : Inputs)
    (h : optionalInputsAgree 2 horizon ins ins') (hT : horizon ≤ T)
    (hU : horizon ≤ U) (ht : t ≤ horizon) :
    sample (execute p ins T) 0 t = sample (execute p ins' U) 0 t :=
  complete_prefix p horizon T U t ins ins' h hT hU ht

-- Independently specified primitive memory and generated-child composition.
example (depth latency T : Nat) (gated : Bool) (ins : Inputs) :
    spramSem depth latency gated ins T =
      #[(Array.range (T+1)).map (optionalRamSpec depth latency gated ins)] :=
  optional_ram_contract depth latency T gated ins

example (ins : Inputs) (T : Nat) :
    delayEnSem ins T =
      #[(List.range (T+1)).toArray.map (optionalRegisterSpec ins)] :=
  optional_register_contract ins T

example (D L : Nat) (dsp : Bool) (hD : L+1 < D) (hL : 2 ≤ L)
    (ins : Inputs) (T : Nat) :
    (delayBramEnabledDrawing D L dsp).run ins T = optionalOutputs D L true ins T :=
  optional_enabled_run D L dsp hD hL ins T

example (D L : Nat) (dsp : Bool) (hD : L+1 < D) (ins : Inputs) (T : Nat) :
    (delayBramSyncDrawing D L dsp).run ins T = optionalOutputs D L false ins T :=
  optional_sync_run D L dsp hD ins T

-- Fixed-format useful-operation contract, retaining arbitrary legal controls.
example (p : Config) (hp : HasOutput p) (fuel T : Nat) (ins : Inputs)
    (ty : Ty) (data : Nat → Nat) (en : Nat → Bool)
    (hin : InputPrefix p ins T ty data en) :
    Netlist.sem fuel (checked p) ins T =
      #[(Array.range (T+1)).map (wordSpec p ty data en)] :=
  typed_contract p hp fuel T ins ty data en hin

example (D : Nat) (data : Nat → Nat) (en : Nat → Bool) (t : Nat) :
    historySpec D 0 data en t = enabledPipeline D data en t :=
  historySpec_pipeline D data en t

example (D : Nat) (hD : 0 < D) (en : Nat → Bool) (t n : Nat) :
    origin D en t = some n ↔ n < t ∧ en n = true ∧
      enabledCount en t = enabledCount en (n+1)+(D-1) :=
  origin_iff D hD en t n

example (D : Nat) (hD : 0 < D) (en : Nat → Bool) (u v n : Nat)
    (hu : origin D en u = some n) (hv : origin D en v = some n) :
    enabledCount en u = enabledCount en v :=
  origin_no_duplication D hD en u v n hu hv

example (D : Nat) (hD : 0 < D) (en : Nat → Bool) (a b u v : Nat)
    (hab : a < b) (hu : origin D en u = some a) (hv : origin D en v = some b) :
    u < v :=
  origin_order D hD en a b u v hab hu hv

example (p : Config) (hp : HasOutput p) (T t n : Nat) (ht : t ≤ T)
    (ins : Inputs) (ty : Ty) (data : Nat → Nat) (en : Nat → Bool)
    (hin : InputPrefix p ins T ty data en)
    (ho : origin p.delayLen.toNat (service p en) t = some n) :
    sample (execute p ins T) 0 t = some ⟨ty,data n⟩ :=
  delivered_event p hp T t n ht ins ty data en hin ho

example (p : Config) (hp : HasOutput p) (T n : Nat) (ins : Inputs)
    (ty : Ty) (data : Nat → Nat) (en : Nat → Bool)
    (hin : InputPrefix p ins T ty data en) (hnT : n+1 ≤ T)
    (hen : service p en n = true)
    (hcount : enabledCount (service p en) (n+1)+(p.delayLen.toNat-1) ≤
      enabledCount (service p en) T) :
    ∃ t, n < t ∧ t ≤ T ∧ origin p.delayLen.toNat (service p en) t = some n ∧
      sample (execute p ins T) 0 t = some ⟨ty,data n⟩ :=
  delivery_progress p hp T n ins ty data en hin hnT hen hcount

example (p : Config) (hp : HasOutput p) (ha : p.async = true)
    (T t : Nat) (ht : t+1 ≤ T) (ins : Inputs) (ty : Ty)
    (data : Nat → Nat) (en : Nat → Bool) (hin : InputPrefix p ins T ty data en)
    (he : en t = false) :
    sample (execute p ins T) 0 (t+1) = sample (execute p ins T) 0 t :=
  enabled_hold p hp ha T t ht ins ty data en hin he

example (p : Config) (hp : HasOutput p) (ty : Ty)
    (data : Nat → Nat) (en : Nat → Bool) (T U t : Nat) (ht : t ≤ T) (hu : t ≤ U) :
    sample (execute p (streamInputs ty data en T) T) 0 t =
      sample (execute p (streamInputs ty data en U) U) 0 t :=
  prefix_consistency p hp ty data en T U t ht hu

-- Exact public interface and generated register wiring.
example (D L : Nat) (dsp : Bool) :
    (∀ k < L-1,
      (delayBramEnabledDrawing D L dsp).driver (.d (k+1)) 2 = some (.en,1) ∧
      (delayBramEnabledDrawing D L dsp).driver (.d (k+1)) 1 =
        some (if k = 0 then .ram else .d k,1)) ∧
    (delayBramEnabledDrawing D L dsp).driver .dout 1 = some (.d (L-1),1) :=
  enabled_chain D L dsp

example (D L : Nat) (hD : L+1 < D) :
    2 ≤ delayBramBitwidth D ∧ D ≤ 2^delayBramBitwidth D ∧
      2 ≤ D-L ∧ D-L-1 < 2^delayBramBitwidth D :=
  address_capacity D L hD

-- State refinements cover physical memory and every emitted register stage.
example (D L T t : Nat) (gated : Bool) (ins : Inputs) :
    let ramIns := optionalRamInputs D L gated ins T
    let depth := 2^delayBramBitwidth D
    (spramState depth gated ramIns t).1.size = depth ∧
    (∀ j, (spramState depth gated ramIns t).1.getD j 0 =
      optionalMemory depth gated ramIns t j) ∧
    (spramState depth gated ramIns t).2 = optionalRead depth gated ramIns t :=
  ram_state_contract D L T t gated ins

example (D L T t j : Nat) (hD : L+1 < D) (ht : t ≤ T+1) (hj : j < D-L)
    (ins : Inputs) (ty : Ty) (data : Nat → Nat) (en : Nat → Bool)
    (hx : ∀ s ≤ T, sample ins 0 s = some ⟨ty,data s⟩)
    (he : ∀ s ≤ T, sample ins 1 s =
      some ⟨{w:=1,bool:=true},if en s then 1 else 0⟩) :
    (spramState (2^delayBramBitwidth D) true (enabledRamInputs D L ins T) t).1[(enabledCount en t+j)%(D-L)]! =
      historySpec (D-L-j) 0 data en t :=
  enabled_memory_slots D L T t j hD ht hj ins ty data en hx he

example (D L k T : Nat) (hD : L+1 < D) (ins : Inputs) (ty : Ty)
    (data : Nat → Nat) (en : Nat → Bool)
    (hx : ∀ s ≤ T, sample ins 0 s = some ⟨ty,data s⟩)
    (he : ∀ s ≤ T, sample ins 1 s =
      some ⟨{w:=1,bool:=true},if en s then 1 else 0⟩) :
    (delayBramEnabledStageStream D L ins T k)[0]?.getD none = some ⟨ty,0⟩ :=
  enabled_stage_initial D L k T hD ins ty data en hx he

-- Nonvacuity is parameterized by every productive configuration and width.
example (p : Config) (hp : HasOutput p) (w : Nat) (hw : 0 < w) :
    let ty : Ty := {w := w}
    let ins := streamInputs ty (fun _ => 1) (fun _ => true) p.delayLen.toNat
    InputPrefix p ins p.delayLen.toNat ty (fun _ => 1) (fun _ => true) ∧
      1 < 2^w ∧ sample (execute p ins p.delayLen.toNat) 0 p.delayLen.toNat = some ⟨ty,1⟩ :=
  productive_witness p hp w hw

-- Concrete actual-netlist witnesses distinguish stalls, equal words, and the repaired boundary.
example (dsp : Bool) :
    let p : Config := ⟨4,2,dsp,true⟩
    let ty : Ty := {w:=8}
    let ins := streamInputs ty (fun t => t+1) witnessEnable 6
    origin 4 witnessEnable 4 = none ∧
    origin 4 witnessEnable 5 = some 0 ∧
    origin 4 witnessEnable 6 = some 2 ∧
    sample (execute p ins 6) 0 4 = some ⟨ty,0⟩ ∧
    sample (execute p ins 6) 0 5 = some ⟨ty,1⟩ ∧
    sample (execute p ins 6) 0 6 = some ⟨ty,3⟩ :=
  enabled_stall_netlist dsp

example (dsp : Bool) :
    let p : Config := ⟨4,2,dsp,false⟩
    let ty : Ty := {w:=8}
    let ins := streamInputs ty (fun _ => 7) (fun _ => true) 5
    origin 4 (fun _ => true) 4 = some 0 ∧
    origin 4 (fun _ => true) 5 = some 1 ∧
    sample (execute p ins 5) 0 4 = some ⟨ty,7⟩ ∧
    sample (execute p ins 5) 0 5 = some ⟨ty,7⟩ :=
  equal_payload_netlist dsp

example (dsp : Bool) (ins : Inputs) (T : Nat) :
    checked ⟨3,1,dsp,true⟩ = .ok (directDrawing 3 dsp) ∧
    publicInputs (directDrawing 3 dsp) = [1,2] ∧
    publicOutputs (directDrawing 3 dsp) = [1] ∧
    (directDrawing 3 dsp).driver .dout 1 = some (.ram,1) ∧
    execute ⟨3,1,dsp,true⟩ ins T = #[optionalRamArray 3 1 true ins T] :=
  latency_one_constructed dsp ins T

example (D : Nat) (dsp : Bool) :
    (directDrawing D dsp).prim .counter = some (delayBramEnabledCounter D 1 dsp) :=
  direct_counter D dsp

example (D : Nat) (dsp : Bool) :
    let executable := ((drawing D 1 dsp true).prim .counter).map
      (fun p => counterImplementation p.params)
    let placed := ((generatedNodes D 1 dsp true).find? (fun c => c.id = .counter)).map
      (fun c => counterImplementation c.params)
    executable = placed ∧ executable = some
      [("use_behavioral_HDL",if dsp then "off" else "on"),
       ("use_rpm",if dsp then "on" else "off"),
       ("implementation",if dsp then "DSP48" else "Fabric")] :=
  latency_one_counter_agreement D dsp

example (n : Nat) (h : 2 ≤ n) :
    delayBramBitwidth (2^n) = n ∧ delayBramBitwidth (2^n+1) = n+1 :=
  width_boundary n h

example (L : Nat) (hl : 1 ≤ L) (hu : L+2 ≤ 2^53) (a dsp : Bool) :
    addressCount (L+2) L = 2 ∧
    checked ⟨↑(L+2 : Nat),L,dsp,a⟩ = .ok (drawing (L+2) L dsp a) :=
  two_addresses L hl hu a dsp

example (p : Config) (hp : HasOutput p) :
    ∃ g, checked p = .ok g ∧ g.blocks.map Prod.fst =
      (generatedNodes p.delayLen.toNat p.bramLatency.toNat p.useDsp48 p.async).map Child.id ∧
      g.wires = generatedWires p.bramLatency.toNat p.async :=
  checked_inventory p hp

example :
    sample (execute maskDefaults metadataChangeInputs 5) 0 4 = some ⟨{w:=8},1⟩ ∧
    sample (execute maskDefaults metadataChangeInputs 5) 0 5 = some ⟨{w:=8},300⟩ :=
  metadata_change_netlist

example :
    sample (execute maskDefaults missingDataInputs 6) 0 0 = some ⟨{w:=8},0⟩ ∧
    sample (execute maskDefaults missingDataInputs 6) 0 4 = none ∧
    sample (execute maskDefaults missingDataInputs 6) 0 6 = some ⟨{w:=8},1⟩ :=
  missing_data_netlist

example :
    decode ⟨{w:=8,arith:=.signed,bp:=2},252⟩ = -1 ∧
    decode ⟨{w:=8,arith:=.unsigned,bp:=2},252⟩ = 63 ∧
    decode ⟨{w:=8,arith:=.signed,bp:= -1},252⟩ = -8 :=
  signed_decode_witness

open Casper.DelayBram.Mask

-- UTF-16 code units for DelayLen. The supplied value overrides the fallback zero.
example : getVar "DelayLen"
    [.array .char [1,8] [num 68,num 101,num 108,num 97,num 121,num 76,num 101,num 110] false,
     double 7] = double 7 :=
  getVar_char "DelayLen" (double 7) [] (by decide)

example : named (.array .char [1,2] [num 55348,num 56606] false) "𝄞" = true :=
  (named_array_iff ..).mpr ⟨rfl,rfl,rfl⟩

example : emptyValue (.array .double [0,2] [] false) = true ∧
    emptyValue (.cell [2,0] []) = true ∧ emptyValue (.cell [2,3,0,4] []) = true :=
  ⟨(empty_array_iff ..).mpr (by decide), (empty_cell_iff ..).mpr (by decide),
   (empty_cell_iff ..).mpr (by decide)⟩

example (h : Hash) (ctx : Context) (old : Live) (eval : Value → Evaluation)
    (hm : ctx.maskType = "delay_bram") (hb : ctx.busy = false)
    (he : eval (text "bram_latency") = .failed) :
    applyEdit h ctx old
      (callback (double 0) (.array .double [0,2] [] false) (text "off") (text "off"))
      eval (fun _ => .rebuild false) =
      ⟨.evalError,old,[.mask,.guard,.resolve,.validate,.evalEmpty]⟩ :=
  zero_empty_latency_failed h ctx old eval _ .double [0,2] hm hb (by decide) he

example (h : Hash) (ctx : Context) (old : Live) (xs : Args)
    (ev : Value → Evaluation) (probe : Config → Probe) (e : String)
    (hm : ctx.maskType = "delay_bram") (hb : ctx.busy = false) (he : resolve xs = .error e) :
    applyEdit h ctx old xs ev probe = ⟨.rejected e,old,[.mask,.guard,.resolve,.validate]⟩ :=
  rejected_unchanged h ctx old xs ev probe e hm hb he

example (h : Hash) (a b : Args) (n : Int) (c c' : Kind) (hn : c ≠ c') :
    sameState h (save h false (a ++ scalar c n :: b)) (a ++ scalar c' n :: b) = false :=
  cache_class_change h a b n c c' hn

example (xs : Args) (p : Config) (h : resolve xs = .ok p) :
    p.delayLen = 0 ∨ HasOutput p := accepted_typed xs p h

end Casper.DelayBram.Client
