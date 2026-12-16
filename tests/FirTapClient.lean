import CasperLean.Candidates

/- External API client. Every check applies an exported theorem to symbolic
parameters with an explicit result type; no client theorem is added. -/
namespace Casper.FirTap.Client
open Casper.HW Casper.Fixed

section
variable (c : Config) (input : Inputs) (o : Output) (fuel t T : ℕ)
variable (p : Params) (r : Inherited)

#check (source_structure c :
  (drawing c).blocks.length = 11 ∧ (drawing c).wires.length = 10 ∧
  ((drawing c).blocks.map fun b => (drawing c).name b.1) =
    ["a","b","Constant","Mult0","Mult1","Register0","Register1",
     "a_out","b_out","real","imag"])

#check (public_interface c :
  [(drawing c).prim .a,(drawing c).prim .b] =
    [some (.inport 1),some (.inport 2)] ∧
  [(drawing c).prim .aOut,(drawing c).prim .bOut,
   (drawing c).prim .real,(drawing c).prim .imag] =
    [some (.outport 1),some (.outport 2),some (.outport 3),some (.outport 4)])

#check (no_control_ports c :
  ((drawing c).blocks.map fun b => b.2.arity) = [0,0,0,2,2,1,1,1,1,1,1])

#check (configuration_coverage p r :
  (p.coeffWidth = 0 ∧ resolve p r = .ok none) ∨
  (p.coeffWidth < 0 ∧ resolve p r = .error .negativeWidth) ∨
  (0 < p.coeffWidth ∧ p.latency < 0 ∧ resolve p r = .error .negativeLatency) ∨
  (0 < p.coeffWidth ∧ 0 ≤ p.latency ∧
    resolve p r = .ok
      (some ⟨p.coeffWidth.toNat,p.coeffBP,p.factorCode,p.latency.toNat,r⟩)))

variable (hw : 0 < p.coeffWidth) (hl : 0 ≤ p.latency)
#check (resolve_active p r hw hl :
  resolve p r = .ok
    (some ⟨p.coeffWidth.toNat,p.coeffBP,p.factorCode,p.latency.toNat,r⟩))

#check (resolve_zero {coeffWidth := 0, latency := -3} r rfl :
  resolve {coeffWidth := 0, latency := -3} r = .ok none)
#check (library_default_empty r : resolve ({} : Params) r = .ok none)

variable (old : Netlist Node) (cacheHit : Bool)
#check (initialize_mask_priority cacheHit old p r :
  initializeGraph false cacheHit old p r = .error .maskMismatch)
#check (initialize_cache_preserves old p r : initializeGraph true true old p r = .ok old)
#check (initialize_fresh old p r : initializeGraph true false old p r = generate p r)
#check (empty_execution input fuel t o.node : empty.eval input fuel t o.node 1 = none)

#check (eval_contract c input o fuel t :
  (drawing c).eval input (fuel+3) t o.node 1 = spec c input o t)

variable (hf : 3 ≤ fuel)
#check (eval_sufficient_fuel c input o fuel t hf :
  (drawing c).eval input fuel t o.node 1 = spec c input o t)
#check (execute_correct c input o t : execute c input o t = spec c input o t)

#check (run_correct c input T :
  run c input T = #[
    (List.range (T+1)).toArray.map (spec c input .aOut),
    (List.range (T+1)).toArray.map (spec c input .bOut),
    (List.range (T+1)).toArray.map (spec c input .real),
    (List.range (T+1)).toArray.map (spec c input .imag)])
#check (run_shape c input T :
  (run c input T).size = 4 ∧ ∀ stream ∈ run c input T, stream.size = T+1)

variable (U : ℕ) (ht : t ≤ T) (hu : t ≤ U)
#check (run_sample c input o T t ht :
  ((run c input T).getD (o.port-1) #[]).getD t none = spec c input o t)
#check (prefix_consistent c input o T U t ht hu :
  ((run c input T).getD (o.port-1) #[]).getD t none =
    ((run c input U).getD (o.port-1) #[]).getD t none)

variable (s : ℕ) (v now : TV)
  (hOrig : input o.lane.port s = some v)
  (hCurrent : input o.lane.port (s+o.delay c) = some now)
#check (output_delivery c input o s v now hOrig hCurrent :
  execute c input o (s+o.delay c) = some (o.transform c v))

variable (hBefore : t < o.delay c) (hPresent : input o.lane.port t = some v)
#check (output_startup c input o t v hBefore hPresent :
  execute c input o t = some {o.transform c v with bits := 0})

variable (hTotal : TotalInputs input)
#check (progress c input hTotal o s :
  ∃ value, input o.lane.port s = some value ∧
    execute c input o (s+o.delay c) = some (o.transform c value))
#check (total_witness v now :
  TotalInputs (fun port _ => if port = 1 then some v else some now))

variable (other : Inputs)
  (hPast : ∀ clock ≤ t, input o.lane.port clock = other o.lane.port clock)
#check (causal c input other o t hPast : execute c input o t = execute c other o t)

variable (xs : Array (Array (Option TV)))
#check (arrays_contract c xs o T t ht :
  ((runArrays c xs T).getD (o.port-1) #[]).getD t none =
    spec c (arrayInputs xs) o t)

#check (resolved_contract p r input o t :
  resolvedExecute p r input o t =
    if p.coeffWidth = 0 then .ok none
    else if p.coeffWidth < 0 then .error .negativeWidth
    else if p.latency < 0 then .error .negativeLatency
    else .ok
      (spec ⟨p.coeffWidth.toNat,p.coeffBP,p.factorCode,p.latency.toNat,r⟩ input o t))

variable (hWidth : 0 < c.width)
#check (coefficient_metadata c : (coefficient c).ty = coefficientType c)
#check (coefficient_bits_bound c : (coefficient c).bits < 2^c.width)
#check (coefficient_decoded c hWidth :
  (coefficient c).val =
    fit .saturate (c.inherited.coeffArith = .signed ∧ ¬c.inherited.coeffBool)
      c.width c.code)

variable (k x : TV) (a : Arith) (q : Quant) (overflow : Ovf)
  (hProductWidth : 0 < k.ty.w+x.ty.w)
#check (product_full_metadata k x :
  (product .full k x).ty.w = k.ty.w+x.ty.w ∧
  (product .full k x).ty.bp = k.ty.bp+x.ty.bp ∧
  (product .full k x).ty.arith =
    (if k.ty.arith = .signed ∨ x.ty.arith = .signed then .signed else .unsigned) ∧
  (product .full k x).ty.bool = false)
#check (product_full_decoded k x hProductWidth :
  (product .full k x).val =
    fit .wrap (k.ty.arith = .signed ∨ x.ty.arith = .signed)
      (k.ty.w+x.ty.w) (k.val*x.val))
#check (product_user_metadata a q overflow k x :
  (product (.user a q overflow) k x).ty = ⟨18,a,17,false⟩)
#check (product_user_decoded a q overflow k x :
  (product (.user a q overflow) k x).val =
    fit overflow (a = .signed) 18
      (requant q (k.val*x.val) (k.ty.bp+x.ty.bp) 17))

variable (hkFitted : Fitted k) (hxFitted : Fitted x)
#check (product_full_exact k x hkFitted hxFitted :
  (product .full k x).val = k.val*x.val)

variable (hNotBool : c.inherited.coeffBool = false)
#check (coefficient_product_exact c x hWidth hNotBool hxFitted :
  (product .full (coefficient c) x).val =
    fit .saturate (c.inherited.coeffArith = .signed) c.width c.code*x.val)

#check (boolean_signed_counterexample :
  let coeff : TV := ⟨⟨2,.signed,0,true⟩,3⟩
  let sample : TV := ⟨⟨2,.unsigned,0,false⟩,3⟩
  (product .full coeff sample).val = -7 ∧ coeff.val*sample.val = 9)

#check (execution_state_bridge c input o t :
  execute c input o t =
    pipelineOutput (o.delay c) (o.transform c) (input o.lane.port) t)
#check (tagged_execute_correct c input o t :
  taggedExecute c input o t = taggedSpec c input o t)

variable (hFilled : o.delay c ≤ t)
#check (tagged_payload_refines_execute c input o t hFilled :
  (taggedExecute c input o t).map Prod.snd = execute c input o t)
#check (tagged_startup_has_no_origin c input o t hBefore :
  taggedExecute c input o t = none)
#check (delivery_with_identity c input o s v now hOrig hCurrent :
  taggedExecute c input o (s+o.delay c) =
    some (⟨o.lane,s⟩,o.transform c v) ∧
  execute c input o (s+o.delay c) = some (o.transform c v))

variable (event event2 : Origin) (u : ℕ) (value value2 : TV)
  (hDelivery : taggedExecute c input o t = some (event,value))
  (hSameEvent : taggedExecute c input o u = some (event,value2))
  (hLaterEvent : taggedExecute c input o u = some (event2,value2))
  (hOrder : event.clock < event2.clock)
#check (tagged_source c input o t event value hDelivery :
  ∃ clock sample, event = ⟨o.lane,clock⟩ ∧ t = clock+o.delay c ∧
    input o.lane.port clock = some sample ∧ value = o.transform c sample)
#check (no_duplicate_delivery c input o t u event value value2 hDelivery hSameEvent :
  t = u)
#check (no_reordering c input o t u event event2 value value2
    hDelivery hLaterEvent hOrder : t < u)
#check (tagged_progress c input hTotal o s :
  ∃ sample, input o.lane.port s = some sample ∧
    taggedExecute c input o (s+o.delay c) =
      some (⟨o.lane,s⟩,o.transform c sample) ∧
    execute c input o (s+o.delay c) = some (o.transform c sample))

variable (d : Config) (hDelay : o.delay c = o.delay d) (hDistinct : s ≠ u)
#check (identity_independent_of_arithmetic c d input o t hDelay :
  (taggedExecute c input o t).map Prod.fst =
    (taggedExecute d input o t).map Prod.fst)
#check (equal_payloads_keep_identity c v o s u hDistinct :
  taggedExecute c (fun _ _ => some v) o (s+o.delay c) =
    some (⟨o.lane,s⟩,o.transform c v) ∧
  taggedExecute c (fun _ _ => some v) o (u+o.delay c) =
    some (⟨o.lane,u⟩,o.transform c v) ∧
  (⟨o.lane,s⟩ : Origin) ≠ ⟨o.lane,u⟩)
#check (all_outputs_align_iff c : (∀ output : Output, output.delay c = 1) ↔ c.latency = 1)

variable (hPositiveDelay : 0 < o.delay c)
#check (current_absence_suppression_witness c v o hPositiveDelay :
  singleClockInput v o.lane.port 0 = some v ∧
  execute c (singleClockInput v) o (o.delay c) = none ∧
  taggedExecute c (singleClockInput v) o (o.delay c) = none)

variable (w L : ℕ) (bp code : ℤ) (va vb : TV)
#check (positive_configuration_productive w L bp code r va vb :
  resolve (historyWitnessParams w L bp code) r =
    .ok (some (historyWitnessConfig w L bp code r)) ∧
  TotalInputs (fun port _ => if port = 1 then some va else some vb) ∧
  ∀ output : Output, ∀ clock, ∃ sample,
    (if output.lane.port = 1 then some va else some vb) = some sample ∧
    taggedExecute (historyWitnessConfig w L bp code r)
      (fun port _ => if port = 1 then some va else some vb) output
      (clock+output.delay (historyWitnessConfig w L bp code r)) =
      some (⟨output.lane,clock⟩,output.transform (historyWitnessConfig w L bp code r) sample) ∧
    execute (historyWitnessConfig w L bp code r)
      (fun port _ => if port = 1 then some va else some vb) output
      (clock+output.delay (historyWitnessConfig w L bp code r)) =
      some (output.transform (historyWitnessConfig w L bp code r) sample))

#check (generate_execution p r input o t :
  (generate p r).map (fun nl => nl.eval input 3 t o.node 1) =
    resolvedExecute p r input o t)
#check (graph_origin_contract c input o fuel t :
  traceOrigin (drawing c) input (fuel+3) t o.node 1 =
    (taggedExecute c input o t).map Prod.fst)
#check (graph_origin_sufficient_fuel c input o fuel t hf :
  traceOrigin (drawing c) input fuel t o.node 1 =
    (taggedExecute c input o t).map Prod.fst)
#check (graph_delivery c input o s v now hOrig hCurrent :
  graphOrigin c input o (s+o.delay c) = some ⟨o.lane,s⟩ ∧
    execute c input o (s+o.delay c) = some (o.transform c v))

variable (hGraph : graphOrigin c input o t = some event)
  (hGraphSame : graphOrigin c input o u = some event)
  (hGraphLater : graphOrigin c input o u = some event2)
#check (graph_no_duplicate_delivery c input o t u event hGraph hGraphSame : t = u)
#check (graph_no_reordering c input o t u event event2 hGraph hGraphLater hOrder : t < u)
#check (graph_progress c input hTotal o s :
  ∃ sample, input o.lane.port s = some sample ∧
    graphOrigin c input o (s+o.delay c) = some ⟨o.lane,s⟩ ∧
    execute c input o (s+o.delay c) = some (o.transform c sample))
#check (graph_zero_coefficient_preserves_identity c input o t :
  graphOrigin c input o t = graphOrigin {c with code := 0} input o t)

#check (zero_coefficient_wrong_wire_detected :
  traceOrigin (drawing provenanceWitnessConfig) provenanceWitnessInput 3 2 .real 1 =
    some ⟨.a,1⟩ ∧
  traceOrigin wrongLaneDrawing provenanceWitnessInput 3 2 .real 1 = some ⟨.b,1⟩ ∧
  (drawing provenanceWitnessConfig).eval provenanceWitnessInput 3 2 .real 1 =
    wrongLaneDrawing.eval provenanceWitnessInput 3 2 .real 1)
#check (zero_coefficient_wrong_latency_detected :
  traceOrigin (drawing provenanceWitnessConfig) provenanceWitnessInput 3 2 .real 1 =
    some ⟨.a,1⟩ ∧
  traceOrigin wrongLatencyDrawing provenanceWitnessInput 3 2 .real 1 = some ⟨.a,2⟩ ∧
  (drawing provenanceWitnessConfig).eval provenanceWitnessInput 3 2 .real 1 =
    wrongLatencyDrawing.eval provenanceWitnessInput 3 2 .real 1)

end

universe u
section
variable {α : Type u} (D t j : ℕ) (history other : ℕ → Option α)
  (hPast : ∀ clock, clock < t → history clock = other clock) (hCapacity : D ≤ j)

#check (pipeline_initial D history j : pipelineState D history 0 j = none)
#check (pipeline_step D history t :
  pipelineState D history (t+1) = pipelineStep D (history t) (pipelineState D history t))
#check (pipeline_state_contract D history t j :
  pipelineState D history t j = pipelineHistory D history t j)
#check (pipeline_capacity D history t j hCapacity : pipelineState D history t j = none)
#check (pipeline_prefix_consistent D history other t hPast :
  pipelineState D history t = pipelineState D other t)

end

/- Fixed fork API. Apply the exported contracts to arbitrary inputs and
check their result types through the public aggregate. -/

section
variable (c : Config)

#check (multiplier_settings c :
    multiplier c .a = (match c.inherited.realPrecision with
      | .full => .mult c.latency true c.inherited.realEmbedded
      | .user a q o => .multUser a 18 17 q o c.latency true c.inherited.realEmbedded) ∧
    multiplier c .b = (match c.inherited.imagPrecision with
      | .full => .mult c.latency true c.inherited.imagEmbedded
      | .user a q o => .multUser a 18 17 q o c.latency true c.inherited.imagEmbedded))
end

section
variable (c : Config) (r : Route)

#check (source_blocks c r :
    (sourceDrawing c r).blocks =
      [(.a,.inport 1),(.b,.inport 2)] ++
      (match r with
       | .direct i => [(.coefficient,.constant ⟨c.width,.signed,c.bp,false⟩ c.code
          (if i then "double(factor)" else "factor") (some "Signed (2's comp)"))]
       | .wide z =>
          [(.high,.constant ⟨33,.unsigned,0,false⟩ (z / 2^32 % 2^33)
            (toString (z / 2^32 % 2^33)) (some "Unsigned")),
           (.low,.constant ⟨32,.unsigned,0,false⟩ (z % 2^32) (toString (z % 2^32)) (some "Unsigned")),
           (.concat,.concat 2),(.signedWord,.reinterpret .signed 0),
           (.format,.xconvert .signed c.width c.bp .roundInf .saturate 0)]) ++
      [(.multA,multiplier c .a),(.multB,multiplier c .b),(.regA,.register),(.regB,.register),
       (.aOut,.outport 1),(.bOut,.outport 2),(.real,.outport 3),(.imag,.outport 4)])
end

section
variable (c : Config) (r : Route)

#check (source_edges c r :
    let k : Node := match r with | .direct _ => .coefficient | .wide _ => .format
    ((sourceDrawing c r).wires.map fun w => (w.src,w.sp,w.dst,w.dp)) =
      (match r with
       | .direct _ => []
       | .wide _ => [(.high,1,.concat,1),(.low,1,.concat,2),
          (.concat,1,.signedWord,1),(.signedWord,1,.format,1)]) ++
      [(.b,1,.multB,2),(.b,1,.regB,1),(.a,1,.multA,2),(.a,1,.regA,1),
       (k,1,.multB,1),(k,1,.multA,1),(.multA,1,.real,1),(.multB,1,.imag,1),
       (.regA,1,.aOut,1),(.regB,1,.bOut,1)])
end

section
variable (c : Config) (r : Route)

#check (source_layout c r :
    ((sourceDrawing c r).blocks.map fun b => ((sourceDrawing c r).name b.1,position b.1)) =
      [("a",205,68,235,82),("b",205,158,235,172)] ++
      (match r with
       | .direct _ => [("Constant",25,36,150,64)]
       | .wide _ => [("coeff_high",20,26,75,46),("coeff_low",20,56,75,76),
          ("coeff_concat",90,36,120,64),("coeff_signed",135,36,185,64),
          ("coeff_format",200,36,250,64)]) ++
      [("Mult0",280,37,330,88),("Mult1",280,127,330,178),("Register0",410,86,455,134),
       ("Register1",410,181,455,229),("a_out",495,103,525,117),("b_out",495,198,525,212),
       ("real",355,58,385,72),("imag",355,148,385,162)])
end

section
variable (c : Config) (r : Route)

#check (folded_fields c r :
    folded c r = ⟨c.width,c.bp,
      (match r with
       | .direct _ => c.code
       | .wide z =>
        if 0 ≤ c.bp then z * 2^c.bp.toNat else Casper.Fixed.round .roundInf z (-c.bp).toNat),
      c.latency,⟨.signed,false,c.inherited.realPrecision,c.inherited.imagPrecision,
      c.inherited.realEmbedded,c.inherited.imagEmbedded⟩⟩)
end

section
variable (z : ℤ) (hz : -9223372036854775808 ≤ z)
    (hu : z < 18446744073709551616)

#check (split_reconstruction z hz hu :
    ofBits true 65 ((highWord z).toNat * 4294967296 + (lowWord z).toNat) = z)
end

section
variable (w : ℕ) (x : ℤ) (h : 0 ≤ x) (u : x < 2^w)

#check (unsigned_piece w x h u :
    toBits w (fit .saturate false w x) = x.toNat)
end

section
variable (c : Config) (z : ℤ) (i : Inputs) (f t : ℕ)

#check (wide_constants c z i f t :
    (sourceDrawing c (.wide z)).eval i (f+1) t .high 1 =
      some ⟨⟨33,.unsigned,0,false⟩,(highWord z).toNat⟩ ∧
    (sourceDrawing c (.wide z)).eval i (f+1) t .low 1 =
      some ⟨⟨32,.unsigned,0,false⟩,(lowWord z).toNat⟩)
end

section
variable (c : Config) (z : ℤ) (i : Inputs) (f t : ℕ)

#check (wide_concat c z i f t :
    (sourceDrawing c (.wide z)).eval i (f+2) t .concat 1 =
      some ⟨⟨65,.unsigned,0,false⟩,(highWord z).toNat * 4294967296 + (lowWord z).toNat⟩)
end

section
variable (c : Config) (z : ℤ) (i : Inputs) (f t : ℕ)

#check (wide_signed c z i f t :
    (sourceDrawing c (.wide z)).eval i (f+3) t .signedWord 1 =
      some ⟨⟨65,.signed,0,false⟩,(highWord z).toNat * 4294967296 + (lowWord z).toNat⟩)
end

section
variable (c : Config) (r : Route) (i : Inputs) (f t : ℕ) (h : InRange r)

#check (source_coefficient c r i f t h :
    (sourceDrawing c r).eval i (f+4) t r.driver 1 = some (coefficient (folded c r)))
end

section
variable (c : Config) (r : Route) (i : Inputs) (l : Lane) (f t : ℕ)

#check (source_input c r i l f t :
    (sourceDrawing c r).eval i (f+1) t l.inputNode 1 = i l.port t)
end

section
variable (c : Config) (r : Route) (i : Inputs) (l : Lane)
    (f t : ℕ) (h : InRange r)

#check (source_operands c r i l f t h :
    (sourceDrawing c r).inputsAll i (f+4) l.multNode 2 t =
      (i l.port t).map fun x => [coefficient (folded c r),x])
end

section
variable (c : Config) (r : Route) (i : Inputs) (l : Lane)
    (f t : ℕ) (h : InRange r)

#check (source_mult c r i l f t h :
    (sourceDrawing c r).eval i (f+5) t l.multNode 1 =
      delaySpec c.latency (product (l.precision c) (coefficient (folded c r))) (i l.port) t)
end

section
variable (c : Config) (r : Route) (i : Inputs) (l : Lane) (f t : ℕ)

#check (source_register c r i l f t :
    (sourceDrawing c r).eval i (f+5) t l.registerNode 1 = delaySpec 1 id (i l.port) t)
end

section
variable (c : Config) (r : Route) (i : Inputs) (o : Output) (f t : ℕ)
    (h : InRange r)

#check (source_eval c r i o f t h :
    (sourceDrawing c r).eval i (f+6) t o.node 1 = spec (folded c r) i o t)
end

section
variable (c : Config) (r : Route) (i : Inputs) (o : Output) (t : ℕ)
    (h : InRange r)

#check (source_execution c r i o t h :
    sourceExecute c r i o t = execute (folded c r) i o t)
end

section
variable (n : String) (a tail : Args) (rest : List Args) (v : Edit)
    (h : n ∉ a.map Prod.fst)

#check (lookup_first n a tail rest v h :
    getVar n ((a ++ (n,v) :: tail) :: rest) = v)
end

section
variable (name : String) (a : Args) (rest : List Args)
    (h : a.lookup name = none)

#check (lookup_fallback name a rest h :
    getVar name (a :: rest) = getVar name rest ∧ getVar name [] = .decimal "double" "NaN")
end

section
variable (x l w b : Edit)

#check (callback_fields x l w b :
    callback x l w b = [("factor",x),("csp_latency",l),("coeff_bit_width",w),("coeff_bin_pt",b)] ∧
    readMask (callback x l w b) = ⟨x,w,b,l⟩)
end

#check (mask_disclosure :
    libraryMask = [("factor",.integral "double" 1),("csp_latency",.integral "double" 2),
      ("coeff_bit_width",.integral "double" 0),("coeff_bin_pt",.integral "double" 24)] ∧
    readMask [] = ⟨.decimal "double" "NaN",.decimal "double" "NaN",
      .decimal "double" "NaN",.decimal "double" "NaN"⟩)

section
variable (a : Args)
#check (override_callback a :
  maskCallback a =
    [("factor",(a.reverse.lookup "factor").getD (.integral "double" 1)),
     ("csp_latency",(a.reverse.lookup "csp_latency").getD (.integral "double" 2)),
     ("coeff_bit_width",(a.reverse.lookup "coeff_bit_width").getD (.integral "double" 0)),
     ("coeff_bin_pt",(a.reverse.lookup "coeff_bin_pt").getD (.integral "double" 24))])
end

#check (regression_ordered_key :
  regressionOverrides =
    [("csp_latency",.integral "double" 2),("factor",.decimal "double" "0.12345"),
     ("coeff_bit_width",.integral "double" 18),("coeff_bin_pt",.integral "double" 17)] ∧
  maskCallback regressionOverrides = regressionRow ∧
  regressionRow =
    [("factor",.decimal "double" "0.12345"),("csp_latency",.integral "double" 2),
     ("coeff_bit_width",.integral "double" 18),("coeff_bin_pt",.integral "double" 17)] ∧
  stateArgs regressionRow =
    [("defaults",.defaults),("factor",.decimal "double" "0.12345"),
     ("csp_latency",.integral "double" 2),("coeff_bit_width",.integral "double" 18),
     ("coeff_bin_pt",.integral "double" 17),("coeff_text",.chars "0.12345")])

section
variable (hash : Hash) (snapshot : Args)
#check (fixture_cache_hit hash snapshot :
  firHit (saveRecord false hash snapshot none) hash regressionRow = true ↔
    snapshot = [("defaults",.defaults),("factor",.decimal "double" "0.12345"),
      ("csp_latency",.integral "double" 2),("coeff_bit_width",.integral "double" 18),
      ("coeff_bin_pt",.integral "double" 17),("coeff_text",.chars "0.12345")])
end

section
variable (e : Environment) (g : Netlist Node) (hm : e.mask = "fir_tap") (hv : e.emptyFault = none)
#check (fixture_cached e g hm hv :
  let s := saveRecord false e.hash
    [("defaults",.defaults),("factor",.decimal "double" "0.12345"),
     ("csp_latency",.integral "double" 2),("coeff_bit_width",.integral "double" 18),
     ("coeff_bin_pt",.integral "double" 17),("coeff_text",.chars "0.12345")] none
  initializeTap e s g (maskCallback regressionOverrides) = .hit g s)
end

/- A deliberately colliding hash isolates the ordered snapshot comparison. -/
#guard firHit (saveRecord false (fun _ => 0) (stateArgs regressionRow) none)
  (fun _ => 0) (maskCallback regressionOverrides)
#guard !(firHit (saveRecord false (fun _ => 0) (stateArgs regressionOverrides) none)
  (fun _ => 0) regressionRow)
#guard !(firHit (saveRecord false (fun _ => 0)
  (stateArgs [("factor",.decimal "double" "0.12345"),("csp_latency",.integral "double" 2),
              ("coeff_bin_pt",.integral "double" 17),("coeff_bit_width",.integral "double" 18)]) none)
  (fun _ => 0) regressionRow)
#guard !(firHit (saveRecord false (fun _ => 0)
  (stateArgs (regressionRow ++ [("latency",.integral "double" 2)])) none)
  (fun _ => 0) regressionRow)

section
variable (x w b l obsolete : Edit)

#check (regression_latency x w b l obsolete :
    readMask regressionRow = ⟨.decimal "double" "0.12345",.integral "double" 18,
      .integral "double" 17,.integral "double" 2⟩ ∧
    readMask [("latency",obsolete),("coeff_bin_pt",b),("csp_latency",l),
      ("factor",x),("coeff_bit_width",w),("csp_latency",obsolete)] = ⟨x,w,b,l⟩ ∧
    (readMask [("latency",obsolete)]).latency = .decimal "double" "NaN")
end

section
variable (k : String) (z : ℤ)

#check (word_selection k z :
    needsWords k z = true ↔
      (k = "int64" ∨ k = "uint64") ∧
      (¬ 2^(z.natAbs.log2 - 52) ∣ z.natAbs ∨
        z = (if k = "int64" then 2^63-1 else 2^64-1)))
end

section
variable (x : Edit)

#check (coefficient_serialization x :
    coeffText false x = "" ∧ coeffText true x =
      match x with
      | .integral k z =>
        if k = "int64" ∨ k = "uint64" then
          "bitshift(" ++ k ++ "(" ++ toString (z / 2^32) ++ "),32)+" ++
            k ++ "(" ++ toString (z % 2^32) ++ ")"
        else toString z
      | .decimal _ s | .raw _ _ s | .chars s => s
      | .defaults => "[]")
end

section
variable (x : Edit)

#check (path_selection x :
    selectRoute x = match x with
      | .integral k z =>
        if (k = "int64" ∨ k = "uint64") ∧
            (¬ 2^(z.natAbs.log2 - 52) ∣ z.natAbs ∨
              z = (if k = "int64" then 2^63-1 else 2^64-1)) then .wide z
        else .direct (decide (k = "int8" ∨ k = "uint8" ∨ k = "int16" ∨ k = "uint16" ∨
          k = "int32" ∨ k = "uint32" ∨ k = "int64" ∨ k = "uint64"))
      | _ => .direct false)
end

section
variable (x w b l : Edit)

#check (word_validation x w b l :
    validateWords ⟨x,w,b,l⟩ =
      if w.int? = some 0 then none else
        match selectRoute x with
        | .direct _ => none
        | .wide _ =>
          match w.int? with
          | none => some .wordWidth
          | some n =>
            if n ≤ 0 ∨ 4096 < n then some .wordWidth
            else if b.int? = none then some .wordPoint else none)
end

#check (integer_boundaries :
    selectRoute (.integral "int64" 9007199254740992) = .direct true ∧
    selectRoute (.integral "int64" (-9007199254740993)) = .wide (-9007199254740993) ∧
    selectRoute (.integral "int64" 9223372036854775807) = .wide 9223372036854775807 ∧
    selectRoute (.integral "uint64" 18446744073709551615) = .wide 18446744073709551615 ∧
    selectRoute (.integral "uint64" 9223372036854775808) = .direct true)

section
variable (e : Edit)

#check (int_field e :
    e.int? = match e with | .integral _ z => some z | _ => none)
end

section
variable (e v t d : Bool) (s : Option Bool)

#check (empty_control e v t d s :
    emptyCheck e v t d s =
      if e = true ∧ v = true ∧ t = true then
        if d = true ∧ s = none then some .unresolved
        else if d = true ∧ s = some true then none else some .emptyMismatch
      else none)
end

section
variable (a : Args)

#check (ordered_key a :
    stateArgs a = [("defaults",.defaults)] ++ a ++
      [("coeff_text",.chars (if (getVar "coeff_bit_width" [a]).int? = some 0 then ""
        else coeffText true (getVar "factor" [a])))])
end

section
variable (s : Saved) (hash : Hash) (a : Args)

#check (hit_iff s hash a :
    firHit s hash a = true ↔
      s.scalarStruct = true ∧ s.version = some 3 ∧ s.hash = some (hash (stateArgs a)) ∧
      s.snapshot = some (stateArgs a) ∧
      (s.parameters.bind fun p => p.reverse.lookup "coeff_text") =
        some (.chars (coeffText ((readMask a).width.int? != some 0) (readMask a).factor)))
end

section
variable (s : Saved)

#check (invalidation s :
    invalidate s = if s.scalarStruct = true ∧ s.parameters ≠ none ∧ s.hash ≠ none
      then ⟨s.scalarStruct,s.version,none,s.snapshot,s.parameters,s.persistent⟩ else s)
end

section
variable (s : Saved) (hash : Hash) (a : Args)

#check (failed_redraw_misses s hash a :
    firHit (invalidate s) hash a = false)
end

section
variable (lib : Bool) (hash : Hash) (a : Args) (k : Option Args)

#check (save_fields lib hash a k :
    saveRecord lib hash a k =
      if lib then ⟨true,none,none,none,some a,true⟩
      else let key := match k with | none => a | some xs => xs
           ⟨true,some 3,some (hash key),some key,some a,true⟩)
end

section
variable (odd : Bool) (k : Option Args) (s : Saved) (hash : Hash)
    (eqn cls : Bool)

#check (save_control odd k s hash eqn cls :
    skipSave odd k s hash eqn cls = true ↔ odd = true ∨
      ∃ key, k = some key ∧ s.persistent = true ∧ eqn = true ∧ s.scalarStruct = true ∧
        s.version = some 3 ∧ s.hash = some (hash key) ∧ s.snapshot = some key ∧ cls = true)
end

section
variable (lib : Bool) (hash : Hash) (a : Args)

#check (cache_round_trip lib hash a :
    firHit (saveRecord lib hash (stateArgs a) none) hash a = !lib)
end

section
variable (p n : String) (xs : Found) (sameRef : ℕ → Bool) (force args : Bool)

#check (reuse_control p n xs sameRef force args :
    reuse p n xs sameRef force args =
      match ((xs.filter fun e => decide (e.1 = p)).map Prod.snd).eraseDups with
      | [] => .add (p ++ "/" ++ n.replace "/" "//")
      | [h] =>
        if sameRef h = true ∨ force = true then .retain h (!sameRef h || args)
        else .replace h (p ++ "/" ++ n.replace "/" "//")
      | _ => .duplicate)
end

#check (handle_examples :
    reuse "p" "x/y" [("root",9)] (fun _ => true) true false = .add ("p/" ++ "x/y".replace "/" "//") ∧
    reuse "p" "a" [("p",2),("p",2)] (fun _ => true) false false = .retain 2 false ∧
    reuse "p" "a" [("p",2),("p",3)] (fun _ => true) true true = .duplicate)

section
variable (e : Environment) (s : Saved) (g : Netlist Node) (a : Args)

#check (initialization_order e s g a :
    initializeTap e s g a =
      if e.mask = "fir_tap" then
        match validateWords (readMask a), e.emptyFault with
        | some err,_ => .failure err s
        | none,some err => .failure err s
        | none,none => if firHit s e.hash a then .hit g s else redraw e s a
      else .failure .mask s)
end

section
variable (e : Environment) (s : Saved) (a : Args) (g : Netlist Node)

#check (finish_control e s a g :
    finishDraw e s a g =
      if e.cleanupFails then .failure .cleanup s
      else if e.saveFails then .failure .save s
      else if e.library then .drawn g ⟨true,none,none,none,some (stateArgs a),true⟩
      else .drawn g ⟨true,some 3,some (e.hash (stateArgs a)),some (stateArgs a),
        some (stateArgs a),true⟩)
end

section
variable (e : Environment) (s : Saved) (a : Args)

#check (redraw_control e s a :
    let exp := invalidate s
    let m := readMask a
    redraw e s a =
      if e.mungeFails then .failure .munge s
      else if e.deleteFails then .failure .deleteLines exp
      else if m.width.int? = some 0 then finishDraw e exp a empty
      else if m.width.int? = none ∨ m.width.int?.getD 0 < 0 then .failure .width exp
      else if m.bp.int? = none then .failure .point exp
      else if m.latency.int? = none ∨ m.latency.int?.getD 0 < 0 then .failure .latency exp
      else match e.childFault with
      | some err => .failure err exp
      | none =>
        if e.wireFails then .failure .wiring exp
        else finishDraw e exp a (sourceDrawing
          ⟨(m.width.int?.getD 0).toNat,m.bp.int?.getD 0,e.directCode,
           (m.latency.int?.getD 0).toNat,e.inherited⟩ (selectRoute m.factor)))
end

section
variable (r : Route)

#check (route_range r :
    InRange r ↔ match r with
    | .direct _ => True
    | .wide x => -(2^63) ≤ x ∧ x ≤ 2^64-1)
end

section
variable (a : Args)

#check (parsed_fields a :
    readMask a = ⟨getVar "factor" [a],getVar "coeff_bit_width" [a],
      getVar "coeff_bin_pt" [a],getVar "csp_latency" [a]⟩)
end

section
variable (e : Environment) (s : Saved) (g : Netlist Node)
    (hm : e.mask = "fir_tap") (hv : e.emptyFault = none) (miss : firHit s e.hash regressionRow = false)
    (hmn : e.mungeFails = false) (hd : e.deleteFails = false) (hc : e.childFault = none)
    (hw : e.wireFails = false) (hcl : e.cleanupFails = false) (hs : e.saveFails = false)

#check (fixture_drawing e s g hm hv miss hmn hd hc hw hcl hs :
    initializeTap e s g regressionRow =
      .drawn (sourceDrawing ⟨18,17,e.directCode,2,e.inherited⟩ (.direct false))
        (saveRecord e.library e.hash
          [("defaults",.defaults),("factor",.decimal "double" "0.12345"),
           ("csp_latency",.integral "double" 2),("coeff_bit_width",.integral "double" 18),
           ("coeff_bin_pt",.integral "double" 17),("coeff_text",.chars "0.12345")] none))
end

section
variable (r : Inherited) (code : ℤ) (i : Inputs) (t : ℕ)

#check (fixture_timing r code i t :
    let c : Config := ⟨18,17,code,2,r⟩
    let k : TV := ⟨⟨18,.signed,17,false⟩,toBits 18 (fit .saturate true 18 code)⟩
    sourceExecute c (.direct false) i .real t =
      delaySpec 2 (product r.realPrecision k) (i 1) t ∧
    sourceExecute c (.direct false) i .imag t =
      delaySpec 2 (product r.imagPrecision k) (i 2) t ∧
    sourceExecute c (.direct false) i .aOut t = delaySpec 1 id (i 1) t ∧
    sourceExecute c (.direct false) i .bOut t = delaySpec 1 id (i 2) t)
end

section
variable (e : Environment) (s : Saved) (g : Netlist Node) (a : Args)
    (w l : ℕ) (bp : ℤ) (i : Inputs) (o : Output) (t : ℕ)
    (hm : e.mask = "fir_tap") (hv : e.emptyFault = none) (miss : firHit s e.hash a = false)
    (hmn : e.mungeFails = false) (hd : e.deleteFails = false) (hc : e.childFault = none)
    (hw : e.wireFails = false) (hcl : e.cleanupFails = false) (hs : e.saveFails = false)
    (valid : validateWords (readMask a) = none)
    (width : (readMask a).width.int? = some ((w : ℤ)+1))
    (point : (readMask a).bp.int? = some bp)
    (latency : (readMask a).latency.int? = some (l : ℤ))
    (hr : InRange (selectRoute (readMask a).factor))

#check (fresh_execution e s g a w l bp i o t hm hv miss hmn hd hc hw hcl hs valid width point latency hr :
    let r := selectRoute (readMask a).factor
    let c : Config := ⟨w+1,bp,e.directCode,l,e.inherited⟩
    ∃ graph, initializeTap e s g a =
      .drawn graph (saveRecord e.library e.hash (stateArgs a) none) ∧
      graph.eval i 6 t o.node 1 = spec (folded c r) i o t)
end

#check (loader_disclosure :
    libraryLoader = ⟨"Downconverter",6,[],"casper_library_downconverter",
      ["casper_library_downconverter_initialize;","load_system('casper_library_downconverter');"],
      true,true,none,"UseLocalSettings","/simulink/configSet0.xml",false,"fir_tap",
      "factor=@1;csp_latency=@2;coeff_bit_width=@3;coeff_bin_pt=@4;",
      "edit,edit,edit,edit","|||","on,on,on,on","on,on,on,on",none,true⟩)

section
variable (c : Config)

#check (signal_geometry c :
    [(Output.aOut.port,Output.aOut.lane.port,Output.aOut.delay c),
     (Output.bOut.port,Output.bOut.lane.port,Output.bOut.delay c),
     (Output.real.port,Output.real.lane.port,Output.real.delay c),
     (Output.imag.port,Output.imag.lane.port,Output.imag.delay c)] =
    [(1,1,1),(2,2,1),(3,1,c.latency),(4,2,c.latency)])
end

section
variable (c : Config) (r : Route) (i : Inputs) (l : Lane) (f t : ℕ)

#check (source_trace_input c r i l f t :
    traceOrigin (sourceDrawing c r) i (f+1) t l.inputNode 1 =
      (i l.port t).map fun _ => (⟨l,t⟩ : Origin))
end

section
variable (c : Config) (r : Route) (i : Inputs) (l : Lane)
    (f t : ℕ) (h : InRange r)

#check (source_trace_mult c r i l f t h :
    traceOrigin (sourceDrawing c r) i (f+5) t l.multNode 1 =
      originHistory i l c.latency t)
end

section
variable (c : Config) (r : Route) (i : Inputs) (l : Lane) (f t : ℕ)

#check (source_trace_register c r i l f t :
    traceOrigin (sourceDrawing c r) i (f+5) t l.registerNode 1 =
      originHistory i l 1 t)
end

section
variable (c : Config) (r : Route) (i : Inputs) (o : Output) (f t : ℕ)
    (h : InRange r)

#check (source_origin c r i o f t h :
    traceOrigin (sourceDrawing c r) i (f+6) t o.node 1 =
      originHistory i o.lane (o.delay c) t)
end

section
variable (c : Config) (r : Route) (i : Inputs) (o : Output) (s : ℕ)
    (h : InRange r) (total : TotalInputs i)

#check (source_progress c r i o s h total :
    ∃ x, i o.lane.port s = some x ∧
      sourceExecute c r i o (s+o.delay c) = some (o.transform (folded c r) x) ∧
      traceOrigin (sourceDrawing c r) i 6 (s+o.delay c) o.node 1 = some ⟨o.lane,s⟩)
end

section
variable (hash : Hash) (x l w : Edit) (kind other : String)
    (v : ℤ) (ne : kind ≠ other)

#check (class_collision_miss hash x l w kind other v ne :
    firHit (saveRecord false hash (stateArgs (callback x l w (.integral kind v))) none)
      hash (callback x l w (.integral other v)) = false)
end

section
variable (block text : String) (v d : Bool)
    (resolver : String → String → String → Option Bool)

#check (resolution_scope block text v d resolver :
    resolveEdit block text v d resolver =
      if text ≠ "" ∧ v = true ∧ d = true
      then .expression block text "expression" (resolver text block "expression")
      else .literal text)
end

section
variable (block text : String) (emptyValue v d : Bool)
    (resolver : String → String → String → Option Bool)

#check (edit_diagnostic block text emptyValue v d resolver :
    checkResolved emptyValue v (resolveEdit block text v d resolver) =
      if emptyValue = true ∧ v = true ∧ text ≠ "" then
        if d = true then match resolver text block "expression" with
          | none => some .unresolved
          | some true => none
          | some false => some .emptyMismatch
        else some .emptyMismatch
      else none)
end

section
variable (w : Workspace) (c : Config) (r : Route)

#check (plan_children w c r :
    planChildren w (sourceDrawing c r) =
      (sourceDrawing c r).blocks.map (fun p =>
        reuse w.parent (nodeName p.1) (w.found (nodeName p.1))
          (w.sameReference p.2.kind) w.force
          (match p.1 with
           | .coefficient | .high | .low | .concat | .signedWord | .format => true
           | _ => false)))
end

section
variable (w : Workspace) (g : Netlist Node) (fail : Bool)

#check (child_setup_control w g fail :
    childSetup w g fail =
      if Reuse.duplicate ∈ planChildren w g then some .multipleChildren
      else if fail = true then some .child else none)
end

section
variable (lib : Bool) (a : Args)

#check (munge_control lib a :
    munge lib a =
      if lib then .skip
      else if getVar "munge" [a] = .chars "dumbdown" then .dumbdown
      else if getVar "munge" [a] = .chars "unmask" then .unmask else .disableLink)
end

section
variable (s : Saved) (hash : Hash) (eqn cls : Bool)

#check (tap_save_writes s hash eqn cls :
    skipSave false none s hash eqn cls = false)
end

section
variable (e : Environment) (s : Saved) (a : Args)
    (hw : (readMask a).width.int? = some 0) (hmn : e.mungeFails = false)
    (hd : e.deleteFails = false) (hcl : e.cleanupFails = false) (hs : e.saveFails = false)

#check (empty_redraw e s a hw hmn hd hcl hs :
    redraw e s a =
      .drawn ⟨[],[],nodeName⟩ (saveRecord e.library e.hash (stateArgs a) none))
end

section
variable (v : Inspection) (block n : String) (x : Edit) (rest : Args)

#check (inspect_order v block n x rest :
    inspectKey v block [] = none ∧
    inspectKey v block ((n,x)::rest) =
      (checkResolved (v.empty x) (v.evaluated n)
        (resolveEdit block (v.rawText n) (v.evaluated n) (v.styleEdit n) v.resolver)).or
          (inspectKey v block rest))
end

section
variable (e : Environment) (s : Saved) (old : Netlist Node) (a : Args)
    (v : Inspection) (w : Workspace) (fail : Bool)

#check (workspace_inputs e s old a v w fail :
    let m := readMask a
    initializeWorkspace e s old a v w fail =
      initializeTap {e with
        emptyFault := inspectKey v w.parent (("defaults",.defaults) :: a ++
          [("coeff_text",.chars (coeffText (m.width.int? != some 0) m.factor))]),
        childFault := childSetup w (sourceDrawing
          ⟨(m.width.int?.getD 0).toNat,m.bp.int?.getD 0,e.directCode,
           (m.latency.int?.getD 0).toNat,e.inherited⟩ (selectRoute m.factor)) fail}
        s old a)
end

#check (graph_empty_shape : empty.blocks = [] ∧ empty.wires = [])

#check (default_fields :
    ({} : Params).factorText = "1" ∧ ({} : Params).coeffWidth = 0 ∧
    ({} : Params).coeffBP = 24 ∧ ({} : Params).latency = 2 ∧
    ({} : Inherited).realPrecision = .full ∧ ({} : Inherited).imagPrecision = .full ∧
    ({} : Inherited).realEmbedded = false ∧ ({} : Inherited).imagEmbedded = false ∧
    ({} : Inherited).coeffArith = .signed ∧ ({} : Inherited).coeffBool = false)

/- Concrete probes for a nonempty fallback scope, a slash in a child name
and a full-depth signed conversion on the first clock. -/
#guard getVar "factor" [[], [("factor",.integral "double" 3)]] == .integral "double" 3
#guard reuse "parent" "x/y" [] (fun _ => false) false false == .add "parent/x//y"
#guard sourceExecute ⟨65,0,0,0,{}⟩ (.wide 18446744073709551615)
  (fun _ _ => some ⟨⟨2,.unsigned,0,false⟩,1⟩) .real 0 ==
  some ⟨⟨67,.signed,0,false⟩,18446744073709551615⟩

section
variable (xs : Array (Array (Option TV))) (j t T : ℕ) (c : Config) (o : Output) (ht : t ≤ T)
#check (array_input_ports xs j t : arrayInputs xs (j+1) t = (xs.getD j #[]).getD t none)
#check (array_output_ports c xs o T t ht :
  ((runArrays c xs T).getD (o.port-1) #[]).getD t none =
    delaySpec (o.delay c) (o.transform c)
      (fun s => (xs.getD (if o.lane = .a then 0 else 1) #[]).getD s none) t)
end

section
variable (a : Arith) (q : Quant) (o : Ovf) (k x : TV)
#check (product_user_rounding a q o k x :
    (product (.user a q o) k x).val = fit o (a = .signed) 18
      (let z := k.val*x.val
       let bp := k.ty.bp+x.ty.bp
       if 17 ≥ bp then z*2^(17-bp).toNat
       else
         let c := (bp-17).toNat
         let d := (2 : ℤ)^c
         let v := z/d
         let r := z%d
         if q = .truncate then v
         else if 2*r < d then v
         else if d < 2*r then v+1
         else match q with
           | .truncate | .roundDown => v
           | .roundUp => v+1
           | .roundEven => v+v%2
           | .roundOdd => v+1-v%2
           | .roundInf => if 0 ≤ z then v+1 else v
           | .roundZero => if z < 0 then v+1 else v))
end

end Casper.FirTap.Client
