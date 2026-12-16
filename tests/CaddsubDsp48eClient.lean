import CasperLean.Candidates

/- External public client: checked applications with explicit expected types.
No proof declarations are introduced by this client. -/
namespace Casper.CaddsubDsp48e.PublicClient
open Casper.HW Casper.CaddsubDsp48e

section
variable (p : Params) (c : Config) (e : InitError)

#check (configuration_coverage p :
  ((∃ error, FirstError p error ∧ initializeFresh p = .error error) ∨
  (SourceValid p ∧ initializeFresh p = .ok (initializedValues p))) ∧
  (0 ≤ p.binPtA → 0 ≤ p.binPtB → pointDialog p = none))

#check (binary_point_diagnostics p :
  (pointDialog p = some ": Input 'a' binary point must be nonnegative." ↔
    0 ≤ p.castLatency ∧ 1 ≤ p.nBitsA ∧ 1 ≤ p.nBitsB ∧ p.binPtA < 0) ∧
  (pointDialog p = some ": Input 'b' binary point must be nonnegative." ↔
    0 ≤ p.castLatency ∧ 1 ≤ p.nBitsA ∧ 1 ≤ p.nBitsB ∧ 0 ≤ p.binPtA ∧ p.binPtB < 0))

#check (initialize_error_iff p e :
  initializeFresh p = .error e ↔ FirstError p e)

#check (resolve_success_iff p c :
  resolve p = .ok c ↔ Supported p ∧ resolvedValues p = c)

variable (full : p.fullPrecision = "on")
#check (full_precision_derived p full :
  outputWidth p = integerBits p + fractionalBits p + 1 ∧
  outputBp p = fractionalBits p ∧
  temporaryBp p = fractionalBits p + 24 - outputWidth p)

#check (default_parameters :
  temporaryBp ({} : Params) = 22 ∧ outputWidth ({} : Params) = 19 ∧
  outputBp ({} : Params) = 17 ∧ totalLatency (resolvedValues ({} : Params)) = 2)

variable (subtract : Bool) (cfg : CastCfg) (tmpBp : Int) (ar ai br bi : TV)
#check (datapath_correct subtract cfg tmpBp ar ai br bi :
  datapath subtract cfg tmpBp ar ai br bi =
    arithmeticSpec subtract cfg tmpBp ar ai br bi)

variable (raw : Nat) (v : TV) (positive : 0 < cfg.width)
  (converted : cast cfg tmpBp raw = .ok v)
#check (cast_success cfg tmpBp raw v positive converted :
  v.ty = outputTy cfg ∧ v.bits < 2^cfg.width ∧
  ∃ z : Int, checkedFit cfg
    (Casper.Fixed.requant cfg.rounding.quant (Casper.Fixed.ofBits true 24 raw) tmpBp cfg.bp) = .ok z ∧
    v.val = z ∧ -(2 : Int)^(cfg.width-1) ≤ z ∧ z < (2 : Int)^(cfg.width-1))

variable (ins : InputHistory) (T : Nat) (ports : Array (Array (Option TV)))
#check (generated_execute_correct c ins T :
  generatedExecute c ins T = .ok (execute c ins T))
#check (execute_correct c ins T : execute c ins T = specification c ins T)
#check (run_correct c ins T :
  run c ins T = (List.range (T + 1)).toArray.map (specification c ins))
#check (public_run_correct c ports T :
  runPorts c ports T =
    #[(List.range (T + 1)).toArray.map (fun t => portValue false (specification c (gather ports) t)),
      (List.range (T + 1)).toArray.map (fun t => portValue true (specification c (gather ports) t))])

variable (resolved : resolve p = .ok c)
#check (resolved_contract p c resolved ins T :
  Supported p ∧ 0 < c.output.width ∧ c.output.width ≤ 24 ∧
  (totalLatency c : Int) = 2 + p.castLatency ∧
  run c ins T = (List.range (T + 1)).toArray.map (specification c ins))

#check (run_shape c ins T : (run c ins T).size = T + 1)
#check (public_shape c ports T :
  (runPorts c ports T).size = 2 ∧
  ∀ stream ∈ runPorts c ports T, stream.size = T + 1)

variable (s t U : Nat) (x : Input) (present : ins s = some x)
  (withinT : t ≤ T) (withinU : t ≤ U)
variable (declared : DeclaredInput p x)
#check (full_precision_exact p c resolved full ins s x present declared :
  generatedExecute c ins (s + 2 + p.castLatency.toNat) =
    .ok (some ⟨some s, .ok
      (⟨outputTy c.output, Casper.Fixed.toBits c.output.width (exactLane p x.aRe x.bRe)⟩,
       ⟨outputTy c.output, Casper.Fixed.toBits c.output.width (exactLane p x.aIm x.bIm)⟩)⟩))
variable (target : NodeId)
#check (generated_wires_exact c target :
  (((generateGraph c).wires.filter (·.target == target)).insertionSort
    (fun x y => x.targetPort ≤ y.targetPort)) =
    (expectedDrivers target).zipIdx.map (fun (src, i) => ⟨src, 1, target, i+1⟩))
variable (args : Arguments) (ud : UserData) (env : Environment)
#check (decode_success_iff args p :
  decodeArguments args = .ok p ↔ EvaluatedFields args p ∧ SourceValid p)
#check (strcmp_iff args "full_precision" "on" (by decide) :
  selectorEdit args "full_precision" = "on" ↔
    FirstEdit args "full_precision" (.text "on") ∨
    FirstEdit args "full_precision" (.cell [1, 1] [.text "on"]))
variable (manual : ManualInputs args) (w z : Int)
  (width : IntegerField args "n_bits_c" w) (pos : 0 < w)
  (point : IntegerField args "bin_pt_c" z)
#check (((manual_edit_rejections args manual ud env).2 w width).2 pos |>.1 :
  (¬ ∃ n, IntegerField args "bin_pt_c" n) →
    redraw args ud env = ⟨.invalid (.integer "bin_pt_c"), ud, []⟩)
#check (((((manual_edit_rejections args manual ud env).2 w width).2 pos).2 z point).1 :
  (z < 0 ∨ w < z) →
    redraw args ud env = ⟨.invalid (.validation .outputBpInvalid), ud, []⟩)
#check (redraw_hit_iff args ud env :
  (redraw args ud env).status = .hit ↔
    (∃ r, decodeArguments args = .ok r) ∧ checkEmpty env.info (drawingKey args) = true ∧
    ud.version = some 3 ∧ ud.state = some (env.hash (drawingKey args)) ∧
    ud.snapshot = some (drawingKey args))
#check (exact_latency c ins s :
  execute c ins (s + totalLatency c) =
    (ins s).map (fun x => ⟨some s, numerical c x⟩))
#check (no_loss_no_duplication c ins s x present :
  origin (execute c ins (s + totalLatency c)) = some s ∧
  ∀ t, origin (execute c ins t) = some s → t = s + totalLatency c)
#check (prefix_consistent c ins T U t withinT withinU :
  (run c ins T)[t]? = (run c ins U)[t]?)
#check (productive_zero_history c s :
  execute c (fun _ => some (zeroInput c)) (s + totalLatency c) =
    some ⟨some s, .ok (zeroOutput c)⟩)
end

end Casper.CaddsubDsp48e.PublicClient
