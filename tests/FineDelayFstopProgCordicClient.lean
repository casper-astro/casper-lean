import CasperLean.Candidates

/- Public clients use only the submitted-family umbrella. These applications
exercise quantified contracts, event identity, source shape and a preserved
sync counterexample without importing the family's implementation directly. -/
namespace Casper.Blocks.FineDelayFstopProgCordic.Client

example (c : Config) (u : Nat → Input c) (t : Nat) :
    PublicContract c u t (execute c u t) :=
  complete_contract c u t

example (c : Config) (u : Nat → Input c) (lane : Fin c.lanes) (t : Nat) :
    ((execute c u t).data lane).isSome =
      (decide ((c.stages + 15) ≤ t) && ((u (t - (c.stages + 15))).data lane).isSome) :=
  output_presence c u lane t

example (c : Config) (u : Nat → Input c) (lane : Fin c.lanes)
    (k : Nat) (x : WordPair c.fftBits) (hx : (u k).data lane = some x) :
    ∃ out, (execute c u (k + (c.stages + 15))).data lane = some out ∧
      out.clock = k ∧ out.lane = lane.val :=
  payload_delivery c u lane k x hx

example (c : Config) (u : Nat → Input c) (lane : Fin c.lanes)
    (t₁ t₂ : Nat) (a b : Pipeline.Result (WordPair c.fftBits))
    (ha : (execute c u t₁).data lane = some a)
    (hb : (execute c u t₂).data lane = some b) (ht : t₁ < t₂) :
    a.clock < b.clock :=
  payload_order c u lane t₁ t₂ a b ha hb ht

example {width : Nat} (x y : WordPair width) :
    multiplyCircuit x y = multiplySpecification x y :=
  four_product_refinement x y

example (c : Arithmetic.Config) (u : Nat → BitVec c.width) (k : Nat) :
    ∃ p, cordicRegisterOutput c u (k + (Arithmetic.stageCount c + 3)) = some p ∧
      Arithmetic.EvaluationContract c (u k) p :=
  cordic_register_contract c u k

example (n : Nat) :
    (sourceNodes n).length = (if n = 0 then 7 else 11 + 14 * n) ∧
    (sourceWires n).length = 6 + 22 * n :=
  source_graph_shape n

example (r : RawConfig) (hn : r.nInput ≠ 2) :
    resolution r = .invalidGeometry :=
  invalid_geometry_rejected r (.inl hn)

example (lanes stages : Nat) (hn : lanes = 2) (hs : 0 < stages) :
    ∃ c : Config, c.lanes = lanes ∧ c.stages = stages ∧ Compatible c ∧
      ExactEvenTerminal c ∧ resolution (rawOfConfig c) = .resolvedModelDomain :=
  compatible_configurations_exist lanes stages hn hs

example (s clock t : Nat) :
    syncOutput s (pulseAt clock) t = decide (t = clock + (s + 15)) :=
  isolated_sync_delivery s clock t

example (s t : Nat) : syncOutput s (fun _ => true) t = false :=
  repeated_sync_is_dropped s t

example (c : Config) (widths : Fin c.lanes → Nat)
    (u : Nat → PackedInput c widths) (t : Nat) (lane : Fin c.lanes) :
    PackedPayloadContract c widths u t lane (packedExecute c widths u t lane) :=
  packed_output_contract c widths u t lane

example {width : Nat} (p : WordPair width) :
    unpack width (2 * width) (pack p) = p :=
  unpack_pack p

example (s : Nat) : syncDelays s = [7, 2, s+3, 1, 2] ∧ dataLatency s = s+15 :=
  ⟨(sync_path_alignment s).1, (stage_latencies s).2.2.2.2.2.1⟩

example (ctx : Mask.Context) (m : Mask.Inputs) :
    Mask.plan ctx (Mask.callback m) = .geometryError ↔ ¬ Mask.Admitted m :=
  Mask.callback_validation ctx m

example (ctx : Mask.Context) (a : Mask.Args) :
    generated ctx a = some (draw (Mask.validated (Mask.resolve a))) ↔
      Mask.Ready ctx a ∧ Mask.sameState ctx.hash ctx.old (Mask.key a) = false :=
  generated_exact ctx a

example (h : Mask.Hash) (old : Mask.Saved) (key : Mask.Value)
    (changed : ∀ saved, old.snapshot = some saved →
      Mask.normalize true key ≠ Mask.normalize true saved) :
    Mask.sameState h old key = false :=
  Mask.collision_rejected h old key changed

example (c : Config) (u : Nat → Input c) (lane : Fin c.lanes) (k t : Nat)
    (pulse : ∀ j, (u j).control.sync = decide (j = k)) :
    (execute c u t).sync = decide (t = k + (c.stages + 15)) :=
  (aligned_delivery c u lane k t pulse).1

example (u : Control) :
    (fineInput u).theta = u.thetaFract ∧ (fringeInput u).enTheta = u.enThetaFs ∧
    (fringeInput u).sync = u.sync := by
  obtain ⟨theta, _, sync, _, enable, _⟩ := child_input_bindings u
  exact ⟨theta, enable, sync⟩

example (c : Config) (u : Nat → Control) (t : Nat) :
    phaseExecution c u t = BitVec.ofInt c.thetaBits
      ((Casper.Blocks.FineDelSubBlk.traceAt (fineConfig c)
        (fun k => { theta := (u k).thetaFract, sync := (u k).sync }) t).value.mantissa +
       (Casper.FringeSubBlk.execute (fringeConfig c) c.policies
        (fun k => { sync := (u k).sync, theta := (u k).thetaFs,
                    enTheta := (u k).enThetaFs, rate := (u k).fftFs }) t).code) :=
  phase_execution_bindings c u t

example (p : Mask.Settings) (c : Config) (h : Binds p c) (different : p.fft ≠ p.cycles) :
    c.fftLength = p.fft ∧ c.fftLength ≠ p.cycles :=
  ⟨(bound_fft_parameters p c h).1, (bound_fft_parameters p c h).2.2 different⟩

example :
    let m := { Mask.resolve .nil with cycles := Mask.double 6 }
    let p := Mask.validated (Mask.resolve (Mask.callback m))
    let c := { defaultWidthConfig 2 9 0 0 0 (fun _ => 0) 0 0 with fftCycleBits := 6 }
    Binds p c ∧ ¬ Binds p { c with fftLength := 6, fringeTerminal := 2 } :=
  fft_length_discriminator.2.2.2

example (a b : Mask.Class) (diff : a ≠ b) (d : List Nat) (x : List Mask.Number) :
    Mask.topClass (.array a d false x) ≠ Mask.topClass (.array b d false x) :=
  fun eq => diff ((Mask.array_class_exact a b d d false false x x).2.mp eq)

example :
    (([.double, .single, .int8, .uint8, .int16, .uint16, .int32, .uint32,
       .int64, .uint64, .logical, .char] : List Mask.Class).map
      (fun cls => Mask.topClass (.array cls [0,2] false []))).Nodup := by decide

example (h : Mask.Hash) (old : Mask.Saved) (a : Mask.Args)
    (requested : ("v", Mask.scalar .logical 1) ∈ Mask.pairs a)
    (saved : old.parameters.lookup "v" = some (Mask.double 1)) :
    Mask.sameStateExact h old a = false :=
  Mask.exact_helper_class_mismatch h old a "v" .logical .double [1,1] [1,1]
    false false [Mask.real 1] [Mask.real 1] requested saved (by decide)

example (xs : List Nat) : (uniqueHandles xs).Pairwise (· < ·) :=
  (unique_handles_exact xs).1

example (xs : List Nat) (h : Nat) (only : ∀ x, x ∈ xs ↔ x = h) :
    reuse xs false false = .replace h :=
  (reuse_exact xs [h] false false (by simp) (by simp [only])).2

example (h : Nat) (tag : String) (different : tag ≠ "Xilinx CORDIC SINCOS") :
    installCordic (some (h,tag)) [h,h] false false = .replace h := by
  rw [nonmatching_embedded_reuse h tag _ _ _ different]
  exact (duplicate_handle_decisions h false false).2.1

end Casper.Blocks.FineDelayFstopProgCordic.Client
