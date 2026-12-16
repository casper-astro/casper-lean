import CasperLean.Blocks.CmultDsp48eModel
import CasperLean.Core.Ports

namespace Casper.CmultDsp48e

theorem state_initial (c : Cfg) (x : Nat → Inputs) : state c x 0 = initial := rfl

theorem state_step (c : Cfg) (x : Nat → Inputs) (t : Nat) :
    state c x (t + 1) = transition c t (x t) (state c x t) := rfl

theorem first_input_history (c : Cfg) (x : Nat → Inputs) (n : Nat) :
    (state c x (n + 1)).input1 = some ⟨n, normalize c (x n)⟩ := rfl

theorem second_input_history (c : Cfg) (x : Nat → Inputs) (n : Nat) :
    (state c x (n + 2)).input2 = some ⟨n, normalize c (x n)⟩ := rfl

theorem first_product_history (c : Cfg) (x : Nat → Inputs) (n : Nat) :
    (state c x (n + 2)).product1 = some ⟨n, firstConvertedMul (normalize c (x n))⟩ := rfl

theorem first_partial_history (c : Cfg) (x : Nat → Inputs) (n : Nat) :
    (state c x (n + 3)).cascade =
      some ⟨n, firstAlu c (firstConvertedMul (normalize c (x n)))⟩ := rfl

theorem second_product_history (c : Cfg) (x : Nat → Inputs) (n : Nat) :
    (state c x (n + 3)).product2 = some ⟨n, secondConvertedMul (normalize c (x n))⟩ := rfl

/-- Four-stage DSP composition and event alignment, without arithmetic premises. -/
theorem state_delivery (c : Cfg) (x : Nat → Inputs) (n : Nat) :
    (state c x (n + 4)).output = some ⟨n, converterHardware c (normalize c (x n))⟩ := by
  simp [state, transition, combine, Event.map, converterHardware]

theorem state_startup (c : Cfg) (x : Nat → Inputs) (t : Nat) (h : t < 4) :
    (state c x t).output = none := by
  have hcases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;>
    simp [state, initial, transition, combine, Event.map]

theorem pipeline_closed (d : Nat) (x : Nat → Option α) (t : Nat) :
    pipeline d x t = if d ≤ t then x (t - d) else none := by
  induction d generalizing t with
  | zero => simp [pipeline]
  | succ d ih =>
    cases t with
    | zero => simp [pipeline]
    | succ t => simpa [pipeline] using ih t

theorem pipeline_delivery (d : Nat) (x : Nat → Option α) (n : Nat) :
    pipeline d x (n + d) = x n := by
  simp [pipeline_closed]

theorem cast_state_initial (c : Cfg) (x : Nat → Inputs) (i : Fin c.castLatency) :
    castState c x 0 i = none := by simp [castState, pipeline]

/-- The input-most output-converter register loads the previous DSP output. -/
theorem cast_state_load (c : Cfg) (x : Nat → Inputs) (t : Nat)
    (h : 0 < c.castLatency) :
    castState c x (t + 1) ⟨0, h⟩ =
      (state c x t).output.map (Event.map (outputValue c)) := rfl

/-- All remaining converter registers shift simultaneously at every clock. -/
theorem cast_state_shift (c : Cfg) (x : Nat → Inputs) (t i : Nat)
    (h : i + 1 < c.castLatency) :
    castState c x (t + 1) ⟨i + 1, h⟩ =
      castState c x t ⟨i, by omega⟩ := rfl

theorem run_cast_terminal (c : Cfg) (x : Nat → Inputs) (t : Nat)
    (h : 0 < c.castLatency) :
    run c x t = castState c x t ⟨c.castLatency - 1, by omega⟩ := by
  have eq : c.castLatency - 1 + 1 = c.castLatency := by omega
  simp [run, castState, eq]

theorem run_zero_cast (c : Cfg) (x : Nat → Inputs) (t : Nat)
    (h : c.castLatency = 0) :
    run c x t = (state c x t).output.map (Event.map (outputValue c)) := by
  simp [run, h, pipeline]

theorem output_polynomial (c : Cfg) (h : Valid c) (x : Inputs) :
    outputValue c (converterHardware c (normalize c x)) = contractValue c x := by
  rw [converter_dsp_composition c h x]
  rfl

/-- Every clock's input is delivered after exactly four plus cast-latency clocks. -/
theorem run_delivery (c : Cfg) (h : Valid c) (x : Nat → Inputs) (n : Nat) :
    run c x (n + latency c) = some ⟨n, contractValue c (x n)⟩ := by
  have ht : n + latency c = (n + 4) + c.castLatency := by
    simp [latency, Nat.add_assoc]
  rw [run, ht, pipeline_delivery, state_delivery]
  simp [Event.map, output_polynomial c h]

theorem run_startup (c : Cfg) (x : Nat → Inputs) (t : Nat)
    (h : t < latency c) : run c x t = none := by
  rw [run, pipeline_closed]
  by_cases hc : c.castLatency ≤ t
  · rw [ite_eq_left hc]
    have hd : t - c.castLatency < 4 := by simp [latency] at h; omega
    rw [state_startup c x (t - c.castLatency) hd]
    rfl
  · rw [ite_eq_right hc]

/-- Principal refinement: executable register transition system equals the
independent direct-input, polynomial/fixed-point specification at every time. -/
theorem run_contract (c : Cfg) (h : Valid c) (x : Nat → Inputs) (t : Nat) :
    run c x t = spec c x t := by
  unfold spec
  by_cases ht : latency c ≤ t
  · rw [ite_eq_left ht]
    have hn : t - latency c + latency c = t := by omega
    simpa only [hn] using run_delivery c h x (t - latency c)
  · rw [ite_eq_right ht]
    exact run_startup c x t (by omega)

theorem run_values (c : Cfg) (h : Valid c) (x : Nat → Inputs) (t : Nat)
    (ht : latency c ≤ t) :
    run c x t = some ⟨t - latency c, contractValue c (x (t - latency c))⟩ := by
  simp [run_contract c h, spec, ht]

theorem run_origin (c : Cfg) (h : Valid c) (x : Nat → Inputs)
    (t : Nat) (e : Event Output) (he : run c x t = some e) :
    latency c ≤ t ∧ e.origin = t - latency c := by
  rw [run_contract c h, spec] at he
  split at he
  · rename_i ht
    cases Option.some.inj he
    exact ⟨ht, rfl⟩
  · cases he

theorem run_output_metadata (c : Cfg) (h : Valid c) (x : Nat → Inputs)
    (t : Nat) (e : Event Output) (he : run c x t = some e) :
    e.value.width = outWidth c ∧ e.value.binPt = outBP c := by
  rw [run_contract c h, spec] at he
  split at he
  · cases Option.some.inj he
    exact ⟨rfl, rfl⟩
  · cases he

theorem run_presence (c : Cfg) (h : Valid c) (x : Nat → Inputs) (t : Nat) :
    (run c x t).isSome = true ↔ latency c ≤ t := by
  rw [run_contract c h, spec]
  split <;> simp_all

theorem run_no_duplication (c : Cfg) (h : Valid c) (x : Nat → Inputs)
    (t u : Nat) (a b : Event Output)
    (ha : run c x t = some a) (hb : run c x u = some b)
    (same : a.origin = b.origin) : t = u := by
  obtain ⟨ht, ho⟩ := run_origin c h x t a ha
  obtain ⟨hu, hp⟩ := run_origin c h x u b hb
  omega

theorem run_order (c : Cfg) (h : Valid c) (x : Nat → Inputs)
    (t u : Nat) (a b : Event Output)
    (ha : run c x t = some a) (hb : run c x u = some b)
    (order : t < u) : a.origin < b.origin := by
  obtain ⟨ht, ho⟩ := run_origin c h x t a ha
  obtain ⟨hu, hp⟩ := run_origin c h x u b hb
  omega

/-- Only strictly earlier input clocks affect a public output; arbitrary finite
input prefixes agree with the same unbounded state recursion. -/
theorem run_prefix (c : Cfg) (h : Valid c) (x y : Nat → Inputs) (t : Nat)
    (same : ∀ n, n < t → x n = y n) : run c x t = run c y t := by
  rw [run_contract c h, run_contract c h]
  unfold spec
  by_cases ht : latency c ≤ t
  · simp only [ite_eq_left ht]
    have hi : t - latency c < t := by simp [latency] at *; omega
    rw [same (t - latency c) hi]
  · simp [ht]

def zeroInputs : Inputs := ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

/-- Productive for every supported parameter configuration and every event;
there is no service/fairness premise because no enable/backpressure port exists. -/
theorem productive_witness (c : Cfg) (h : Valid c) (n : Nat) :
    ∃ e : Event Output,
      run c (fun _ => zeroInputs) (n + latency c) = some e ∧
      e.origin = n ∧ e.value.width = outWidth c ∧ e.value.binPt = outBP c := by
  exact ⟨⟨n, contractValue c zeroInputs⟩, run_delivery c h _ n, rfl, rfl, rfl⟩

/-- Equal payloads retain distinct event identities. -/
theorem equal_payload_distinct_origins (c : Cfg) (h : Valid c) (x : Inputs)
    (n m : Nat) (hne : n ≠ m) :
    run c (fun _ => x) (n + latency c) ≠ run c (fun _ => x) (m + latency c) := by
  rw [run_delivery c h, run_delivery c h]
  intro he
  have hh := congrArg Event.origin (Option.some.inj he)
  exact hne hh

/-- Only full precision overwrites both popup choices. -/
theorem full_precision_fixed_modes (c : Cfg) (h : Valid c) (hf : c.fullPrecision = true)
    (q o : String) (x : Nat → Inputs) (t : Nat) :
    run { c with quantization := q, overflow := o } x t = run c x t := by
  have hv : Valid { c with quantization := q, overflow := o } := h
  rw [run_contract _ hv, run_contract c h]
  simp [spec, contractValue, hf, outWidth, outBP, latency, normalize]

theorem custom_delivery (c : Cfg) (h : Valid c) (hf : c.fullPrecision = false)
    (x : Nat → Inputs) (n : Nat) :
    let p := polynomial c.conjugated (normalize c (x n))
    let q := quantize c.quantization (c.aBP + c.bBP) c.cBP
    run c x (n + (4 + c.castLatency)) = some ⟨n, c.cWidth, c.cBP,
      limitCode c.overflow c.cWidth (q p.re), limitCode c.overflow c.cWidth (q p.im),
      flagCode c.overflow c.cWidth (q p.re), flagCode c.overflow c.cWidth (q p.im)⟩ := by
  rw [← latency, run_delivery c h]
  simp [contractValue, outWidth, outBP, hf]

def exampleCfg : Cfg :=
  { aWidth := 6, aBP := 0, bWidth := 6, bBP := 0,
    cWidth := 13, cBP := 0, castLatency := 0,
    conjugated := false, fullPrecision := true,
    quantization := "Truncate", overflow := "Wrap" }

def exampleInputs : Inputs := ⟨⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩⟩

theorem example_legal : Valid exampleCfg := by decide

theorem conjugate_witness :
    (run exampleCfg (fun _ => exampleInputs) 4).map (fun e => (e.value.re, e.value.im)) =
      some (-5, 10) ∧
    (run { exampleCfg with conjugated := true } (fun _ => exampleInputs) 4).map
      (fun e => (e.value.re, e.value.im)) = some (11, 2) := by decide

def overflowCfg : Cfg :=
  { exampleCfg with cWidth := 2, cBP := 0, fullPrecision := false, overflow := "Saturate" }

def overflowInputs : Inputs := ⟨⟨3, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩

theorem saturation_and_flag :
    (run overflowCfg (fun _ => overflowInputs) 4).map (fun e => e.value.re) = some 1 ∧
    (run { overflowCfg with overflow := "Wrap" } (fun _ => overflowInputs) 4).map
      (fun e => e.value.re) = some (-1) ∧
    (run { overflowCfg with overflow := "Flag as error" } (fun _ => overflowInputs) 4).map
      (fun e => e.value.errors) = some (true, false) := by decide

def truncationCfg : Cfg :=
  { exampleCfg with
    aBP := 1, cWidth := 6, cBP := 0, fullPrecision := false,
    quantization := "Round  (unbiased: Even Values)" }

def truncationInputs : Inputs := ⟨⟨-1, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩

theorem rounding_ties :
    (run truncationCfg (fun _ => truncationInputs) 4).map (fun e => e.value.re) = some 0 ∧
    (run { truncationCfg with quantization := "Round  (unbiased: +/- Inf)" }
      (fun _ => truncationInputs) 4).map (fun e => e.value.re) = some (-1) ∧
    (run { truncationCfg with quantization := "Truncate" }
      (fun _ => truncationInputs) 4).map (fun e => e.value.re) = some (-1) := by decide

theorem no_external_controls : Structure.inputNames = ["a_re", "a_im", "b_re", "b_im"] := by
  decide

theorem full_precision_delivery (c : Cfg) (h : Valid c)
    (hp : c.fullPrecision = true) (x : Nat → Inputs) (n : Nat) :
    (run c x (n + latency c)).map (fun e => (⟨e.value.re, e.value.im⟩ : Pair)) =
      some (polynomial c.conjugated (normalize c (x n))) := by
  rw [run_delivery c h]
  change some (cast c (polynomial c.conjugated (normalize c (x n)))) = _
  rw [(full_precision_exact c h (x n) hp).1]

/-- Every finite input block drains at its exact fixed-latency output interval. -/
theorem finite_trace_delivery (c : Cfg) (h : Valid c) (x : Nat → Inputs)
    (N : Nat) (i : Fin N) :
    run c x (i.val + latency c) = some ⟨i.val, contractValue c (x i.val)⟩ ∧
    latency c ≤ i.val + latency c ∧ i.val + latency c < N + latency c := by
  exact ⟨run_delivery c h x i.val, by omega, by omega⟩

/-- Configuration changes parameters only: all source node identities, kinds,
port counts and the complete connectivity remain the saved drawing's topology. -/
theorem generated_topology (c : Cfg) :
    (generatedNodes c).map (fun n => (n.name, n.sid, n.kind, n.inputs, n.outputs)) =
      Structure.nodes.map (fun n => (n.name, n.sid, n.kind, n.inputs, n.outputs)) :=
  Structure.configured_topology_preserved (generatedParameters c)

theorem generated_public_interface (c : Cfg) :
    ((generatedNodes c).filter (fun n => n.kind == .inport)).map Structure.Node.name =
      ["a_re", "a_im", "b_re", "b_im"] ∧
    ((generatedNodes c).filter (fun n => n.kind == .outport)).map Structure.Node.name =
      ["c_re", "c_im"] := by
  constructor <;> rfl

theorem generated_input_settings (c : Cfg) :
    generatedParameter c "realign_a_re" "n_bits" = some (toString c.aWidth) ∧
    generatedParameter c "realign_a_im" "n_bits" = some (toString c.aWidth) ∧
    generatedParameter c "realign_b_re" "n_bits" = some (toString c.bWidth) ∧
    generatedParameter c "realign_b_im" "n_bits" = some (toString c.bWidth) ∧
    generatedParameter c "realign_a_re" "bin_pt" = some (toString c.aBP) ∧
    generatedParameter c "realign_a_im" "bin_pt" = some (toString c.aBP) ∧
    generatedParameter c "realign_b_re" "bin_pt" = some (toString c.bBP) ∧
    generatedParameter c "realign_b_im" "bin_pt" = some (toString c.bBP) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem generated_output_settings (c : Cfg) :
    generatedParameter c "cast_c_re" "n_bits" = some (toString (outWidth c)) ∧
    generatedParameter c "cast_c_im" "n_bits" = some (toString (outWidth c)) ∧
    generatedParameter c "cast_c_re" "bin_pt" = some (toString (outBP c)) ∧
    generatedParameter c "cast_c_im" "bin_pt" = some (toString (outBP c)) ∧
    generatedParameter c "cast_c_re" "latency" = some (toString c.castLatency) ∧
    generatedParameter c "cast_c_im" "latency" = some (toString c.castLatency) ∧
    generatedParameter c "reinterp_c_re" "bin_pt" = some (toString (c.aBP + c.bBP)) ∧
    generatedParameter c "reinterp_c_im" "bin_pt" = some (toString (c.aBP + c.bBP)) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem generated_cast_modes (c : Cfg) :
    generatedParameter c "cast_c_re" "quantization" = some (if c.fullPrecision then "Truncate" else c.quantization) ∧
    generatedParameter c "cast_c_im" "quantization" = some (if c.fullPrecision then "Truncate" else c.quantization) ∧
    generatedParameter c "cast_c_re" "overflow" = some (if c.fullPrecision then "Wrap" else c.overflow) ∧
    generatedParameter c "cast_c_im" "overflow" = some (if c.fullPrecision then "Wrap" else c.overflow) ∧
    generatedParameter c "cast_c_re" "arith_type" = some "Signed  (2's comp)" ∧
    generatedParameter c "cast_c_im" "arith_type" = some "Signed  (2's comp)" := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem generated_alu_settings (c : Cfg) :
    generatedParameter c "alumode0" "const" =
      some (toString (if c.conjugated then 3 else 0 : Nat)) ∧
    generatedParameter c "alumode1" "const" = some "0" ∧
    generatedParameter c "alumode2" "const" = some "0" ∧
    generatedParameter c "alumode3" "const" =
      some (toString (if c.conjugated then 0 else 3 : Nat)) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The eight fixed sign-extension converters are all at binary point zero and
add no clock stages; the A paths are 30 bits and the B paths are 18 bits. -/
theorem generated_extension_formats (c : Cfg) :
    extensionFormats c =
      [(some "30", some "0", some "0"), (some "30", some "0", some "0"),
       (some "30", some "0", some "0"), (some "18", some "0", some "0"),
       (some "18", some "0", some "0"), (some "30", some "0", some "0"),
       (some "18", some "0", some "0"), (some "18", some "0", some "0")] := by
  rfl

theorem generated_latency (c : Cfg) :
    latency c = Structure.totalCycles c.castLatency := rfl

/-- Both A/B register counts and the multiplier/P switches are read from the
actual generated DSP nodes before comparison with the represented stage paths. -/
theorem generated_register_paths (c : Cfg) :
    generatedRegisterPath c "DSP48E_0" = some Structure.firstDSPPath ∧
    generatedRegisterPath c "DSP48E_1" = some Structure.secondDSPPath ∧
    generatedRegisterPath c "DSP48E_2" = some Structure.firstDSPPath ∧
    generatedRegisterPath c "DSP48E_3" = some Structure.secondDSPPath := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem generated_dsp_cycles (c : Cfg) : generatedDspCycles c = some 4 := by
  obtain ⟨h0, h1, h2, h3⟩ := generated_register_paths c
  simp only [generatedDspCycles, h0, h1, h2, h3]
  rfl

/-- The execution latency equals the aligned generated DSP path plus the
latency actually assigned to each of the two output conversion nodes. -/
theorem generated_timing_bridge (c : Cfg) :
    (generatedDspCycles c).map (fun d => d + c.castLatency) = some (latency c) ∧
    generatedParameter c "cast_c_re" "latency" = some (toString c.castLatency) ∧
    generatedParameter c "cast_c_im" "latency" = some (toString c.castLatency) := by
  refine ⟨?_, rfl, rfl⟩
  rw [generated_dsp_cycles]
  rfl

/-- The source OPMODE and zero carry inputs used by primitive composition are
the actual generated constant-node parameters, unchanged in every mode. -/
theorem generated_constant_controls (c : Cfg) :
    (["opmode0", "opmode1", "opmode2", "opmode3"].map
      (fun name => generatedParameter c name "const")) =
      Structure.opModes.map (fun n => some (toString n)) ∧
    (["carryin0", "carryin1", "carryin2", "carryin3"].map
      (fun name => generatedParameter c name "const")) =
      Structure.carryInputs.map (fun n => some (toString n)) ∧
    (["carryinsel0", "carryinsel1", "carryinsel2", "carryinsel3"].map
      (fun name => generatedParameter c name "const")) =
      Structure.carrySelectors.map (fun n => some (toString n)) := by
  exact ⟨rfl, rfl, rfl⟩

/-- The public contract's metadata is exactly what the initializer assigned to
both output converters, for every legal history and every produced event. -/
theorem run_generated_metadata (c : Cfg) (h : Valid c) (x : Nat → Inputs)
    (t : Nat) (e : Event Output) (he : run c x t = some e) :
    generatedParameter c "cast_c_re" "n_bits" = some (toString e.value.width) ∧
    generatedParameter c "cast_c_im" "n_bits" = some (toString e.value.width) ∧
    generatedParameter c "cast_c_re" "bin_pt" = some (toString e.value.binPt) ∧
    generatedParameter c "cast_c_im" "bin_pt" = some (toString e.value.binPt) := by
  obtain ⟨hw, hb⟩ := run_output_metadata c h x t e he
  rw [hw, hb]
  have hg := generated_output_settings c
  exact ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1⟩

theorem generated_connectivity (c : Cfg) :
    (generatedWires c).length = 50 ∧
    Structure.requiredEdges.all (fun e => (generatedWires c).contains e) = true ∧
    (generatedWires c).all (fun e => Structure.requiredEdges.contains e) = true ∧
    ((generatedWires c).map (fun e => (e.target, e.targetPort))).Nodup :=
  ⟨rfl, Structure.complete_routes.2.2.1, Structure.complete_routes.2.2.2,
    Structure.input_ports_have_unique_drivers⟩

/-- Independent post-initialization profiles, including unchanged fields. -/
def expectedConvert (name : String) (sid w bp d : Nat)
    (q : String := "Truncate") (o : String := "Wrap") : Structure.Node :=
  ⟨name, sid, .convert, 1, 1,
   [("gui_display_data_type", "Fixed-point"), ("arith_type", "Signed  (2's comp)"),
    ("n_bits", toString w), ("bin_pt", toString bp), ("quantization", q),
    ("overflow", o), ("en", "off"), ("latency", toString d),
    ("pipeline", "on"), ("dbl_ovrd", "off")]⟩

def expectedReinterpret (name : String) (sid bp : Nat) : Structure.Node :=
  ⟨name, sid, .reinterpret, 1, 1,
   [("force_arith_type", "on"), ("arith_type", "Signed  (2's comp)"),
    ("force_bin_pt", "on"), ("bin_pt", toString bp)]⟩

def expectedControl (name : String) (sid w v : Nat) : Structure.Node :=
  ⟨name, sid, .constant, 0, 1,
   [("const", toString v), ("gui_display_data_type", "Fixed-point"),
    ("arith_type", "Unsigned"), ("n_bits", toString w), ("bin_pt", "0"),
    ("explicit_period", "off"), ("period", "1"), ("dbl_ovrd", "off")]⟩

def expectedDrawing (c : Cfg) : List Structure.Node :=
  let width := if c.fullPrecision then c.aWidth + c.bWidth + 1 else c.cWidth
  let bp := if c.fullPrecision then c.aBP + c.bBP else c.cBP
  let q := if c.fullPrecision then "Truncate" else c.quantization
  let o := if c.fullPrecision then "Wrap" else c.overflow
  [
   ⟨"a_re", 1, .inport, 0, 1, [("Port", "1")]⟩,
   ⟨"a_im", 2, .inport, 0, 1, [("Port", "2")]⟩,
   ⟨"b_re", 3, .inport, 0, 1, [("Port", "3")]⟩,
   ⟨"b_im", 4, .inport, 0, 1, [("Port", "4")]⟩,
   expectedConvert "Convert" 5 30 0 0,
   expectedConvert "Convert1" 6 30 0 0,
   expectedConvert "Convert2" 7 30 0 0,
   expectedConvert "Convert3" 8 18 0 0,
   expectedConvert "Convert4" 9 18 0 0,
   expectedConvert "Convert5" 10 30 0 0,
   expectedConvert "Convert6" 11 18 0 0,
   expectedConvert "Convert7" 12 18 0 0,
   ⟨"DSP48E_0", 13, .dsp48e, 6, 2, Structure.dspParameters 1 false true⟩,
   ⟨"DSP48E_1", 14, .dsp48e, 7, 1, Structure.dspParameters 2 true false⟩,
   ⟨"DSP48E_2", 15, .dsp48e, 6, 2, Structure.dspParameters 1 false true⟩,
   ⟨"DSP48E_3", 16, .dsp48e, 7, 1, Structure.dspParameters 2 true false⟩,
   ⟨"Terminator", 17, .terminator, 1, 0, []⟩,
   ⟨"Terminator1", 18, .terminator, 1, 0, []⟩,
   expectedControl "alumode0" 19 4 (if c.conjugated then 3 else 0),
   expectedControl "alumode1" 20 4 0,
   expectedControl "alumode2" 21 4 0,
   expectedControl "alumode3" 22 4 (if c.conjugated then 0 else 3),
   expectedControl "carryin0" 23 1 0,
   expectedControl "carryin1" 24 1 0,
   expectedControl "carryin2" 25 1 0,
   expectedControl "carryin3" 26 1 0,
   expectedControl "carryinsel0" 27 3 0,
   expectedControl "carryinsel1" 28 3 0,
   expectedControl "carryinsel2" 29 3 0,
   expectedControl "carryinsel3" 30 3 0,
   expectedConvert "cast_c_im" 31 width bp c.castLatency q o,
   expectedConvert "cast_c_re" 32 width bp c.castLatency q o,
   expectedControl "opmode0" 33 7 5,
   expectedControl "opmode1" 34 7 21,
   expectedControl "opmode2" 35 7 5,
   expectedControl "opmode3" 36 7 21,
   expectedConvert "realign_a_im" 37 c.aWidth c.aBP 0,
   expectedConvert "realign_a_re" 38 c.aWidth c.aBP 0,
   expectedConvert "realign_b_im" 39 c.bWidth c.bBP 0,
   expectedConvert "realign_b_re" 40 c.bWidth c.bBP 0,
   expectedReinterpret "reinterp_a_im" 41 0,
   expectedReinterpret "reinterp_a_re" 42 0,
   expectedReinterpret "reinterp_b_im" 43 0,
   expectedReinterpret "reinterp_b_re" 44 0,
   expectedReinterpret "reinterp_c_im" 45 (c.aBP + c.bBP),
   expectedReinterpret "reinterp_c_re" 46 (c.aBP + c.bBP),
   ⟨"c_re", 47, .outport, 1, 0, [("Port", "1"), ("VectorParamsAs1DForOutWhenUnconnected", "off")]⟩,
   ⟨"c_im", 48, .outport, 1, 0, [("Port", "2"), ("VectorParamsAs1DForOutWhenUnconnected", "off")]⟩]

/-- All 48 initialized children, independently specified by SID. -/
theorem generated_drawing_exact (c : Cfg) :
    generatedNodes c = expectedDrawing c := rfl

theorem saved_drawing_exact :
    Structure.nodes = expectedDrawing ({} : Cfg) := rfl

end Casper.CmultDsp48e

namespace Casper.CmultDsp48e
namespace Simulink
open Casper.Simulink

/-- Input order is real A, imaginary A, real B, imaginary B. -/
def inputs (c : Cfg) : Ports :=
  ⟨Fin 4, fun i => if i.val < 2 then signedTy c.aWidth c.aBP else signedTy c.bWidth c.bBP, true⟩

def outputs (c : Cfg) : Ports := bus (Fin 2) (signedTy (outWidth c) (outBP c))

variable {c : Cfg}

def encode (x : Stream (inputs c)) (t : Nat) : Inputs :=
  ⟨⟨((x t).data (0 : Fin 4)).toInt, c.aBP⟩, ⟨((x t).data (1 : Fin 4)).toInt, c.aBP⟩,
   ⟨((x t).data (2 : Fin 4)).toInt, c.bBP⟩, ⟨((x t).data (3 : Fin 4)).toInt, c.bBP⟩⟩

def frame (x : Stream (inputs c)) : Option (Event Output) → PortFrame (outputs c)
  | none => ⟨fun _ => 0, false⟩
  | some e => ⟨fun i => BitVec.ofInt (outWidth c)
      (if i.val = 0 then e.value.re else e.value.im), (x e.origin).sync⟩

def block (c : Cfg) : SimulinkBlock (inputs c) (outputs c) :=
  ⟨fun x t => frame x (run c (encode x) t)⟩

theorem spec (c : Cfg) (h : Valid c) :
    Spec (block c) (fun x t => frame x (Casper.CmultDsp48e.spec c (encode x) t)) := by
  intro x
  funext t
  simp only [block, run_contract c h]

theorem sync (c : Cfg) (h : Valid c) : SyncContract (block c) (latency c) := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  rw [spec c h x]
  funext t
  simp only [pulses, shift, Casper.CmultDsp48e.spec]
  split <;> rfl

end Simulink
end Casper.CmultDsp48e
