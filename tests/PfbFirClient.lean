import CasperLean.Candidates

/- Public client: every family entry point is reachable through Candidates. -/
namespace Casper.PfbFir.Client

example (raw : RawConfig) :
    (raw.Legal ∧ ∃ c, resolve raw = some c) ∨ (¬ raw.Legal ∧ resolve raw = none) :=
  configuration_coverage raw

example (c : Config) : WidthLegal c (fun _ _ => c.inputBits + c.inputBits) :=
  intended_complex_width_legal c

example (c : Config) (coeff : Coefficients c) (width : Pol c → Lane c → Nat)
    (x : Input c width) (t : Nat) :
    (∀ p lane,
      NumericalContract c coeff width x p lane false t
        (CasperLean.LastTap.unpack ((runCircuit c coeff width x t).data p lane)).re ∧
      NumericalContract c coeff width x p lane true t
        (CasperLean.LastTap.unpack ((runCircuit c coeff width x t).data p lane)).im) ∧
    (∀ slot : Fin c.taps, (runCircuit c coeff width x t).origins slot =
      if pathLatency c slot ≤ t then some (t - pathLatency c slot) else none) ∧
    (runCircuit c coeff width x t).signed = false ∧
    (runCircuit c coeff width x t).binaryPoint = 0 ∧
    ((runCircuit c coeff width x t).syncOut = true ↔
      Clock.SyncSpec c.bram c.fan c.phases c.taps c.mult c.add x.sync t) :=
  complete_contract c coeff width x t

example (bram fan delay taps mult add : Nat) (sync : Nat → Bool) (t : Nat) :
    Clock.syncOut bram fan delay taps mult add sync t = true ↔
      Clock.SyncSpec bram fan delay taps mult add sync t :=
  Clock.syncOut_contract bram fan delay taps mult add sync t

example (zero : α) (bram fan depth : Nat) (rom : Nat → α)
    (sync : Nat → Bool) (t : Nat) :
    Clock.coeffWord zero bram fan depth rom sync t =
      Clock.coefficientSpec zero bram fan depth rom sync t :=
  Clock.coeffWord_contract zero bram fan depth rom sync t

example (adderBits n latency outputWidth : Nat) (two : 2 ≤ n)
    (mode : Numeric.Quantization) (shift : Int) (x : Nat → Nat → Int) (t : Nat) :
    Numeric.ComponentContract adderBits n latency outputWidth mode shift x t
      (Numeric.component adderBits n latency outputWidth mode shift x t) :=
  Numeric.component_refines adderBits n latency outputWidth two mode shift x t

example (mode : Numeric.Quantization) (productBP growth outputWidth : Nat) (x : Int) :
    Numeric.convert (Numeric.selectedQuantization mode productBP growth outputWidth) outputWidth
      (Numeric.scaleShift productBP growth outputWidth) x =
      Numeric.convert mode outputWidth (Numeric.scaleShift productBP growth outputWidth) x :=
  Numeric.selected_quantization_convert_eq mode productBP growth outputWidth x

example (c : Config) (slot : Fin c.taps) (event : Nat) :
    originCircuit c slot.val (event + pathLatency c slot.val) = some event :=
  every_physical_path_progress c slot event

example (c : Config) (coeff : Coefficients c) (width : Pol c → Lane c → Nat)
    (a b : Input c width) (t : Nat)
    (dataSame : ∀ p lane s, s ≤ t → a.data p lane s = b.data p lane s)
    (syncSame : ∀ s, s ≤ t → a.sync s = b.sync s) :
    runCircuit c coeff width a t = runCircuit c coeff width b t :=
  runCircuit_prefix c coeff width a b t dataSame syncSame

example (count : Nat) (rom : Nat → BitVec width) (stage : Nat)
    (inside : stage < count) :
    (Routing.packLowWords ((Routing.productBus count rom).drop stage)).extractLsb' 0 width =
      rom (count - 1 - stage) :=
  Routing.coefficient_consumption count rom stage inside

example (q : Quantization) (biplex shared distributed : Bool)
    (p : Pol (productiveConfig q biplex shared distributed)) :
    (runCircuit (productiveConfig q biplex shared distributed)
      (productiveCoefficients q biplex shared distributed) (fun _ _ => 4)
      (productiveInput q biplex shared distributed) 6).data
      p
      (productiveLane q biplex shared distributed) = BitVec.ofNat 6 23 :=
  nonzero_productive_witness_all_polarizations q biplex shared distributed p

example (q : Quantization) (biplex shared distributed : Bool)
    (p : Pol (singletonAutoConfig q biplex shared distributed)) :
    outputBits (singletonAutoConfig q biplex shared distributed)
      (singletonAutoCoefficients q biplex shared distributed) = 3 ∧
    (runCircuit (singletonAutoConfig q biplex shared distributed)
      (singletonAutoCoefficients q biplex shared distributed) (fun _ _ => 4)
      (singletonAutoInput q biplex shared distributed) 2).data
      p (singletonAutoLane q biplex shared distributed) = BitVec.ofNat 6 23 ∧
    (runCircuit (singletonAutoConfig q biplex shared distributed)
      (singletonAutoCoefficients q biplex shared distributed) (fun _ _ => 4)
      (singletonAutoInput q biplex shared distributed) 2).syncOut = true :=
  singleton_auto_width_nonzero_witness q biplex shared distributed p

example (c : Config) (lane tap phase : Nat) :
    coefficientIndex c lane tap phase =
      matlabCoeffStart c (tap + 1) lane + phase * 2 ^ c.raw.nInputs.toNat - 1 :=
  coefficientIndex_matlab c lane tap phase

example (c : Config) {lane₁ tap₁ phase₁ lane₂ tap₂ phase₂ : Nat}
    (hl₁ : lane₁ < c.lanes) (hp₁ : phase₁ < c.phases)
    (hl₂ : lane₂ < c.lanes) (hp₂ : phase₂ < c.phases)
    (h : coefficientIndex c lane₁ tap₁ phase₁ = coefficientIndex c lane₂ tap₂ phase₂) :
    lane₁ = lane₂ ∧ tap₁ = tap₂ ∧ phase₁ = phase₂ :=
  coefficientIndex_injective c hl₁ hp₁ hl₂ hp₂ h

example (r : RawConfig) (computedWidth : Nat) (h : r.bitWidthOut = 0) :
    (Source.lastTapRawParameters r computedWidth).bitWidthOut = (computedWidth : Int) :=
  Source.last_tap_auto_width_resolved r computedWidth h

example (n : Int) :
    (MultValue.finite n 0).invalid = true ∧ selectMultipliers [.finite n 0] = .invalidStage 1 :=
  zero_denominator_matlab n

example (c : Config) (h : c.shared = true) :
    Source.frontKind c 1 = .alignmentDelay ∧ Source.coefficientOwner c 1 = 0 ∧
    Source.alignmentDelayLatency c = toString (c.bram + 1 + c.fan) :=
  Source.shared_second_polarization c h

example (c : Config) (a b : Source.Lane c)
    (h : Source.dataPort c a = Source.dataPort c b) : a = b :=
  Source.data_port_injective c a b h

example : Source.publicPortCount defaultConfig = 3 ∧
    Source.coefficientGeneratorCount defaultConfig = 2 ∧
    Source.alignmentDelayCount defaultConfig = 0 := Source.default_source_ports

example :
    Mask.isequaln (Mask.getVarRaw "k" [.cell [1, 1] [Mask.text "k"], Mask.num 5]) Mask.missing = true ∧
    Mask.isequaln (Mask.getVarRaw "k" [.cell [1, 1] [Mask.text "defaults"], Mask.row [Mask.text "k", Mask.num 8]]) Mask.missing = true ∧
    Mask.isequaln (Mask.getVarRaw "k" [Mask.text "defaults", Mask.row [.cell [1, 1] [Mask.text "k"], Mask.num 8]]) Mask.missing = true ∧
    Mask.matlabStrcmp (Mask.text "on") (.cell [1, 1] [Mask.text "on"]) = true :=
  Mask.get_var_nested_cell_key_not_unwrapped

example (name : String) (k : Mask.Value) (sh : List Nat) (xs rest : List Mask.Value)
    (h : Mask.cellElemStrcmp "defaults" k = true) :
    Mask.scanDefaults name (k :: .cell sh xs :: rest) = some (Mask.getVarRaw name xs) :=
  Mask.scanDefaults_recursive name k sh xs rest h

example :
    Mask.delayBramAddressCount 4 0 = 0 ∧
    Mask.delayBramAddressCount 4 (-1) = 0 ∧
    Mask.delayBramAddressCount 4 3 = 0 ∧
    Mask.delayBramAddressCount 4 2 = 2 ∧
    Mask.delayBramAddressCount 4 1 = 3 :=
  Mask.delay_bram_address_count_zero_latency

example :
    Mask.reuseBlock "m/pfb" "pol2_in1_delay" "xbsIndex_r4/Delay"
      [{ parent := "m/pfb", name := "pol2_in1_delay", handle := 7,
         source := "XBSINDEX_R4/DELAY", params := [("latency", "4")] }] false [] =
      .reused 7 [("latency", "4")] :=
  Mask.reuse_case_insensitive_source

example (c : Config) (coeff : Coefficients c) (width : Pol c → Lane c → Nat)
    (x : Input c width) (p : Pol c) (lane : Lane c) (imag : Bool) (t : Nat) :
    -(2 : Int) ^ (outputBits c coeff - 1) ≤
      (outputComponent c coeff width x p lane imag t).toInt ∧
    (outputComponent c coeff width x p lane imag t).toInt ≤
      (2 : Int) ^ (outputBits c coeff - 1) - 1 :=
  outputComponent_saturation_bounds c coeff width x p lane imag t

example : (Numeric.convert .nearestAway 8 1 255).toInt = 127 ∧
    (Numeric.convert .convergent 8 1 255).toInt = 127 :=
  ⟨Numeric.positive_full_scale_saturation_witness.1,
   Numeric.positive_full_scale_saturation_witness.2.1⟩

example (c : Config) (growth : Nat) :
    (Source.numericOverrides c growth).adderWrap = true ∧
    (Source.numericOverrides c growth).outputWrap = false := ⟨rfl, rfl⟩

end Casper.PfbFir.Client
