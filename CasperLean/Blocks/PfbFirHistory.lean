import CasperLean.Blocks.PfbFir

/-! Causal consistency and nonzero operation of the complete PFB FIR model,
including multi-tap (`T = 2`), singleton (`T = 1`, CASPER-220), and automatic
output width (`BitWidthOut = 0`, CASPER-281) witnesses.
These results compare two independently supplied arbitrary input histories;
they do not merely compare two list lengths for one fixed history. -/
namespace Casper.PfbFir

open CasperLean.LastTap

theorem coefficientSpec_prefix {α : Type u} (zero : α) (bram fan depth : Nat) (rom : Nat → α)
    (a b : Nat → Bool) (t : Nat) (same : ∀ k, k ≤ t → a k = b k) :
    Clock.coefficientSpec zero bram fan depth rom a t =
      Clock.coefficientSpec zero bram fan depth rom b t := by
  rw [← Clock.coeffWord_contract, ← Clock.coeffWord_contract]
  exact Clock.coeffWord_prefix zero bram fan depth rom a b t same

theorem productSpec_prefix (c : Config) (coeff : Coefficients c)
    (width : Pol c → Lane c → Nat) (a b : Input c width)
    (p : Pol c) (lane : Lane c) (imag : Bool) (slot t : Nat)
    (dataSame : ∀ s, s ≤ t → a.data p lane s = b.data p lane s)
    (syncSame : ∀ s, s ≤ t → a.sync s = b.sync s) :
    productSpec c coeff width a p lane imag slot t =
      productSpec c coeff width b p lane imag slot t := by
  unfold productSpec
  by_cases hm : c.mult ≤ t
  · simp only [hm, ↓reduceIte]
    have hc := coefficientSpec_prefix 0 c.bram c.fan c.phases
      (coefficientROM c coeff lane.val slot) a.sync b.sync (t-c.mult)
      (fun s hs => syncSame s (by omega))
    rw [hc]
    by_cases hd : c.front + (c.taps-1-slot)*c.phases ≤ t-c.mult
    · simp only [hd, ↓reduceIte]
      rw [dataSame _ (by omega)]
    · simp [hd]
  · simp [hm]

theorem componentSpec_prefix (c : Config) (coeff : Coefficients c)
    (width : Pol c → Lane c → Nat) (a b : Input c width)
    (p : Pol c) (lane : Lane c) (imag : Bool) (t : Nat)
    (dataSame : ∀ s, s ≤ t → a.data p lane s = b.data p lane s)
    (syncSame : ∀ s, s ≤ t → a.sync s = b.sync s) :
    componentSpec c coeff width a p lane imag t =
      componentSpec c coeff width b p lane imag t := by
  unfold componentSpec
  by_cases filled : c.tail ≤ t
  · simp only [filled, ↓reduceIte]
    have hs : Tree.sumFirst c.taps
        (fun slot => productSpec c coeff width a p lane imag slot (t-c.tail)) =
        Tree.sumFirst c.taps
        (fun slot => productSpec c coeff width b p lane imag slot (t-c.tail)) := by
      apply Tree.sumFirst_congr
      intro slot _
      exact productSpec_prefix c coeff width a b p lane imag slot (t-c.tail)
        (fun s hs => dataSame s (by omega)) (fun s hs => syncSame s (by omega))
    rw [hs]
  · simp [filled]

theorem outputComponent_prefix (c : Config) (coeff : Coefficients c)
    (width : Pol c → Lane c → Nat) (a b : Input c width)
    (p : Pol c) (lane : Lane c) (imag : Bool) (t : Nat)
    (dataSame : ∀ s, s ≤ t → a.data p lane s = b.data p lane s)
    (syncSame : ∀ s, s ≤ t → a.sync s = b.sync s) :
    outputComponent c coeff width a p lane imag t =
      outputComponent c coeff width b p lane imag t := by
  rw [component_correct, component_correct]
  exact componentSpec_prefix c coeff width a b p lane imag t dataSame syncSame

/-- No output at clock t depends on later input or resynchronization events. -/
theorem runCircuit_prefix (c : Config) (coeff : Coefficients c)
    (width : Pol c → Lane c → Nat) (a b : Input c width) (t : Nat)
    (dataSame : ∀ p lane s, s ≤ t → a.data p lane s = b.data p lane s)
    (syncSame : ∀ s, s ≤ t → a.sync s = b.sync s) :
    runCircuit c coeff width a t = runCircuit c coeff width b t := by
  have hd : ∀ p lane imag,
      outputComponent c coeff width a p lane imag t =
        outputComponent c coeff width b p lane imag t := by
    intro p lane imag
    exact outputComponent_prefix c coeff width a b p lane imag t
      (dataSame p lane) syncSame
  have hs := Clock.syncOut_prefix c.bram c.fan c.phases c.taps c.mult c.add
    a.sync b.sync t syncSame
  simp only [runCircuit, hd, hs]

/-- A small legal source domain for every rounding and implementation-sharing
class. PFBSize 2 with one lane gives D = 4 phases and BRAM latency R = 1, so
`0 < R` and `D > R+1` hold; two-bit signed data and coefficients and a
three-bit output keep the filter result exact (no wrap). -/
def productiveRaw (q : Quantization) (biplex shared distributed : Bool) : RawConfig :=
  { maskDefaults with
    pfbSize := 2
    nInputs := 0
    taps := 2
    bitWidthIn := 2
    bitWidthOut := 3
    coeffBitWidth := 2
    addLatency := 0
    multLatency := 0
    bramLatency := 1
    fanLatency := some 0
    makeBiplex := if biplex then "on" else "off"
    coeffsShare := if shared then "on" else "off"
    coeffDistMem := if distributed then "on" else "off"
    quantization := quantizationName q }

def productiveConfig (q : Quantization) (biplex shared distributed : Bool) : Config :=
  ⟨productiveRaw q biplex shared distributed, by
    cases q <;> cases biplex <;> cases shared <;> cases distributed <;> decide⟩

theorem productive_config_legal (q : Quantization) (biplex shared distributed : Bool) :
    resolve (productiveRaw q biplex shared distributed) =
      some (productiveConfig q biplex shared distributed) :=
  resolve_config (productiveConfig q biplex shared distributed)

theorem productive_memory_domain (q : Quantization) (biplex shared distributed : Bool) :
    (productiveConfig q biplex shared distributed).phases = 4 ∧
    (productiveConfig q biplex shared distributed).bram = 1 ∧
    (productiveConfig q biplex shared distributed).bram + 1 <
      (productiveConfig q biplex shared distributed).phases := by
  exact ⟨rfl, rfl, (productiveConfig q biplex shared distributed).memory_domain
    (by simp [Config.taps, productiveConfig, productiveRaw])⟩

/-- Ideal coefficient -1/2 in every phase of the first tap and zero elsewhere,
with exactly the matching two-bit fixed-point ROM words (code -1 = 0b11).
This is not a zero-filter witness. -/
def productiveCoefficients (q : Quantization) (biplex shared distributed : Bool) :
    Coefficients (productiveConfig q biplex shared distributed) :=
  ⟨2, by decide, (fun i => if i < 4 then -1 else 0),
    (fun i => if i < 4 then BitVec.ofNat 2 3 else 0), 0⟩

/-- Constant complex input: real code -2 (value -1), imaginary code 1 (value
1/2), packed real-high as 0b10_01. -/
def productiveInput (q : Quantization) (biplex shared distributed : Bool) :
    Input (productiveConfig q biplex shared distributed) (fun _ _ => 4) :=
  ⟨fun _ _ _ => BitVec.ofNat 4 9, fun _ => false⟩

def productivePol (q : Quantization) (biplex shared distributed : Bool) :
    Pol (productiveConfig q biplex shared distributed) :=
  ⟨0, by
    change 0 < if (if biplex then "on" else "off") = "on" then 2 else 1
    cases biplex <;> decide⟩

def productiveLane (q : Quantization) (biplex shared distributed : Bool) :
    Lane (productiveConfig q biplex shared distributed) := ⟨0, by change 0 < 1; decide⟩

/-- All three rounding selections, both polarization modes, both coefficient
sharing choices and both memory choices admit a legal nonzero physical result
at clock 6 = G + D (G = R+1+F = 2), once the first-tap product is filled.
The packed word 0b010_111 is the exact, non-wrapped filter value: real
(-1)(-1/2) = 1/2 (code 2) and imaginary (1/2)(-1/2) = -1/4 (code -1), both with
two fractional bits in a three-bit signed output. -/
theorem nonzero_productive_witness_all_polarizations
    (q : Quantization) (biplex shared distributed : Bool)
    (p : Pol (productiveConfig q biplex shared distributed)) :
    (runCircuit (productiveConfig q biplex shared distributed)
      (productiveCoefficients q biplex shared distributed) (fun _ _ => 4)
      (productiveInput q biplex shared distributed) 6).data
      p
      (productiveLane q biplex shared distributed) = BitVec.ofNat 6 23 := by
  simp only [runCircuit, component_correct]
  have htail : (productiveConfig q biplex shared distributed).tail = 0 := by
    simp [Config.tail, Config.add, productiveConfig, productiveRaw]
  simp only [componentSpec, htail, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  simp [productSpec, productiveInput, productiveCoefficients, productiveLane,
    outputQuantization, outputShift, outputBits, adderBits, Numeric.selectedQuantization,
    Numeric.scaleShift, Numeric.adderWidth, Numeric.treeResult, bitGrowth, productiveConfig,
    productiveRaw, Config.effectiveOutputBits, Config.productBP, Config.inputBits,
    Config.coeffBits, Config.phases, Config.mult, Config.front,
    Config.bram, Config.fan, Config.lanes, Config.samples, Config.taps,
    coefficientROM, coefficientIndex, inputCode, Tree.sumFirst,
    Clock.coefficientSpec, Clock.coefficientLatency, Clock.resetOrigin]
  decide

theorem nonzero_productive_witness (q : Quantization) (biplex shared distributed : Bool) :
    (runCircuit (productiveConfig q biplex shared distributed)
      (productiveCoefficients q biplex shared distributed) (fun _ _ => 4)
      (productiveInput q biplex shared distributed) 6).data
      (productivePol q biplex shared distributed)
      (productiveLane q biplex shared distributed) = BitVec.ofNat 6 23 :=
  nonzero_productive_witness_all_polarizations q biplex shared distributed
    (productivePol q biplex shared distributed)

/-- The witness output decodes to the exact products of the decoded input and
coefficient codes, and the three-bit adder holds both without wrapping. -/
theorem productive_witness_exact_value (q : Quantization) (biplex shared distributed : Bool)
    (p : Pol (productiveConfig q biplex shared distributed)) :
    (CasperLean.LastTap.unpack
      ((runCircuit (productiveConfig q biplex shared distributed)
        (productiveCoefficients q biplex shared distributed) (fun _ _ => 4)
        (productiveInput q biplex shared distributed) 6).data
        p (productiveLane q biplex shared distributed))).re.toInt = (-2) * (-1) ∧
    (CasperLean.LastTap.unpack
      ((runCircuit (productiveConfig q biplex shared distributed)
        (productiveCoefficients q biplex shared distributed) (fun _ _ => 4)
        (productiveInput q biplex shared distributed) 6).data
        p (productiveLane q biplex shared distributed))).im.toInt = 1 * (-1) ∧
    adderBits (productiveConfig q biplex shared distributed)
      (productiveCoefficients q biplex shared distributed) = 3 ∧
    Numeric.wrap 3 2 = 2 ∧ Numeric.wrap 3 (-1) = -1 := by
  rw [nonzero_productive_witness_all_polarizations q biplex shared distributed p]
  have hre : (CasperLean.LastTap.unpack (width := 3) (BitVec.ofNat 6 23)).re.toInt =
      (-2) * (-1) := by decide
  have him : (CasperLean.LastTap.unpack (width := 3) (BitVec.ofNat 6 23)).im.toInt =
      1 * (-1) := by decide
  exact ⟨hre, him, rfl, by decide, by decide⟩

/-- Positive CASPER-220 + CASPER-281 nonzero witness: `T = 1` singleton with
automatic `BitWidthOut = 0` (resolving to `adderBits = 3`), all three rounding
modes, and all polarization/sharing/memory modes produces exact packed output
`BitVec.ofNat 6 23` at clock `2 = G` (`R = 1, F = 0, M = 0, A = 0`). -/
def singletonAutoRaw (q : Quantization) (biplex shared distributed : Bool) : RawConfig :=
  { productiveRaw q biplex shared distributed with taps := 1, bitWidthOut := 0 }

def singletonAutoConfig (q : Quantization) (biplex shared distributed : Bool) : Config :=
  ⟨singletonAutoRaw q biplex shared distributed, by
    cases q <;> cases biplex <;> cases shared <;> cases distributed <;> decide⟩

def singletonAutoCoefficients (q : Quantization) (biplex shared distributed : Bool) :
    Coefficients (singletonAutoConfig q biplex shared distributed) :=
  ⟨2, by decide, (fun _ => -1), (fun _ => BitVec.ofNat 2 3), 0⟩

def singletonAutoInput (q : Quantization) (biplex shared distributed : Bool) :
    Input (singletonAutoConfig q biplex shared distributed) (fun _ _ => 4) :=
  ⟨fun _ _ _ => BitVec.ofNat 4 9, fun t => t == 0⟩

def singletonAutoLane (q : Quantization) (biplex shared distributed : Bool) :
    Lane (singletonAutoConfig q biplex shared distributed) := ⟨0, by change 0 < 1; decide⟩

theorem singleton_auto_width_nonzero_witness
    (q : Quantization) (biplex shared distributed : Bool)
    (p : Pol (singletonAutoConfig q biplex shared distributed)) :
    outputBits (singletonAutoConfig q biplex shared distributed)
      (singletonAutoCoefficients q biplex shared distributed) = 3 ∧
    (runCircuit (singletonAutoConfig q biplex shared distributed)
      (singletonAutoCoefficients q biplex shared distributed) (fun _ _ => 4)
      (singletonAutoInput q biplex shared distributed) 2).data
      p (singletonAutoLane q biplex shared distributed) = BitVec.ofNat 6 23 ∧
    (runCircuit (singletonAutoConfig q biplex shared distributed)
      (singletonAutoCoefficients q biplex shared distributed) (fun _ _ => 4)
      (singletonAutoInput q biplex shared distributed) 2).syncOut = true := by
  refine ⟨rfl, ?_, ?_⟩
  · simp only [runCircuit, component_correct]
    have htail : (singletonAutoConfig q biplex shared distributed).tail = 0 := by
      simp [Config.tail, Config.add, singletonAutoConfig, singletonAutoRaw, productiveRaw]
    simp only [componentSpec, htail, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    simp [productSpec, singletonAutoInput, singletonAutoCoefficients, singletonAutoLane,
      outputQuantization, outputShift, outputBits, Numeric.selectedQuantization,
      Numeric.scaleShift, Numeric.treeResult, bitGrowth,
      singletonAutoConfig, singletonAutoRaw, productiveRaw, Config.effectiveOutputBits,
      Config.productBP, Config.inputBits, Config.coeffBits, Config.phases,
      Config.mult, Config.front, Config.bram, Config.fan, Config.lanes, Config.samples,
      Config.taps, coefficientROM, coefficientIndex, inputCode, Tree.sumFirst,
      Clock.coefficientSpec, Clock.coefficientLatency, Clock.resetOrigin]
    decide
  · simp [runCircuit, singletonAutoInput, singletonAutoConfig, singletonAutoRaw,
      productiveRaw, Config.bram, Config.fan, Config.phases, Config.taps, Config.mult,
      Config.add, Clock.syncOut, Clock.lastSyncLatency, Clock.syncChain,
      Clock.coefficientSync, Clock.coefficientLatency, Pipeline.delay_eq]

end Casper.PfbFir
