import Std

/-! Resolved integers after mask_integer. The typed adapter also handles
nonintegral edits, empty values, class conversion and checkbox comparison. -/

namespace Casper.CmultDsp48e

structure Config where
  aWidth : Int := 18
  aBP : Int := 17
  bWidth : Int := 18
  bBP : Int := 17
  cWidth : Int := 37
  cBP : Int := 34
  castLatency : Int := 0
  conjugated : String := "off"
  fullPrecision : String := "on"
  quantization : String := "Truncate"
  overflow : String := "Wrap"
  deriving DecidableEq, Repr

structure Cfg where
  aWidth : Nat := 18
  aBP : Nat := 17
  bWidth : Nat := 18
  bBP : Nat := 17
  cWidth : Nat := 37
  cBP : Nat := 34
  castLatency : Nat := 0
  conjugated : Bool := false
  fullPrecision : Bool := true
  quantization : String := "Truncate"
  overflow : String := "Wrap"
  deriving DecidableEq, Repr

def Valid (c : Cfg) : Prop :=
  1 ≤ c.aWidth ∧ c.aWidth ≤ 25 ∧ 1 ≤ c.bWidth ∧ c.bWidth ≤ 18 ∧
  c.aBP ≤ c.aWidth ∧ c.bBP ≤ c.bWidth ∧
  (c.fullPrecision = true ∨ (1 ≤ c.cWidth ∧ c.cBP ≤ c.cWidth))

instance (c : Cfg) : Decidable (Valid c) := by unfold Valid; infer_instance

inductive SourceError where
  | aWidthNonpositive | bWidthNonpositive | cWidthNonpositive
  | aWidthTooLarge | bWidthTooLarge
  | aBPNegative | bBPNegative | cBPNegative
  | aBPTooLarge | bBPTooLarge | cBPTooLarge
  | negativeLatency
  deriving DecidableEq, Repr

def inputCheck (r : Config) : Option SourceError :=
  if r.castLatency < 0 then some .negativeLatency
  else if r.aWidth < 1 then some .aWidthNonpositive
  else if r.bWidth < 1 then some .bWidthNonpositive
  else if r.aWidth > 25 then some .aWidthTooLarge
  else if r.bWidth > 18 then some .bWidthTooLarge
  else if r.aBP < 0 then some .aBPNegative
  else if r.bBP < 0 then some .bBPNegative
  else if r.aBP > r.aWidth then some .aBPTooLarge
  else if r.bBP > r.bWidth then some .bBPTooLarge
  else none

def customCheck (r : Config) : Option SourceError :=
  if r.cWidth < 1 then some .cWidthNonpositive
  else if r.cBP < 0 then some .cBPNegative
  else if r.cBP > r.cWidth then some .cBPTooLarge
  else none

def sourceCheck (r : Config) : Option SourceError :=
  match inputCheck r with
  | some e => some e
  | none => if r.fullPrecision = "on" then none else customCheck r

def InputsAccepted (r : Config) : Prop :=
  0 ≤ r.castLatency ∧ 1 ≤ r.aWidth ∧ 1 ≤ r.bWidth ∧ r.aWidth ≤ 25 ∧ r.bWidth ≤ 18 ∧
  0 ≤ r.aBP ∧ 0 ≤ r.bBP ∧ r.aBP ≤ r.aWidth ∧ r.bBP ≤ r.bWidth

def SourceAccepted (r : Config) : Prop :=
  InputsAccepted r ∧ (r.fullPrecision = "on" ∨ (1 ≤ r.cWidth ∧ 0 ≤ r.cBP ∧ r.cBP ≤ r.cWidth))

inductive InitResult where
  | cached
  | wrongMask
  | rejected (error : SourceError)
  | forwarded (config : Config)
  deriving DecidableEq, Repr

def initializeResolved (cacheHit rightMask : Bool) (r : Config) : InitResult :=
  if !rightMask then .wrongMask
  else match sourceCheck r with
    | some e => .rejected e
    | none => if cacheHit then .cached else .forwarded r

def resolved (r : Config) : Cfg :=
  { aWidth := r.aWidth.toNat, aBP := r.aBP.toNat,
    bWidth := r.bWidth.toNat, bBP := r.bBP.toNat,
    cWidth := r.cWidth.toNat, cBP := r.cBP.toNat,
    castLatency := r.castLatency.toNat,
    conjugated := r.conjugated == "on", fullPrecision := r.fullPrecision == "on",
    quantization := r.quantization, overflow := r.overflow }

inductive AdapterError where
  | source (error : SourceError)
  deriving DecidableEq, Repr

def executable (r : Config) : Except AdapterError Cfg :=
  match sourceCheck r with
  | some e => .error (.source e)
  | none => .ok (resolved r)

def castQuantization (c : Cfg) : String :=
  if c.fullPrecision then "Truncate" else c.quantization

def castOverflow (c : Cfg) : String :=
  if c.fullPrecision then "Wrap" else c.overflow

def outWidth (c : Cfg) : Nat :=
  if c.fullPrecision then c.aWidth + c.bWidth + 1 else c.cWidth

def outBP (c : Cfg) : Nat :=
  if c.fullPrecision then c.aBP + c.bBP else c.cBP

def latency (c : Cfg) : Nat := 4 + c.castLatency

/-- Every executable configuration has a lossless raw representative. -/
def raw (c : Cfg) : Config :=
  { aWidth := c.aWidth, aBP := c.aBP, bWidth := c.bWidth, bBP := c.bBP,
    cWidth := c.cWidth, cBP := c.cBP, castLatency := c.castLatency,
    conjugated := if c.conjugated then "on" else "off",
    fullPrecision := if c.fullPrecision then "on" else "off",
    quantization := c.quantization, overflow := c.overflow }

private theorem guard_none (p : Prop) [Decidable p] (e : SourceError) (o : Option SourceError) :
    (if p then some e else o) = none ↔ ¬p ∧ o = none := by
  by_cases h : p <;> simp [h]

theorem inputs_accepted_iff (r : Config) : inputCheck r = none ↔ InputsAccepted r := by
  simp [inputCheck, InputsAccepted, guard_none, Int.not_lt]

theorem source_acceptance_iff (r : Config) : sourceCheck r = none ↔ SourceAccepted r := by
  unfold SourceAccepted
  rw [← inputs_accepted_iff]
  cases hi : inputCheck r <;> by_cases hf : r.fullPrecision = "on" <;>
    simp [sourceCheck, hi, hf, customCheck, guard_none, Int.not_lt]

theorem configuration_coverage (r : Config) (h : SourceAccepted r) :
    executable r = .ok (resolved r) ∧ Valid (resolved r) := by
  refine ⟨by simp [executable, (source_acceptance_iff r).mpr h], ?_⟩
  rcases h with ⟨⟨hl, ha, hb, hma, hmb, hpa, hpb, hpwa, hpwb⟩, hc⟩
  simp only [Valid, resolved, beq_iff_eq]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
    hc.imp_right (fun _ => by omega)⟩

theorem cache_after_validation (r : Config) :
    initializeResolved true true r = .cached ↔ SourceAccepted r := by
  rw [← source_acceptance_iff]
  cases h : sourceCheck r <;> simp [initializeResolved, h]

theorem wrong_mask_priority (r : Config) (hit : Bool) :
    initializeResolved hit false r = .wrongMask := rfl

theorem negative_latency_rejected (r : Config) (hit : Bool) (hl : r.castLatency < 0) :
    initializeResolved hit true r = .rejected .negativeLatency ∧
    executable r = .error (.source .negativeLatency) := by
  simp [initializeResolved, executable, sourceCheck, inputCheck, hl]

theorem first_invalid_width_priority (r : Config) (hl : 0 ≤ r.castLatency) (h : r.aWidth < 1) :
    sourceCheck r = some .aWidthNonpositive := by
  simp [sourceCheck, inputCheck, h, Int.not_lt.mpr hl]

theorem full_precision_accepts (r : Config) (hf : r.fullPrecision = "on") :
    sourceCheck r = none ↔ InputsAccepted r := by
  simp [source_acceptance_iff, SourceAccepted, hf]

theorem full_precision_ignores_c (r : Config) (hf : r.fullPrecision = "on") (w b : Int) :
    sourceCheck { r with cWidth := w, cBP := b } = sourceCheck r := by
  simp [sourceCheck, inputCheck, hf]

theorem out_width_positive (c : Cfg) (h : Valid c) : 0 < outWidth c := by
  rcases h with ⟨_, _, _, _, _, _, hc⟩
  cases hf : c.fullPrecision <;> simp [hf, outWidth] at * <;> omega

theorem full_shape (c : Cfg) (h : c.fullPrecision = true) :
    outWidth c = c.aWidth + c.bWidth + 1 ∧ outBP c = c.aBP + c.bBP := by
  simp [outWidth, outBP, h]

theorem custom_shape (c : Cfg) (h : c.fullPrecision = false) :
    outWidth c = c.cWidth ∧ outBP c = c.cBP := by simp [outWidth, outBP, h]

theorem raw_resolved (c : Cfg) : resolved (raw c) = c := by
  cases c with
  | mk aw ap bw bp cw cp l conj full quant over =>
    cases conj <;> cases full <;> rfl

theorem all_valid_represented (c : Cfg) (h : Valid c) :
    SourceAccepted (raw c) ∧ executable (raw c) = .ok c := by
  have hs : SourceAccepted (raw c) := by
    rcases h with ⟨ha, hma, hb, hmb, hpa, hpb, hc⟩
    simp only [SourceAccepted, InputsAccepted, raw]
    refine ⟨by omega, ?_⟩
    rcases hc with hf | hc
    · simp [hf]
    · right; omega
  refine ⟨hs, ?_⟩
  simpa [raw_resolved] using (configuration_coverage (raw c) hs).1

/-- Parameterized witnesses include both conjugation/full-precision choices,
all popup strings, and every nonnegative cast latency. -/
def legalCfg (a b c ap bp cp l : Nat) (conj full : Bool) (quant over : String) : Cfg :=
  ⟨a, ap, b, bp, c, cp, l, conj, full, quant, over⟩

theorem parameterized_legal_witness (a b c ap bp cp l : Nat)
    (conj full : Bool) (quant over : String)
    (ha : 1 ≤ a) (hma : a ≤ 25) (hb : 1 ≤ b) (hmb : b ≤ 18)
    (hc : 1 ≤ c) (hpa : ap ≤ a) (hpb : bp ≤ b) (hpc : cp ≤ c) :
    Valid (legalCfg a b c ap bp cp l conj full quant over) ∧
    executable (raw (legalCfg a b c ap bp cp l conj full quant over)) =
      .ok (legalCfg a b c ap bp cp l conj full quant over) := by
  have hv : Valid (legalCfg a b c ap bp cp l conj full quant over) :=
    ⟨ha, hma, hb, hmb, hpa, hpb, .inr ⟨hc, hpc⟩⟩
  exact ⟨hv, (all_valid_represented _ hv).2⟩

def minimumCfg : Cfg := legalCfg 1 1 1 0 0 0 0 false false "Truncate" "Wrap"

def maximumCfg : Cfg := legalCfg 25 18 44 25 18 44 0 true true "Round  (unbiased: Even Values)" "Flag as error"

theorem default_valid : Valid ({} : Cfg) := by decide

theorem minimum_valid : Valid minimumCfg := by decide

theorem maximum_valid : Valid maximumCfg := by decide

theorem negative_latency_example :
    sourceCheck ({ castLatency := -1 } : Config) = some .negativeLatency ∧
    executable ({ castLatency := -1 } : Config) = .error (.source .negativeLatency) := by
  constructor <;> rfl

theorem disabled_c_accepted_example :
    sourceCheck ({ cWidth := 0, cBP := -1, fullPrecision := "on" } : Config) = none := by decide

/-- Each failure needs every preceding guard to have succeeded. -/
def firstFailure (r : Config) : SourceError → Prop
  | .negativeLatency => (r.castLatency < 0)
  | .aWidthNonpositive => ¬(r.castLatency < 0) ∧ (r.aWidth < 1)
  | .bWidthNonpositive => ¬(r.castLatency < 0) ∧ ¬(r.aWidth < 1) ∧ (r.bWidth < 1)
  | .aWidthTooLarge => ¬(r.castLatency < 0) ∧ ¬(r.aWidth < 1) ∧ ¬(r.bWidth < 1) ∧ (r.aWidth > 25)
  | .bWidthTooLarge => ¬(r.castLatency < 0) ∧ ¬(r.aWidth < 1) ∧ ¬(r.bWidth < 1) ∧ ¬(r.aWidth > 25) ∧ (r.bWidth > 18)
  | .aBPNegative => ¬(r.castLatency < 0) ∧ ¬(r.aWidth < 1) ∧ ¬(r.bWidth < 1) ∧ ¬(r.aWidth > 25) ∧ ¬(r.bWidth > 18) ∧ (r.aBP < 0)
  | .bBPNegative => ¬(r.castLatency < 0) ∧ ¬(r.aWidth < 1) ∧ ¬(r.bWidth < 1) ∧ ¬(r.aWidth > 25) ∧ ¬(r.bWidth > 18) ∧ ¬(r.aBP < 0) ∧ (r.bBP < 0)
  | .aBPTooLarge => ¬(r.castLatency < 0) ∧ ¬(r.aWidth < 1) ∧ ¬(r.bWidth < 1) ∧ ¬(r.aWidth > 25) ∧ ¬(r.bWidth > 18) ∧ ¬(r.aBP < 0) ∧ ¬(r.bBP < 0) ∧ (r.aBP > r.aWidth)
  | .bBPTooLarge => ¬(r.castLatency < 0) ∧ ¬(r.aWidth < 1) ∧ ¬(r.bWidth < 1) ∧ ¬(r.aWidth > 25) ∧ ¬(r.bWidth > 18) ∧ ¬(r.aBP < 0) ∧ ¬(r.bBP < 0) ∧ ¬(r.aBP > r.aWidth) ∧ (r.bBP > r.bWidth)
  | .cWidthNonpositive => InputsAccepted r ∧ r.fullPrecision ≠ "on" ∧ (r.cWidth < 1)
  | .cBPNegative => InputsAccepted r ∧ r.fullPrecision ≠ "on" ∧ ¬(r.cWidth < 1) ∧ (r.cBP < 0)
  | .cBPTooLarge => InputsAccepted r ∧ r.fullPrecision ≠ "on" ∧ ¬(r.cWidth < 1) ∧ ¬(r.cBP < 0) ∧ (r.cBP > r.cWidth)

theorem source_failure_iff (r : Config) (e : SourceError) :
    sourceCheck r = some e ↔ firstFailure r e := by
  have hi := inputs_accepted_iff r
  by_cases h0 : r.castLatency < 0
  · cases e <;> simp [sourceCheck, firstFailure, ← hi, inputCheck, h0]
  by_cases h1 : r.aWidth < 1
  · cases e <;> simp [sourceCheck, firstFailure, ← hi, inputCheck, h0, h1]
  by_cases h2 : r.bWidth < 1
  · cases e <;> simp [sourceCheck, firstFailure, ← hi, inputCheck, h0, h1, h2]
  by_cases h3 : r.aWidth > 25
  · cases e <;> simp [sourceCheck, firstFailure, ← hi, inputCheck, h0, h1, h2, h3]
  by_cases h4 : r.bWidth > 18
  · cases e <;> simp [sourceCheck, firstFailure, ← hi, inputCheck, h0, h1, h2, h3, h4]
  by_cases h5 : r.aBP < 0
  · cases e <;> simp [sourceCheck, firstFailure, ← hi, inputCheck, h0, h1, h2, h3, h4, h5]
  by_cases h6 : r.bBP < 0
  · cases e <;> simp [sourceCheck, firstFailure, ← hi, inputCheck, h0, h1, h2, h3, h4, h5, h6]
  by_cases h7 : r.aBP > r.aWidth
  · cases e <;> simp [sourceCheck, firstFailure, ← hi, inputCheck, h0, h1, h2, h3, h4, h5, h6, h7]
  by_cases h8 : r.bBP > r.bWidth
  · cases e <;> simp [sourceCheck, firstFailure, ← hi, inputCheck, h0, h1, h2, h3, h4, h5, h6, h7, h8]
  by_cases h9 : r.fullPrecision = "on"
  · cases e <;> simp [sourceCheck, firstFailure, ← hi, inputCheck, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  by_cases h10 : r.cWidth < 1
  · cases e <;> simp [sourceCheck, firstFailure, ← hi, inputCheck, customCheck, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  by_cases h11 : r.cBP < 0
  · cases e <;> simp [sourceCheck, firstFailure, ← hi, inputCheck, customCheck, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  by_cases h12 : r.cBP > r.cWidth
  · cases e <;> simp [sourceCheck, firstFailure, ← hi, inputCheck, customCheck, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
  cases e <;> simp [sourceCheck, firstFailure, ← hi, inputCheck, customCheck, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

theorem configuration_partition (r : Config) :
    (∃ e, firstFailure r e ∧ sourceCheck r = some e ∧
      executable r = .error (.source e)) ∨
    (SourceAccepted r ∧ 0 ≤ r.castLatency ∧ executable r = .ok (resolved r) ∧
      Valid (resolved r)) := by
  cases hs : sourceCheck r with
  | some e =>
      exact Or.inl ⟨e, (source_failure_iff r e).mp hs, rfl, by simp [executable, hs]⟩
  | none =>
      have ha := (source_acceptance_iff r).mp hs
      exact Or.inr ⟨ha, ha.1.1, configuration_coverage r ha⟩

end Casper.CmultDsp48e
