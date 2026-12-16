import CasperLean.Blocks.Dsp48eBramVaccBasic

/-! Exhaustiveness of the resolved integer configuration family. Raw MATLAB
evaluation, nonscalar/nonintegral/NaN values, and invalid popup
strings remain the documented external boundary; they are not silently clamped.
-/
namespace Casper.Dsp48eBramVacc

/-- Independent ordered specification of every numerical initializer result. -/
def InitResultSpec (r : RawConfig) : Option InitError → Prop
  | some .vectorTooShort => r.vecLen < 6
  | some .negativeBinaryPoint => 6 ≤ r.vecLen ∧ r.binaryPoint < 0
  | some .binaryPointExceedsWidth =>
      6 ≤ r.vecLen ∧ 0 ≤ r.binaryPoint ∧ r.outputWidth < r.binaryPoint
  | some .nonpositiveWidth =>
      6 ≤ r.vecLen ∧ 0 ≤ r.binaryPoint ∧ r.binaryPoint ≤ r.outputWidth ∧ r.outputWidth < 1
  | some .widthExceeds32 =>
      6 ≤ r.vecLen ∧ 0 ≤ r.binaryPoint ∧ r.binaryPoint ≤ r.outputWidth ∧
        1 ≤ r.outputWidth ∧ 32 < r.outputWidth
  | none =>
      6 ≤ r.vecLen ∧ 0 ≤ r.binaryPoint ∧ r.binaryPoint ≤ r.outputWidth ∧
        1 ≤ r.outputWidth ∧ r.outputWidth ≤ 32

theorem validation_result_sound (r : RawConfig) : InitResultSpec r (validate r) := by
  unfold validate
  split <;> rename_i hL
  · exact hL
  · split <;> rename_i hb
    · simp only [InitResultSpec]
      omega
    · split <;> rename_i hbw
      · simp only [InitResultSpec]
        omega
      · split <;> rename_i hn
        · simp only [InitResultSpec]
          omega
        · split <;> rename_i hn32
          · simp only [InitResultSpec]
            omega
          · simp only [InitResultSpec]
            omega

/-- Every rejection and success is characterized, including masking by an earlier
check. This quantifies negative integers, not just natural parameter sizes. -/
theorem validation_result_complete (r : RawConfig) (result : Option InitError) :
    validate r = result ↔ InitResultSpec r result := by
  constructor
  · intro h
    rw [← h]
    exact validation_result_sound r
  · cases result with
    | none => exact (validation_coverage r).2
    | some error =>
      cases error with
      | vectorTooShort =>
        intro h
        simp only [InitResultSpec] at h
        simp [validate, h]
      | negativeBinaryPoint =>
        rintro ⟨hL, hb⟩
        have hL' : ¬ r.vecLen < 6 := by omega
        simp [validate, hL', hb]
      | binaryPointExceedsWidth =>
        rintro ⟨hL, hb, hbw⟩
        have hL' : ¬ r.vecLen < 6 := by omega
        have hb' : ¬ r.binaryPoint < 0 := by omega
        simp [validate, hL', hb', hbw]
      | nonpositiveWidth =>
        rintro ⟨hL, hb, hbw, hn⟩
        have hL' : ¬ r.vecLen < 6 := by omega
        have hb' : ¬ r.binaryPoint < 0 := by omega
        have hbw' : ¬ r.binaryPoint > r.outputWidth := by omega
        simp [validate, hL', hb', hbw', hn]
      | widthExceeds32 =>
        rintro ⟨hL, hb, hbw, hn, hn32⟩
        have hL' : ¬ r.vecLen < 6 := by omega
        have hb' : ¬ r.binaryPoint < 0 := by omega
        have hbw' : ¬ r.binaryPoint > r.outputWidth := by omega
        have hn' : ¬ r.outputWidth < 1 := by omega
        simp [validate, hL', hb', hbw', hn', hn32]

/-- Construct a supported natural-sized circuit from any successful resolved
integer initializer. The proof arguments establish lossless conversion. -/
def resolveConfig (r : RawConfig) (h : validate r = none) : Config :=
  let hg := (validation_coverage r).1 h
  { length := r.vecLen.toNat
    width := r.outputWidth.toNat
    binaryPoint := r.binaryPoint.toNat
    arithmetic := r.arithmetic
    length_ge := by omega
    width_pos := by omega
    width_le := by omega
    point_le := by omega }

theorem resolveConfig_exact (r : RawConfig) (h : validate r = none) :
    (resolveConfig r h).raw = r := by
  rcases r with ⟨L, a, b, n⟩
  have hg : 6 ≤ L ∧ 0 ≤ b ∧ b ≤ n ∧ 1 ≤ n ∧ n ≤ 32 :=
    (validation_coverage (RawConfig.mk L a b n)).1 h
  have hL : (L.toNat : Int) = L := by omega
  have hb : (b.toNat : Int) = b := by omega
  have hn : (n.toNat : Int) = n := by omega
  change RawConfig.mk (L.toNat : Int) a (b.toNat : Int) (n.toNat : Int) =
    RawConfig.mk L a b n
  rw [hL, hb, hn]

/-- No successful resolved integer instance is omitted by the Config type, and
every represented instance passes exactly the source's numeric validation. -/
theorem configuration_family_complete (r : RawConfig) :
    validate r = none ↔ ∃ c : Config, c.raw = r := by
  constructor
  · intro h
    exact ⟨resolveConfig r h, resolveConfig_exact r h⟩
  · rintro ⟨c, hc⟩
    rw [← hc]
    exact supported_configuration c

/-- A constructive witness for every positive-width legal parameter combination,
for either public arithmetic type and with no upper bound on vector length. -/
theorem configuration_witness (L n b : Nat) (a : Arithmetic)
    (hL : 6 ≤ L) (hn : 1 ≤ n) (hn32 : n ≤ 32) (hb : b ≤ n) :
    ∃ c : Config, c.length = L ∧ c.width = n ∧ c.binaryPoint = b ∧
      c.arithmetic = a ∧ validate c.raw = none ∧ 2 ≤ c.ramPeriod := by
  let c : Config := ⟨L, n, b, a, hL, hn, hn32, hb⟩
  exact ⟨c, rfl, rfl, rfl, rfl, supported_configuration c, ram_period_positive c⟩

def oneBitBoundaryConfig (a : Arithmetic) : Config :=
  ⟨6, 1, 1, a, by decide, by decide, by decide, by decide⟩

def thirtyTwoBitBoundaryConfig (a : Arithmetic) : Config :=
  ⟨6, 32, 32, a, by decide, by decide, by decide, by decide⟩

/-- The smallest permitted output width retains its sign bit. At the maximum
binary point it decodes as numerator plus or minus one over denominator 2. -/
theorem one_bit_signed_unsigned_witness :
    (decode (oneBitBoundaryConfig .unsigned) 1).bits = 1 ∧
    (decode (oneBitBoundaryConfig .unsigned) 1).numerator = 1 ∧
    (decode (oneBitBoundaryConfig .signed) 1).bits = 1 ∧
    (decode (oneBitBoundaryConfig .signed) 1).numerator = -1 ∧
    (decode (oneBitBoundaryConfig .signed) 1).denominator = 2 ∧
    validate (oneBitBoundaryConfig .signed).raw = none ∧
    validate (oneBitBoundaryConfig .unsigned).raw = none := by
  decide

/-- Width 32 is included in both arithmetic modes, including its sign boundary
and the extreme binary-point value b=32. No saturation is introduced. -/
theorem thirty_two_bit_signed_unsigned_witness :
    (decode (thirtyTwoBitBoundaryConfig .unsigned) (2 ^ 32 - 1)).numerator = 4294967295 ∧
    (decode (thirtyTwoBitBoundaryConfig .signed) (2 ^ 32 - 1)).numerator = -1 ∧
    (decode (thirtyTwoBitBoundaryConfig .signed) (2 ^ 31)).numerator = -2147483648 ∧
    (decode (thirtyTwoBitBoundaryConfig .unsigned) (2 ^ 32)).bits = 0 ∧
    (decode (thirtyTwoBitBoundaryConfig .signed) (2 ^ 32)).bits = 0 ∧
    (decode (thirtyTwoBitBoundaryConfig .signed) 0).denominator = 4294967296 ∧
    validate (thirtyTwoBitBoundaryConfig .signed).raw = none ∧
    validate (thirtyTwoBitBoundaryConfig .unsigned).raw = none := by
  decide

/-- Negative inherited input numerators remain representable through signed48
Convert. This would fail if ingress silently replaced signed inputs by Nat. -/
theorem negative_ingress_witness :
    ingress (-1) = 281474976710655 ∧
    ingress (-(2 ^ 47 : Int)) = 140737488355328 ∧
    ingress (-1) = ingress (281474976710655 : Int) := by
  decide

end Casper.Dsp48eBramVacc
