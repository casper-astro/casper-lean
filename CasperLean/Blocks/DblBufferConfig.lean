import CasperLean.Mathlib

/-!
# Resolved configuration adapter for `dbl_buffer`

The pinned block has no MATLAB initializer and no family validation callback.
This total adapter records the intended resolved Block RAM domain. Its two
diagnostics and their order belong to the Lean adapter, not to MATLAB or Xilinx
validation. Raw MATLAB expressions and vendor resource limits are not evaluated.
-/

namespace Casper.DblBuffer

/-- The two mask fields retain integers until validation, including negatives. -/
structure RawConfig where
  depth : Int
  cspLatency : Int
  deriving DecidableEq, Repr

/-- The library mask defaults; there are no initializer fallback defaults. -/
def maskDefaults : RawConfig := ⟨32, 2⟩

inductive ConfigError where
  | nonpositiveDepth
  | nonpositiveLatency
  deriving DecidableEq, Repr

/-- Positive depth and positive latency for the source's Block RAM selection. -/
structure Config where
  depth : Nat
  cspLatency : Nat
  depth_positive : 0 < depth
  latency_positive : 0 < cspLatency
  deriving DecidableEq, Repr

def resolvedConfig (p : RawConfig) (hd : 0 < p.depth) (hl : 0 < p.cspLatency) : Config :=
  { depth := p.depth.toNat
    cspLatency := p.cspLatency.toNat
    depth_positive := by omega
    latency_positive := by omega }

/-- Depth is checked first, then latency. This is the adapter's explicit order. -/
def resolveConfig (p : RawConfig) : Except ConfigError Config :=
  if hd : 0 < p.depth then
    if hl : 0 < p.cspLatency then
      .ok (resolvedConfig p hd hl)
    else .error .nonpositiveLatency
  else .error .nonpositiveDepth

theorem resolveConfig_positive (p : RawConfig) (hd : 0 < p.depth)
    (hl : 0 < p.cspLatency) :
    resolveConfig p = .ok (resolvedConfig p hd hl) := by
  simp [resolveConfig, hd, hl]

theorem resolveConfig_nonpositive_depth (p : RawConfig) (hd : p.depth ≤ 0) :
    resolveConfig p = .error .nonpositiveDepth := by
  simp [resolveConfig, not_lt.mpr hd]

theorem resolveConfig_nonpositive_latency (p : RawConfig) (hd : 0 < p.depth)
    (hl : p.cspLatency ≤ 0) :
    resolveConfig p = .error .nonpositiveLatency := by
  simp [resolveConfig, hd, not_lt.mpr hl]

/-- Exhaustive integer partition: invalid depth, invalid latency, or success. -/
theorem resolveConfig_partition (p : RawConfig) :
    (p.depth ≤ 0 ∧ resolveConfig p = .error .nonpositiveDepth) ∨
    (0 < p.depth ∧ p.cspLatency ≤ 0 ∧
      resolveConfig p = .error .nonpositiveLatency) ∨
    (∃ hd : 0 < p.depth, ∃ hl : 0 < p.cspLatency,
      resolveConfig p = .ok (resolvedConfig p hd hl)) := by
  by_cases hd : 0 < p.depth
  · by_cases hl : 0 < p.cspLatency
    · exact Or.inr (Or.inr ⟨hd, hl, resolveConfig_positive p hd hl⟩)
    · exact Or.inr (Or.inl ⟨hd, le_of_not_gt hl,
        resolveConfig_nonpositive_latency p hd (le_of_not_gt hl)⟩)
  · exact Or.inl ⟨le_of_not_gt hd,
      resolveConfig_nonpositive_depth p (le_of_not_gt hd)⟩

theorem resolveConfig_success_iff (p : RawConfig) :
    (∃ c, resolveConfig p = .ok c) ↔ 0 < p.depth ∧ 0 < p.cspLatency := by
  by_cases hd : 0 < p.depth <;> by_cases hl : 0 < p.cspLatency <;>
    simp [resolveConfig, hd, hl]

theorem resolveConfig_depth_error_iff (p : RawConfig) :
    resolveConfig p = .error .nonpositiveDepth ↔ p.depth ≤ 0 := by
  by_cases hd : 0 < p.depth <;> by_cases hl : 0 < p.cspLatency <;>
    simp [resolveConfig, hd, hl] <;> omega

theorem resolveConfig_latency_error_iff (p : RawConfig) :
    resolveConfig p = .error .nonpositiveLatency ↔
      0 < p.depth ∧ p.cspLatency ≤ 0 := by
  by_cases hd : 0 < p.depth <;> by_cases hl : 0 < p.cspLatency <;>
    simp [resolveConfig, hd, hl] <;> omega

/-- No truncation of an invalid signed parameter into a successful natural. -/
theorem resolveConfig_exact_parameters (p : RawConfig) (c : Config)
    (h : resolveConfig p = .ok c) :
    (c.depth : Int) = p.depth ∧ (c.cspLatency : Int) = p.cspLatency := by
  have valid := (resolveConfig_success_iff p).mp ⟨c, h⟩
  have hc : resolvedConfig p valid.1 valid.2 = c := by
    have hp := resolveConfig_positive p valid.1 valid.2
    rw [hp] at h
    exact Except.ok.inj h
  rw [← hc]
  simp only [resolvedConfig]
  constructor <;> omega

def Config.toRaw (c : Config) : RawConfig := ⟨c.depth, c.cspLatency⟩

/-- Every positive configuration is represented; there is no finite upper bound. -/
theorem resolveConfig_roundtrip (c : Config) :
    resolveConfig c.toRaw = .ok c := by
  rcases c with ⟨d, l, hd, hl⟩
  have hd' : (0 : Int) < d := by omega
  have hl' : (0 : Int) < l := by omega
  change resolveConfig ⟨(d : Int), (l : Int)⟩ = .ok ⟨d, l, hd, hl⟩
  exact resolveConfig_positive _ hd' hl'

def defaultConfig : Config := ⟨32, 2, by decide, by decide⟩

theorem resolveConfig_defaults : resolveConfig maskDefaults = .ok defaultConfig := by
  decide

def minimumConfig : Config := ⟨1, 1, by decide, by decide⟩

theorem resolveConfig_minimum : resolveConfig ⟨1, 1⟩ = .ok minimumConfig := by
  decide

/-- Parameterized witnesses for every positive depth and positive latency. -/
def positiveConfig (d l : Nat) : Config := ⟨d + 1, l + 1, by omega, by omega⟩

theorem resolveConfig_positive_witness (d l : Nat) :
    resolveConfig ⟨(d + 1 : Nat), (l + 1 : Nat)⟩ = .ok (positiveConfig d l) := by
  exact resolveConfig_roundtrip (positiveConfig d l)

theorem resolveConfig_zero_depth (latency : Int) :
    resolveConfig ⟨0, latency⟩ = .error .nonpositiveDepth := by
  exact resolveConfig_nonpositive_depth _ (by change (0 : Int) ≤ 0; omega)

theorem resolveConfig_negative_depth (d : Nat) (latency : Int) :
    resolveConfig ⟨-((d + 1 : Nat) : Int), latency⟩ = .error .nonpositiveDepth := by
  apply resolveConfig_nonpositive_depth
  simp only
  omega

theorem resolveConfig_zero_latency (depth : Int) (hd : 0 < depth) :
    resolveConfig ⟨depth, 0⟩ = .error .nonpositiveLatency := by
  exact resolveConfig_nonpositive_latency _ hd (by change (0 : Int) ≤ 0; omega)

theorem resolveConfig_negative_latency (depth : Int) (l : Nat) (hd : 0 < depth) :
    resolveConfig ⟨depth, -((l + 1 : Nat) : Int)⟩ = .error .nonpositiveLatency := by
  apply resolveConfig_nonpositive_latency _ hd
  simp only
  omega

/-- Simultaneously invalid fields expose the adapter's depth-first priority. -/
theorem resolveConfig_both_invalid (depth latency : Int) (hd : depth ≤ 0)
    (_hl : latency ≤ 0) :
    resolveConfig ⟨depth, latency⟩ = .error .nonpositiveDepth :=
  resolveConfig_nonpositive_depth _ hd

end Casper.DblBuffer
