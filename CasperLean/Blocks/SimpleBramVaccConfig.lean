import Init
import Init.Data.Nat.Log2
import Lean.Elab.Tactic.Omega

/-! Integer projection of the SID 999 initializer after scalar validation and
conversion to double. The callback model also handles failed conversions and
graph dispatch. Runtime parameters carry the successful guard invariants. -/

namespace Casper.SimpleBramVacc

inductive ArithmeticMode where
  | signed
  | unsigned
  deriving DecidableEq, Repr

/-- The four resolved, scalar mask arguments. Integers preserve negative and
zero inputs so the rejection partition does not erase them. -/
structure RawConfig where
  vecLen : Int
  nBits : Int
  binPt : Int
  arithmetic : ArithmeticMode
  deriving DecidableEq, Repr

def maskDefaults : RawConfig := ⟨8, 32, 0, .signed⟩

def initializerFallbackDefaults : List (String × Int) := []

structure Config where
  memorySize : Nat
  ringMinimum : 2 ≤ memorySize
  width : Nat
  widthPositive : 0 < width
  binaryPoint : Int
  arithmetic : ArithmeticMode
  widthLimit : width ≤ 4096
  binaryRange : 0 ≤ binaryPoint ∧ binaryPoint ≤ width

theorem Config.memoryPositive (c : Config) : 0 < c.memorySize :=
  Nat.lt_of_lt_of_le (by decide) c.ringMinimum

def Config.length (c : Config) : Nat := c.memorySize + 4

def Config.raw (c : Config) : RawConfig :=
  ⟨c.length, c.width, c.binaryPoint, c.arithmetic⟩

inductive ResolutionError where
  | vecLen | nBits | binPt | vaccVectorLength
  deriving DecidableEq, Repr

/-- Guard order for the recognized, complete simple graph. -/
def resolve (r : RawConfig) : Except ResolutionError Config :=
  if r.vecLen ≤ 0 then .error .vecLen
  else if hw : r.nBits ≤ 0 ∨ 4096 < r.nBits then .error .nBits
  else if hb : r.binPt < 0 ∨ r.nBits < r.binPt then .error .binPt
  else if hl : r.vecLen < 6 then .error .vaccVectorLength
  else .ok ⟨(r.vecLen - 4).toNat, by omega, r.nBits.toNat, by omega,
    r.binPt, r.arithmetic, by omega, by omega⟩

theorem length_ge_six (c : Config) : 6 ≤ c.length := Nat.add_le_add_right c.ringMinimum 4

theorem length_positive (c : Config) : 0 < c.length :=
  Nat.lt_of_lt_of_le (by decide) (length_ge_six c)

/-- On positive L this is the unique bit count satisfying the source's
`ceil(log2(L+1))` capacity interval. -/
def counterWidth (L : Nat) : Nat := Nat.log2 L + 1

theorem log2_upper_capacity (n : Nat) : n < 2 ^ (Nat.log2 n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [Nat.log2_def]
    split
    · rename_i hn
      have hh := ih (n / 2) (Nat.log2_terminates n hn)
      rw [Nat.pow_succ]
      omega
    · rename_i hn
      simp only [Nat.zero_add, Nat.pow_one]
      omega

theorem log2_lower_capacity (n : Nat) (hn : 0 < n) : 2 ^ Nat.log2 n ≤ n := by
  revert hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    rw [Nat.log2_def]
    split
    · rename_i hn2
      have hh := ih (n / 2) (Nat.log2_terminates n hn2) (by omega)
      rw [Nat.pow_succ]
      omega
    · simp only [Nat.pow_zero]
      omega

/-- Exact positive bit-width interval of the source counter. In particular,
every reachable count through L is representable without modular overflow. -/
theorem counter_width_capacity (L : Nat) (hL : 0 < L) :
    0 < counterWidth L ∧ 2 ^ (counterWidth L - 1) < L + 1 ∧
      L + 1 ≤ 2 ^ counterWidth L := by
  have hu := log2_upper_capacity L
  have hl := log2_lower_capacity L hL
  simp only [counterWidth, Nat.add_sub_cancel] at *
  constructor
  · omega
  exact ⟨by omega, by omega⟩

/-- Full first-error and success specification. Width and point errors
precede the graph-specific minimum even for a positive, short vector. -/
theorem complete_configuration_partition (r : RawConfig) :
    (resolve r = .error .vecLen ↔ r.vecLen ≤ 0) ∧
    (resolve r = .error .nBits ↔ 0 < r.vecLen ∧ (r.nBits < 1 ∨ r.nBits > 4096)) ∧
    (resolve r = .error .binPt ↔ 0 < r.vecLen ∧ 1 ≤ r.nBits ∧ r.nBits ≤ 4096 ∧
      (r.binPt < 0 ∨ r.binPt > r.nBits)) ∧
    (resolve r = .error .vaccVectorLength ↔ 1 ≤ r.vecLen ∧ r.vecLen ≤ 5 ∧
      1 ≤ r.nBits ∧ r.nBits ≤ 4096 ∧ 0 ≤ r.binPt ∧ r.binPt ≤ r.nBits) ∧
    ((∃ c, resolve r = .ok c) ↔ 6 ≤ r.vecLen ∧ 1 ≤ r.nBits ∧ r.nBits ≤ 4096 ∧
      0 ≤ r.binPt ∧ r.binPt ≤ r.nBits) := by
  unfold resolve
  split <;> (try split) <;> (try split) <;> (try split)
  all_goals simp <;> omega

theorem resolve_success_exact (r : RawConfig) :
    (∃ c, resolve r = .ok c) ↔ 6 ≤ r.vecLen ∧ 1 ≤ r.nBits ∧ r.nBits ≤ 4096 ∧
      0 ≤ r.binPt ∧ r.binPt ≤ r.nBits :=
  (complete_configuration_partition r).2.2.2.2

theorem resolved_parameters (r : RawConfig) (c : Config)
    (h : resolve r = .ok c) : c.raw = r := by
  unfold resolve at h
  repeat split at h <;> try contradiction
  cases h
  cases r
  simp only [Config.raw, Config.length, RawConfig.mk.injEq]
  simp_all <;> omega


theorem resolve_roundtrip (c : Config) : resolve c.raw = .ok c := by
  cases c with
  | mk n hn w hw b a lim hb =>
    unfold Config.raw resolve
    simp only [Config.length, show ¬ ((n + 4 : Nat) : Int) ≤ 0 by omega, ↓reduceIte,
      show ¬ ((w : Int) ≤ 0 ∨ 4096 < (w : Int)) by omega, ↓reduceDIte,
      show ¬ (b < 0 ∨ (w : Int) < b) by omega,
      show ¬ ((n + 4 : Nat) : Int) < 6 by omega]
    simp

theorem simple_ring_contract (r : RawConfig) (c : Config) (h : resolve r = .ok c) :
    6 ≤ r.vecLen ∧ 1 ≤ r.nBits ∧ r.nBits ≤ 4096 ∧ 0 ≤ r.binPt ∧ r.binPt ≤ r.nBits ∧
    c.length = r.vecLen ∧ (c.memorySize : Int) = r.vecLen - 4 ∧
    1 ≤ (c.memorySize : Int) - 1 ∧ c.width = r.nBits ∧
    c.binaryPoint = r.binPt ∧ c.arithmetic = r.arithmetic := by
  rw [← resolved_parameters r c h]
  have := c.ringMinimum
  have := c.widthPositive
  have := c.widthLimit
  have := c.binaryRange
  simp only [Config.raw, Config.length]
  refine ⟨?_, ?_, ?_, ?_, ?_, trivial, ?_, ?_, trivial, trivial, trivial⟩ <;> omega

theorem length_five_rejected (w b : Int) (a : ArithmeticMode)
    (hw : 1 ≤ w ∧ w ≤ 4096) (hb : 0 ≤ b ∧ b ≤ w) :
    resolve ⟨5, w, b, a⟩ = .error .vaccVectorLength :=
  (complete_configuration_partition _).2.2.2.1.mpr
    ⟨by simp, by simp, hw.1, hw.2, hb⟩

theorem default_configuration :
    maskDefaults = ⟨8, 32, 0, .signed⟩ ∧ initializerFallbackDefaults = [] ∧
    resolve maskDefaults = .ok ⟨4, by decide, 32, by decide, 0, .signed, by decide, by decide⟩ :=
  ⟨rfl, rfl, rfl⟩

end Casper.SimpleBramVacc
