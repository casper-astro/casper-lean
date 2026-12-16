import Std

/-!
Resolved integer adapter and generated interface for the exact catalog entry
casper_library_misc/spect_power. Validation follows the parent and child
constructors before port creation, even for an empty interface.
-/
namespace Casper.SpectPower

structure Parameters where
  bitwidth : Int
  addLatency : Int
  multLatency : Int
  mode : String
  nInputs : Int
  deriving DecidableEq, Repr

def maskDefaults : Parameters := ⟨18, 2, 3, "dsp48e", 4⟩

inductive Mode where
  | behavioral
  | dsp48e
  | undriven
  deriving DecidableEq, Repr

def modeOf (s : String) : Mode :=
  if s = "dsp48e" then .dsp48e else if s = "behavioral" then .behavioral else .undriven

inductive ConfigError where
  | nonpositiveWidth
  | dspComponentTooWide
  | negativeMultiplierLatency
  | negativeAdderLatency
  deriving DecidableEq, Repr

structure Config where
  mode : Mode
  lanes : Nat
  width : Nat
  addLatency : Nat
  multLatency : Nat
  syncLatency : Nat
  deriving DecidableEq, Repr

def generatedConfig (p : Parameters) : Config :=
  ⟨modeOf p.mode, p.nInputs.toNat, p.bitwidth.toNat,
    p.addLatency.toNat, p.multLatency.toNat,
    if p.mode = "dsp48e" then 4 else
      if p.mode = "behavioral" then (p.addLatency + p.multLatency).toNat else 0⟩

/-- bitwidth is checked before strcmp. Only behavioral reads the delays. -/
def resolveConfig (p : Parameters) : Except ConfigError Config :=
  if p.bitwidth ≤ 0 then .error .nonpositiveWidth
  else if p.mode = "dsp48e" then
    if 18 < p.bitwidth then .error .dspComponentTooWide
    else .ok (generatedConfig p)
  else if p.mode = "behavioral" then
    if p.addLatency < 0 then .error .negativeAdderLatency
    else if p.multLatency < 0 then .error .negativeMultiplierLatency
    else .ok (generatedConfig p)
  else .ok (generatedConfig p)

def Supported (p : Parameters) : Prop :=
  0 < p.bitwidth ∧ (p.mode = "dsp48e" → p.bitwidth ≤ 18) ∧
    (p.mode = "behavioral" → 0 ≤ p.addLatency ∧ 0 ≤ p.multLatency)

theorem resolveConfig_complete (p : Parameters) :
    resolveConfig p = .ok (generatedConfig p) ↔ Supported p := by
  unfold resolveConfig Supported
  by_cases hd : p.mode = "dsp48e"
  · simp [hd] <;> (repeat' split) <;> simp_all <;> omega
  · by_cases hb : p.mode = "behavioral"
    · simp [hb] <;> (repeat' split) <;> simp_all <;> omega
    · simp [hd, hb]

theorem resolveConfig_success_unique (p : Parameters) (c : Config)
    (h : resolveConfig p = .ok c) : c = generatedConfig p := by
  unfold resolveConfig at h
  (repeat' split at h) <;> cases h <;> rfl

theorem resolveConfig_partition (p : Parameters) :
    (Supported p ∧ resolveConfig p = .ok (generatedConfig p)) ∨
    (¬ Supported p ∧ ∃ e, resolveConfig p = .error e) := by
  cases h : resolveConfig p with
  | ok c =>
    have hc := resolveConfig_success_unique p c h
    subst c
    exact Or.inl ⟨(resolveConfig_complete p).mp h, rfl⟩
  | error e =>
    refine Or.inr ⟨?_, ⟨e, rfl⟩⟩
    intro hs
    have ho := (resolveConfig_complete p).mpr hs
    rw [h] at ho
    contradiction

theorem defaults_resolve : resolveConfig maskDefaults = .ok ⟨.dsp48e, 4, 18, 2, 3, 4⟩ := by
  rfl

theorem unknown_mode_success (p : Parameters) (hd : p.mode ≠ "dsp48e")
    (hb : p.mode ≠ "behavioral") (hw : 0 < p.bitwidth) :
    resolveConfig p = .ok (generatedConfig p) ∧ (generatedConfig p).mode = .undriven ∧
      (generatedConfig p).syncLatency = 0 := by
  simp [resolveConfig, generatedConfig, modeOf, hd, hb, Int.not_le.mpr hw]

theorem nonpositive_lanes_empty (p : Parameters) (hn : p.nInputs ≤ 0) :
    (generatedConfig p).lanes = 0 := by
  simp only [generatedConfig]
  omega

theorem successful_behavioral_alignment (p : Parameters)
    (hm : p.mode = "behavioral")
    (hs : Supported p) :
    (generatedConfig p).syncLatency =
      (generatedConfig p).addLatency + (generatedConfig p).multLatency := by
  have h := hs.2.2 hm
  simp only [generatedConfig, hm, String.reduceEq, ↓reduceIte]
  omega

theorem width_checked_first (p : Parameters) (hw : p.bitwidth ≤ 0) :
    resolveConfig p = .error .nonpositiveWidth := by simp [resolveConfig, hw]

theorem dsp_width_guard (w a m n : Int) :
    resolveConfig ⟨w, a, m, "dsp48e", n⟩ = .error .dspComponentTooWide ↔ 18 < w := by
  simp [resolveConfig] <;> (repeat' split) <;> simp <;> omega

theorem behavioral_validation (w a m n : Int) (hw : 0 < w) :
    resolveConfig ⟨w, a, m, "behavioral", n⟩ =
      if a < 0 then .error .negativeAdderLatency
      else if m < 0 then .error .negativeMultiplierLatency
      else .ok ⟨.behavioral, n.toNat, w.toNat, a.toNat, m.toNat, (a + m).toNat⟩ := by
  simp [resolveConfig, generatedConfig, modeOf, Int.not_le.mpr hw]

theorem dsp_ignores_latencies (w a m n : Int) (hw : 0 < w) (hu : w ≤ 18) :
    resolveConfig ⟨w, a, m, "dsp48e", n⟩ =
      .ok ⟨.dsp48e, n.toNat, w.toNat, a.toNat, m.toNat, 4⟩ := by
  simp [resolveConfig, generatedConfig, modeOf, Int.not_le.mpr hw, Int.not_lt.mpr hu]

theorem positive_behavioral_rejects_negative_child_latency :
    resolveConfig ⟨18, -3, 5, "behavioral", 1⟩ = .error .negativeAdderLatency := by rfl

theorem adapter_validation_priority :
    resolveConfig ⟨0, -1, -2, "behavioral", 1⟩ = .error .nonpositiveWidth ∧
    resolveConfig ⟨1, -1, -2, "behavioral", 1⟩ = .error .negativeAdderLatency ∧
    resolveConfig ⟨1, -3, 5, "behavioral", 0⟩ = .error .negativeAdderLatency :=
  ⟨rfl, rfl, rfl⟩

inductive ChildKind where
  | behavioral
  | dsp48e
  deriving DecidableEq, Repr

structure Child where
  kind : ChildKind
  width : Nat
  multDelay : Nat
  addDelay : Nat
  deriving DecidableEq, Repr

def laneChild (c : Config) : Option Child :=
  match c.mode with
  | .behavioral => some ⟨.behavioral, c.width, c.multLatency, c.addLatency⟩
  | .dsp48e => some ⟨.dsp48e, c.width, 3, 1⟩
  | .undriven => none

def inputPorts (c : Config) : List String :=
  "sync_in" :: (List.range c.lanes).map (fun k => "din_" ++ toString k)

def outputPorts (c : Config) : List String :=
  "sync_out" :: (List.range c.lanes).map (fun k => "dout_" ++ toString k)

def childNames (c : Config) : List String :=
  match c.mode with
  | .undriven => []
  | _ => (List.range c.lanes).map (fun k => "power" ++ toString (k + 1))

theorem public_interface_size (c : Config) :
    (inputPorts c).length = c.lanes + 1 ∧ (outputPorts c).length = c.lanes + 1 := by
  simp [inputPorts, outputPorts]

theorem lane_driver_exact (c : Config) :
    (c.mode = .behavioral → laneChild c = some ⟨.behavioral, c.width, c.multLatency, c.addLatency⟩) ∧
    (c.mode = .dsp48e → laneChild c = some ⟨.dsp48e, c.width, 3, 1⟩) ∧
    (c.mode = .undriven → laneChild c = none) := by
  simp_all [laneChild]

theorem child_count (c : Config) :
    (childNames c).length = if c.mode = .undriven then 0 else c.lanes := by
  cases h : c.mode <;> simp [childNames, h]

theorem parameterized_dsp_supported (w n : Nat) (hw : 0 < w) (hu : w ≤ 18)
    (a m : Int) : Supported ⟨w, a, m, "dsp48e", n⟩ := by
  simp [Supported, hw]; omega

theorem parameterized_behavioral_supported (w n a m : Nat) (hw : 0 < w) :
    Supported ⟨w, a, m, "behavioral", n⟩ := by
  simp [Supported, hw]

end Casper.SpectPower
