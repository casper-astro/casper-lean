/- CASPER-051 at ae0a1f9e. The optimized leaf is unchanged. Its caller now
   folds the enabled pipelines into conv_latency. The reference below counts
   stages of the general singleton independently of that parameter binding. -/
import CasperLean.Blocks.TwiddleCoeffZeroNumeric

namespace Casper.Blocks.TwiddleCoeffZero
open Casper.HW Casper.HW.Netlist

theorem generated_topology (p : NumericConfig) (g : Netlist Node)
    (hg : generateNumeric p = .ok g) :
    if p.nInputs = 0 then g.blocks = [] ∧ g.wires = []
    else Topology g p.delay p.asyncOn := by
  rw [numeric_generation_partition] at hg
  split_ifs at hg <;> cases hg
  · simp_all [empty]
  · simp_all [drawing_topology]

/-- Scalar text representations are distinct in a saved key. A one-element
    cell of character vectors has a scalar strcmp result. -/
inductive Setting
  | chars (s : String) | string (s : String) | cell (s : String)
  | number (n : ℚ) | logical (b : Bool)
  deriving DecidableEq

def Setting.matches (x : Setting) (s : String) : Bool :=
  match x with
  | .chars v | .string v | .cell v => v == s
  | _ => false

theorem scalar_strcmp (x : Setting) (s : String) :
    x.matches s = true ↔ x = .chars s ∨ x = .string s ∨ x = .cell s := by
  cases x <;> simp [Setting.matches]

/-- fft_float_format uses a different classifier, with an explicit class guard. -/
def Setting.floatMode : Setting → Bool
  | .number n => n == 1
  | .logical b => b
  | .chars s | .string s => s.toLower == "on"
  | .cell _ => false

/-- Resolved butterfly parameters for Coeffs = [0]. Numeric fields here denote
    widened cycle counts. No positivity assumption on either pipeline setting. -/
structure Singleton where
  lanes : Nat := 1
  fftSize : Nat := 6
  biplex : Setting := .chars "off"
  floatSetting : Setting := .logical false
  useHDL : Setting := .chars "off"
  embedded : Setting := .chars "off"
  dspAdders : Setting := .chars "off"
  async : Setting := .chars "off"
  mult : ℚ := 2
  add : ℚ := 1
  conv : ℚ := 1
  bram : ℚ := 2
  addPipe : ℚ := 0
  multPipe : ℚ := 0
  deriving DecidableEq

inductive ZeroRoute | storage | passThrough | coeffZero
  deriving DecidableEq

def Singleton.route (p : Singleton) : ZeroRoute :=
  if p.lanes = 0 ∨ p.fftSize = 0 then .storage
  else if p.biplex.matches "on" then .passThrough else .coeffZero

theorem zero_dispatch (p : Singleton) :
    p.route = .coeffZero ↔ p.lanes ≠ 0 ∧ p.fftSize ≠ 0 ∧ p.biplex.matches "on" = false := by
  unfold Singleton.route
  split_ifs <;> simp_all
  tauto

def Singleton.adjustedConv (p : Singleton) : ℚ :=
  let fp := p.floatSetting.floatMode
  let embedded := p.useHDL.matches "off" && p.embedded.matches "on"
  let base := if fp then (Nat.clog 2 p.lanes : ℚ) else p.conv
  let post := base + max 0 p.addPipe
  if fp || embedded then post + max 0 p.multPipe else post

def Singleton.child (p : Singleton) : NumericConfig where
  nInputs := p.lanes
  addLatency := if p.dspAdders.matches "on" && p.add != 2 then 2 else p.add
  multLatency := p.mult
  bramLatency := p.bram
  convLatency := p.adjustedConv
  async := if p.async.matches "on" then "on" else "off"

/-- Independent stage count from coeff_gen_timing (zero for one coefficient)
    and twiddle_general. In fixed mode the fanout register precedes bus_mult,
    and bus_convert follows the parallel product and misc pipelines. -/
def Singleton.generalCycles (p : Singleton) : ℚ :=
  let fan := if p.floatSetting.floatMode then (Nat.clog 2 p.lanes : ℚ) + 1 else 1
  let cmult := if p.floatSetting.floatMode then true
               else if p.useHDL.matches "off" then p.embedded.matches "on" else false
  let internal := if p.multPipe > 0 ∧ cmult = true then p.multPipe else 0
  let adder := if p.dspAdders.matches "on" then 2 else p.add
  let pipeline := if p.addPipe > 0 then p.addPipe else 0
  let convert := if p.floatSetting.floatMode then 0 else p.conv
  0 + fan + p.mult + adder + internal + pipeline + convert

theorem singleton_bindings (p : Singleton) :
    p.child.nInputs = p.lanes ∧ p.child.multLatency = p.mult ∧
    p.child.bramLatency = p.bram ∧ p.child.asyncOn = p.async.matches "on" ∧
    p.child.addLatency = (if p.dspAdders.matches "on" then 2 else p.add) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · cases h : p.async.matches "on" <;> simp [Singleton.child, NumericConfig.asyncOn, h]
  · by_cases h : p.add = 2 <;> simp [Singleton.child, h]

theorem singleton_latency_alignment (p : Singleton) : p.child.latency = p.generalCycles := by
  rw [NumericConfig.latency, (singleton_bindings p).2.2.2.2]
  have hp (x : ℚ) : (if 0 < x then x else 0) = max 0 x := by
    split
    · exact (max_eq_right (le_of_lt ‹0 < x›)).symm
    · exact (max_eq_left (le_of_not_gt ‹¬0 < x›)).symm
  have hm (b : Bool) : (if p.multPipe > 0 ∧ b = true then p.multPipe else 0) =
      (if b then max 0 p.multPipe else 0) := by
    cases b <;> simp [hp]
  simp only [Singleton.generalCycles, Singleton.child, Singleton.adjustedConv, hm, hp, gt_iff_lt]
  cases p.floatSetting.floatMode <;> cases p.useHDL.matches "off" <;>
    cases p.embedded.matches "on" <;> simp <;> ring

/-- The general count alone classifies all selected calls, including rejection. -/
theorem singleton_partition (p : Singleton) (h : p.route = .coeffZero) :
    generateNumeric p.child =
      if p.generalCycles < 0 then .error negativeLatencyError
      else if p.generalCycles.den ≠ 1 then .error nonintegerLatencyError
      else .ok (drawing p.generalCycles.num.toNat (p.async.matches "on")) := by
  have hn := (zero_dispatch p).mp h
  simp [numeric_generation_partition, NumericConfig.delay, singleton_latency_alignment,
    (singleton_bindings p).1, (singleton_bindings p).2.2.2.1, hn.1]

/-- All legal natural cycle counts. Includes zero, arbitrary signed pipeline
    settings, both numeric modes, all multiplier choices and all optional histories. -/
theorem singleton_contract (p : Singleton) (h : p.route = .coeffZero) (L : Nat)
    (hl : p.generalCycles = L) (ins : Streams) (T : Nat) :
    generateNumeric p.child = .ok (drawing L (p.async.matches "on")) ∧
    Topology (drawing L (p.async.matches "on")) L (p.async.matches "on") ∧
    executeNumeric p.child ins T = .ok (spec L (p.async.matches "on") ins T) := by
  have hg : generateNumeric p.child = .ok (drawing L (p.async.matches "on")) := by
    simp [singleton_partition p h, hl]
  exact ⟨hg, drawing_topology _ _, by simp [executeNumeric, hg, Except.map, drawing_run_spec]⟩

theorem singleton_delivery (p : Singleton) (h : p.route = .coeffZero) (L : Nat)
    (hl : p.generalCycles = L) (ins : Streams) (T k s : Nat) (v now : TV)
    (hk : k < portCount (p.async.matches "on")) (ht : s + L ≤ T)
    (hs : sample ins k s = some v) (hn : sample ins k (s + L) = some now) :
    (executeNumeric p.child ins T).map (fun outs => sample outs k (s + L)) =
      .ok (some ⟨⟨v.ty.w, v.ty.arith, v.ty.bp, v.ty.bool⟩, v.bits⟩) := by
  rw [executeNumeric, (singleton_contract p h L hl ins T).1]
  exact congrArg Except.ok (delivery L _ ins T k s v now hk ht hs hn)

theorem singleton_pipeline_examples :
    (Singleton.child {embedded := .cell "on", addPipe := 3, multPipe := 2}).latency = 10 ∧
    (Singleton.child {useHDL := .chars "on", embedded := .cell "on",
                      addPipe := 3, multPipe := 2}).latency = 8 ∧
    (Singleton.child {lanes := 5, floatSetting := .string "ON",
                      conv := 12, addPipe := -1, multPipe := 2}).latency = 9 ∧
    (Singleton.child {dspAdders := .cell "on", async := .cell "on"}).asyncOn = true ∧
    (Singleton.child {dspAdders := .cell "on"}).latency = 6 := by
  have hf : "ON".toLower = "on" := by decide +kernel
  have hc : Nat.clog 2 5 = 3 := by decide +kernel
  norm_num [Singleton.child, Singleton.adjustedConv, NumericConfig.latency,
    NumericConfig.asyncOn, Setting.matches, Setting.floatMode, hf, hc, max_def]

end Casper.Blocks.TwiddleCoeffZero
