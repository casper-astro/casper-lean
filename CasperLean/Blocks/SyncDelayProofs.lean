/- The actual sync_delay graph and its reference-evaluator countdown. -/
import CasperLean.Blocks.Timing
import CasperLean.Core.EvalLemmas

namespace Casper.Blocks
open Casper.HW Casper.Fixed

/-- The generated `sync_delay` drawing, with no enable or programmable delay port. -/
def syncDelayDrawing (D : ℕ) : Netlist SyncV :=
  let w := syncBitWidth D
  let uc : ℕ := if D = 0 then 0 else 1
  let cU (raw : ℕ) (str : String) : Prim := .constant {w := w} raw str
  let blocks : List (SyncV × Prim) :=
    [(.inp, .inport 1), (.c0, cU 1 "1"), (.c1, cU 0 "0"),
     (.c2, cU D (toString D)), (.c3, .constant {w := 1} uc (toString uc)),
     (.counter, .counter {w := w, up := false, load := true, en := true}),
     (.logical, .logical .or 2 0), (.mux, .mux 2 0),
     (.rel, .relational "a=b" 0), (.rel1, .relational "a!=b" 0),
     (.out, .outport 1)] ++
    [(.warn "Logical0", .inert "xbsReplacements_r4/Warning"),
     (.warn "Relational10", .inert "xbsReplacements_r4/Warning")]
  let wires : List (Wire SyncV) :=
    [⟨.c0, 1, .rel, 1⟩, ⟨.c1, 1, .rel1, 2⟩,
     ⟨.counter, 1, .rel, 2⟩, ⟨.counter, 1, .rel1, 1⟩,
     ⟨.inp, 1, .counter, 1⟩, ⟨.inp, 1, .logical, 1⟩,
     ⟨.rel1, 1, .logical, 2⟩,
     ⟨.c2, 1, .counter, 2⟩, ⟨.c3, 1, .mux, 1⟩,
     ⟨.inp, 1, .mux, 2⟩, ⟨.rel, 1, .mux, 3⟩,
     ⟨.mux, 1, .out, 1⟩,
     ⟨.logical, 1, .counter, 3⟩]
  let name : SyncV → String
    | .inp => "In" | .en => "en" | .delay => "delay"
    | .c0 => "Constant" | .c1 => "Constant1" | .c2 => "Constant2"
    | .c3 => "Constant3" | .counter => "Counter"
    | .logical => "Logical" | .logical1 => "Logical1" | .logical2 => "Logical2"
    | .mux => "Mux" | .rel => "Relational" | .rel1 => "Relational1"
    | .out => "Out" | .warn s => s!"warn period {s}"
  ⟨blocks, wires, name⟩

theorem syncDelay_eq (D : ℕ) :
    syncDelay "sync_delay" D = .ok (syncDelayDrawing D) := by
  rfl

/-- Width selected by the mask always holds the fixed load value. -/
theorem syncBitWidth_fits (D : ℕ) : D < 2 ^ syncBitWidth D := by
  unfold syncBitWidth
  have h : D < 2 ^ (Nat.log2 D + 1) := by
    simpa [Nat.log2_eq_log_two, Nat.succ_eq_add_one] using
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) D)
  exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (le_max_right _ _))

/-- Boolean wire used on the sync input. -/
def syncTV (b : Bool) : TV := ⟨{w := 1, bool := true}, if b then 1 else 0⟩

/-- Counter state before sampling input cycle `t`. -/
def syncCount (D : ℕ) (s : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if s t then D else if syncCount D s t ≠ 0 then syncCount D s t - 1
      else syncCount D s t

theorem syncCount_lt (D : ℕ) (s : ℕ → Bool) (t : ℕ) :
    syncCount D s t < 2 ^ syncBitWidth D := by
  induction t with
  | zero => simp [syncCount]
  | succ t ih =>
    simp only [syncCount]
    split_ifs <;> first | exact syncBitWidth_fits D | omega

private theorem prim_in (D : ℕ) :
    (syncDelayDrawing D).prim .inp = some (.inport 1) := by
  simp [syncDelayDrawing, Netlist.prim]
private theorem prim_counter (D : ℕ) :
    (syncDelayDrawing D).prim .counter =
      some (.counter {w := syncBitWidth D, up := false, load := true, en := true}) := by
  simp [syncDelayDrawing, Netlist.prim]
private theorem prim_c0 (D : ℕ) :
    (syncDelayDrawing D).prim .c0 =
      some (.constant {w := syncBitWidth D} 1 "1") := by
  simp [syncDelayDrawing, Netlist.prim]
private theorem prim_c1 (D : ℕ) :
    (syncDelayDrawing D).prim .c1 =
      some (.constant {w := syncBitWidth D} 0 "0") := by
  simp [syncDelayDrawing, Netlist.prim]
private theorem prim_c2 (D : ℕ) :
    (syncDelayDrawing D).prim .c2 =
      some (.constant {w := syncBitWidth D} D (toString D)) := by
  simp [syncDelayDrawing, Netlist.prim]
private theorem prim_c3 (D : ℕ) :
    (syncDelayDrawing D).prim .c3 =
      some (.constant {w := 1} (if D = 0 then 0 else 1)
        (toString (if D = 0 then (0 : ℕ) else 1))) := by
  simp [syncDelayDrawing, Netlist.prim]
private theorem prim_rel (D : ℕ) :
    (syncDelayDrawing D).prim .rel = some (.relational "a=b" 0) := by
  simp [syncDelayDrawing, Netlist.prim]
private theorem prim_rel1 (D : ℕ) :
    (syncDelayDrawing D).prim .rel1 = some (.relational "a!=b" 0) := by
  simp [syncDelayDrawing, Netlist.prim]
private theorem prim_logical (D : ℕ) :
    (syncDelayDrawing D).prim .logical = some (.logical .or 2 0) := by
  simp [syncDelayDrawing, Netlist.prim]
private theorem prim_mux (D : ℕ) :
    (syncDelayDrawing D).prim .mux = some (.mux 2 0) := by
  simp [syncDelayDrawing, Netlist.prim]
private theorem prim_out (D : ℕ) :
    (syncDelayDrawing D).prim .out = some (.outport 1) := by
  simp [syncDelayDrawing, Netlist.prim]

private theorem driver_counter1 (D : ℕ) :
    (syncDelayDrawing D).driver .counter 1 = some (.inp, 1) := by
  simp [syncDelayDrawing, Netlist.driver]
private theorem driver_counter2 (D : ℕ) :
    (syncDelayDrawing D).driver .counter 2 = some (.c2, 1) := by
  simp [syncDelayDrawing, Netlist.driver]
private theorem driver_counter3 (D : ℕ) :
    (syncDelayDrawing D).driver .counter 3 = some (.logical, 1) := by
  simp [syncDelayDrawing, Netlist.driver]
private theorem driver_rel1a (D : ℕ) :
    (syncDelayDrawing D).driver .rel1 1 = some (.counter, 1) := by
  simp [syncDelayDrawing, Netlist.driver]
private theorem driver_rel1b (D : ℕ) :
    (syncDelayDrawing D).driver .rel1 2 = some (.c1, 1) := by
  simp [syncDelayDrawing, Netlist.driver]
private theorem driver_logical1 (D : ℕ) :
    (syncDelayDrawing D).driver .logical 1 = some (.inp, 1) := by
  simp [syncDelayDrawing, Netlist.driver]
private theorem driver_logical2 (D : ℕ) :
    (syncDelayDrawing D).driver .logical 2 = some (.rel1, 1) := by
  simp [syncDelayDrawing, Netlist.driver]
private theorem driver_rel1 (D : ℕ) :
    (syncDelayDrawing D).driver .rel 1 = some (.c0, 1) := by
  simp [syncDelayDrawing, Netlist.driver]
private theorem driver_rel2 (D : ℕ) :
    (syncDelayDrawing D).driver .rel 2 = some (.counter, 1) := by
  simp [syncDelayDrawing, Netlist.driver]
private theorem driver_mux1 (D : ℕ) :
    (syncDelayDrawing D).driver .mux 1 = some (.c3, 1) := by
  simp [syncDelayDrawing, Netlist.driver]
private theorem driver_mux2 (D : ℕ) :
    (syncDelayDrawing D).driver .mux 2 = some (.inp, 1) := by
  simp [syncDelayDrawing, Netlist.driver]
private theorem driver_mux3 (D : ℕ) :
    (syncDelayDrawing D).driver .mux 3 = some (.rel, 1) := by
  simp [syncDelayDrawing, Netlist.driver]
private theorem driver_out (D : ℕ) :
    (syncDelayDrawing D).driver .out 1 = some (.mux, 1) := by
  simp [syncDelayDrawing, Netlist.driver]

private theorem eval_c1 (D : ℕ) (inp : ℕ → ℕ → Option TV) (f t : ℕ) :
    (syncDelayDrawing D).eval inp (f+1) t .c1 1 =
      some ⟨{w := syncBitWidth D}, 0⟩ := by
  rw [(syncDelayDrawing D).eval_constant inp (prim_c1 D)]
  simp [fit, lo, hi, toBits]

private theorem eval_c2 (D : ℕ) (inp : ℕ → ℕ → Option TV) (f t : ℕ) :
    (syncDelayDrawing D).eval inp (f+1) t .c2 1 =
      some ⟨{w := syncBitWidth D}, D⟩ := by
  rw [(syncDelayDrawing D).eval_constant inp (prim_c2 D)]
  have hD : (D : ℤ) < 2 ^ syncBitWidth D := by exact_mod_cast syncBitWidth_fits D
  have hfit : fit .saturate false (syncBitWidth D) (D : ℤ) = D := by
    simp [fit, lo, hi]
    omega
  simp [hfit, toBits, Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ D) hD]

private theorem eval_c0 (D : ℕ) (inp : ℕ → ℕ → Option TV) (f t : ℕ) :
    (syncDelayDrawing D).eval inp (f+1) t .c0 1 =
      some ⟨{w := syncBitWidth D}, 1⟩ := by
  rw [(syncDelayDrawing D).eval_constant inp (prim_c0 D)]
  have hw : (1 : ℤ) < 2 ^ syncBitWidth D := by
    have : 2 ≤ syncBitWidth D := le_max_left _ _
    have hpow : 2^2 ≤ 2 ^ syncBitWidth D := Nat.pow_le_pow_right (by decide) this
    have hnat : (1 : ℕ) < 2 ^ syncBitWidth D := by omega
    exact_mod_cast hnat
  have hfit : fit .saturate false (syncBitWidth D) (1 : ℤ) = 1 := by
    simp [fit, lo, hi]
    omega
  simp [hfit, toBits, Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ 1) hw]

private theorem eval_c3 (D : ℕ) (inp : ℕ → ℕ → Option TV) (f t : ℕ) :
    (syncDelayDrawing D).eval inp (f+1) t .c3 1 =
      some ⟨{w := 1}, if D = 0 then 0 else 1⟩ := by
  rw [(syncDelayDrawing D).eval_constant inp (prim_c3 D)]
  split_ifs <;> simp [fit, lo, hi, toBits]

private theorem eval_rel1 (D : ℕ) (inp : ℕ → ℕ → Option TV)
    (s : ℕ → Bool) (_hs : ∀ u, inp 1 u = some (syncTV (s u)))
    (f t : ℕ)
    (hc : (syncDelayDrawing D).eval inp (f+1) t .counter 1 =
      some ⟨{w := syncBitWidth D}, syncCount D s t⟩) :
    (syncDelayDrawing D).eval inp (f+2) t .rel1 1 =
      some (syncTV (decide (syncCount D s t ≠ 0))) := by
  rw [(syncDelayDrawing D).eval_binary0 inp (prim_rel1 D)
    (driver_rel1a D) (driver_rel1b D) rfl rfl rfl rfl
    (by intro n h; cases h)]
  rw [hc, eval_c1 D inp f t]
  simp [Prim.evalComb, syncTV, TV.val, ofBits]

private theorem eval_logical (D : ℕ) (inp : ℕ → ℕ → Option TV)
    (s : ℕ → Bool) (hs : ∀ u, inp 1 u = some (syncTV (s u)))
    (f t : ℕ)
    (hc : (syncDelayDrawing D).eval inp (f+1) t .counter 1 =
      some ⟨{w := syncBitWidth D}, syncCount D s t⟩) :
    (syncDelayDrawing D).eval inp (f+3) t .logical 1 =
      some (syncTV (s t || decide (syncCount D s t ≠ 0))) := by
  rw [(syncDelayDrawing D).eval_binary0 inp (prim_logical D)
    (driver_logical1 D) (driver_logical2 D) rfl rfl rfl rfl
    (by intro n h; cases h)]
  rw [(syncDelayDrawing D).eval_inport inp (prim_in D), hs,
    eval_rel1 D inp s hs f t hc]
  cases hst : s t <;> by_cases hcnt : syncCount D s t = 0 <;>
    simp [Prim.evalComb, syncTV, hcnt, List.range_succ, Bool.or]

private theorem counter_step (D c : ℕ) (hc : c < 2 ^ syncBitWidth D) (b : Bool) :
    (Prim.counter {w := syncBitWidth D, up := false, load := true, en := true}).stepState
      (some ⟨{w := syncBitWidth D}, c⟩)
      [some (syncTV b), some ⟨{w := syncBitWidth D}, D⟩,
       some (syncTV (b || decide (c ≠ 0)))] =
    some ⟨{w := syncBitWidth D},
      if b then D else if c ≠ 0 then c - 1 else c⟩ := by
  have hw : 1 < 2 ^ syncBitWidth D := by
    have h : 2 ≤ syncBitWidth D := le_max_left _ _
    have : 2^2 ≤ 2 ^ syncBitWidth D := Nat.pow_le_pow_right (by decide) h
    omega
  have hD : (D : ℤ) < 2 ^ syncBitWidth D := by exact_mod_cast syncBitWidth_fits D
  have hload : toBits (syncBitWidth D) (D : ℤ) = D := by
    simp [toBits, Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ D) hD]
  cases b <;> by_cases hz : c = 0
  · simp [Prim.stepState, syncTV, hz, TV.val, ofBits]
  · have hcm : c - 1 < 2 ^ syncBitWidth D := by omega
    have hmod : (c + 2 ^ syncBitWidth D - 1 % 2 ^ syncBitWidth D) %
        2 ^ syncBitWidth D = c - 1 := by
      have h1 : 1 % 2 ^ syncBitWidth D = 1 := Nat.mod_eq_of_lt hw
      rw [h1]
      have he : c + 2 ^ syncBitWidth D - 1 = (c - 1) + 2 ^ syncBitWidth D := by omega
      rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt hcm]
    simp [Prim.stepState, syncTV, hz, TV.val, ofBits, hmod]
  · simp [Prim.stepState, syncTV, TV.val, ofBits, hload]
  · simp [Prim.stepState, syncTV, TV.val, ofBits, hload]

private theorem eval_counter_step (D : ℕ) (inp : ℕ → ℕ → Option TV)
    (s : ℕ → Bool) (hs : ∀ u, inp 1 u = some (syncTV (s u)))
    (f t : ℕ)
    (hlo : (syncDelayDrawing D).eval inp (f+1) t .counter 1 =
      some ⟨{w := syncBitWidth D}, syncCount D s t⟩)
    (hhi : (syncDelayDrawing D).eval inp (f+3) t .counter 1 =
      some ⟨{w := syncBitWidth D}, syncCount D s t⟩) :
    (syncDelayDrawing D).eval inp (f+4) (t+1) .counter 1 =
      some ⟨{w := syncBitWidth D}, syncCount D s (t+1)⟩ := by
  rw [(syncDelayDrawing D).eval_counter_succ inp (prim_counter D)]
  have hlog := eval_logical D inp s hs f t hlo
  have hin : (syncDelayDrawing D).eval inp (f+3) t .inp 1 =
      some (syncTV (s t)) := by
    rw [(syncDelayDrawing D).eval_inport inp (prim_in D), hs]
  have hconst := eval_c2 D inp (f+2) t
  simp [Netlist.inputs, Prim.arity, driver_counter1, driver_counter2,
    driver_counter3, hhi, hin, hconst, hlog, List.range_succ]
  simpa [syncCount, ne_eq, decide_not] using
    (counter_step D (syncCount D s t) (syncCount_lt D s t) (s t))

/-- The generated counter follows the load/decrement recurrence. The four units of fuel per
cycle traverse the OR and relational feedback path before the next counter state. -/
theorem syncDelay_counter_eval (D : ℕ) (inp : ℕ → ℕ → Option TV)
    (s : ℕ → Bool) (hs : ∀ u, inp 1 u = some (syncTV (s u))) :
    ∀ t f, 4*t+1 ≤ f →
      (syncDelayDrawing D).eval inp f t .counter 1 =
        some ⟨{w := syncBitWidth D}, syncCount D s t⟩ := by
  intro t
  induction t with
  | zero =>
    intro f hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g+1 := ⟨f-1, by omega⟩
    rw [(syncDelayDrawing D).eval_counter_zero inp (prim_counter D)]
    simp [syncCount]
  | succ t ih =>
    intro f hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g+4 := ⟨f-4, by omega⟩
    exact eval_counter_step D inp s hs g t (ih (g+1) (by omega))
      (ih (g+3) (by omega))

theorem syncDelay_counter_eval_generated (D : ℕ) (nl : Netlist SyncV)
    (hgen : syncDelay "sync_delay" D = .ok nl)
    (inp : ℕ → ℕ → Option TV) (s : ℕ → Bool)
    (hs : ∀ u, inp 1 u = some (syncTV (s u)))
    (t f : ℕ) (hf : 4*t+1 ≤ f) :
    nl.eval inp f t .counter 1 =
      some ⟨{w := syncBitWidth D}, syncCount D s t⟩ := by
  have h : nl = syncDelayDrawing D :=
    Except.ok.inj (hgen.symm.trans (syncDelay_eq D))
  subst nl
  exact syncDelay_counter_eval D inp s hs t f hf

private theorem eval_rel (D : ℕ) (inp : ℕ → ℕ → Option TV)
    (s : ℕ → Bool) (f t : ℕ)
    (hc : (syncDelayDrawing D).eval inp (f+1) t .counter 1 =
      some ⟨{w := syncBitWidth D}, syncCount D s t⟩) :
    (syncDelayDrawing D).eval inp (f+2) t .rel 1 =
      some (syncTV (decide (syncCount D s t = 1))) := by
  rw [(syncDelayDrawing D).eval_binary0 inp (prim_rel D)
    (driver_rel1 D) (driver_rel2 D) rfl rfl rfl rfl
    (by intro n h; cases h)]
  rw [eval_c0 D inp f t, hc]
  simp [Prim.evalComb, syncTV, TV.val, ofBits]
  norm_cast
  simp [eq_comm]

/-- The visible pulse is the input itself at delay zero, and otherwise the counter's
`count = 1` event. -/
def syncOutput (D : ℕ) (s : ℕ → Bool) (t : ℕ) : Bool :=
  if D = 0 then s t else decide (syncCount D s t = 1)

private theorem eval_mux (D : ℕ) (inp : ℕ → ℕ → Option TV)
    (s : ℕ → Bool) (hs : ∀ u, inp 1 u = some (syncTV (s u)))
    (f t : ℕ)
    (hc : (syncDelayDrawing D).eval inp (f+1) t .counter 1 =
      some ⟨{w := syncBitWidth D}, syncCount D s t⟩) :
    (syncDelayDrawing D).eval inp (f+3) t .mux 1 =
      some (syncTV (syncOutput D s t)) := by
  rw [(syncDelayDrawing D).eval_comb0 inp (prim_mux D) rfl rfl rfl
    (by intro n h; cases h)]
  have hin : (syncDelayDrawing D).eval inp (f+2) t .inp 1 =
      some (syncTV (s t)) := by
    rw [(syncDelayDrawing D).eval_inport inp (prim_in D), hs]
  have hsel := eval_c3 D inp (f+1) t
  have hrel := eval_rel D inp s f t hc
  simp [Netlist.inputsAll, Prim.arity, driver_mux1, driver_mux2,
    driver_mux3, List.range_succ, hsel, hin, hrel]
  by_cases hD : D = 0 <;> cases hst : s t <;>
    by_cases hcnt : syncCount D s t = 1 <;>
    simp [Prim.evalComb, syncOutput, syncTV, hD, hst, hcnt]

/-- Reference evaluation of the full generated graph, with an explicit fuel allowance for
the counter feedback and the output comparison/mux path. -/
theorem syncDelay_eval (D : ℕ) (inp : ℕ → ℕ → Option TV)
    (s : ℕ → Bool) (hs : ∀ u, inp 1 u = some (syncTV (s u))) :
    ∀ t f, 4*t+4 ≤ f →
      (syncDelayDrawing D).eval inp f t .out 1 =
        some (syncTV (syncOutput D s t)) := by
  intro t f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g+4 := ⟨f-4, by omega⟩
  rw [(syncDelayDrawing D).eval_outport inp (prim_out D) (driver_out D)]
  exact eval_mux D inp s hs g t
    (syncDelay_counter_eval D inp s hs t (g+1) (by omega))

/-- The same result for any netlist returned by the actual `syncDelay` generator. -/
theorem syncDelay_eval_generated (D : ℕ) (nl : Netlist SyncV)
    (hgen : syncDelay "sync_delay" D = .ok nl)
    (inp : ℕ → ℕ → Option TV) (s : ℕ → Bool)
    (hs : ∀ u, inp 1 u = some (syncTV (s u)))
    (t f : ℕ) (hf : 4*t+4 ≤ f) :
    nl.eval inp f t .out 1 = some (syncTV (syncOutput D s t)) := by
  have h : nl = syncDelayDrawing D :=
    Except.ok.inj (hgen.symm.trans (syncDelay_eq D))
  subst nl
  exact syncDelay_eval D inp s hs t f hf

/-- A single high input cycle. -/
def syncImpulse (t0 : ℕ) (t : ℕ) : Bool := decide (t = t0)

theorem syncCount_impulse (D t0 t : ℕ) :
    syncCount D (syncImpulse t0) t =
      if t ≤ t0 then 0 else D - (t - (t0+1)) := by
  induction t with
  | zero => simp [syncCount]
  | succ t ih =>
    rw [syncCount, ih]
    by_cases he : t = t0
    · subst t
      simp [syncImpulse]
    · by_cases hlt : t < t0
      · have : t + 1 ≤ t0 := by omega
        have hnot : ¬ t0 < t := by omega
        simp [syncImpulse, he, this, hnot]
      · have hgt : t0 < t := by omega
        have hnext : t0 < t+1 := by omega
        simp only [syncImpulse, he, decide_false, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> omega

theorem syncOutput_impulse (D t0 t : ℕ) :
    syncOutput D (syncImpulse t0) t = decide (t = t0 + D) := by
  by_cases hD : D = 0
  · simp [syncOutput, syncImpulse, hD]
  · rw [syncOutput, ite_eq_right hD, syncCount_impulse]
    by_cases ht : t ≤ t0
    · simp [ht]
      omega
    · simp [ht]
      by_cases he : D - (t - (t0+1)) = 1 <;> simp [he]
      all_goals omega

/-- With one isolated pulse, the generated graph emits exactly one pulse at `t0 + D`.
The recurrence theorem above remains the contract for overlapping pulses. -/
theorem syncDelay_eval_impulse (D t0 : ℕ) (nl : Netlist SyncV)
    (hgen : syncDelay "sync_delay" D = .ok nl)
    (inp : ℕ → ℕ → Option TV)
    (hs : ∀ u, inp 1 u = some (syncTV (syncImpulse t0 u)))
    (t f : ℕ) (hf : 4*t+4 ≤ f) :
    nl.eval inp f t .out 1 = some (syncTV (decide (t = t0 + D))) := by
  rw [syncDelay_eval_generated D nl hgen inp (syncImpulse t0) hs t f hf,
    syncOutput_impulse]

end Casper.Blocks
