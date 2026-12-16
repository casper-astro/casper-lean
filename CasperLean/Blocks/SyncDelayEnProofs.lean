/- The actual sync_delay_en graph and its reference-evaluator countdown. -/
import CasperLean.Blocks.SyncDelayProofs
import CasperLean.Core.EvalLemmas

namespace Casper.Blocks.SyncEn
open Casper.HW Casper.Fixed

/-- The generated `sync_delay_en` drawing. -/
def syncDelayEnDrawing (D : ℕ) : Netlist SyncV :=
  let w := syncBitWidth D
  let uc : ℕ := if D = 0 then 0 else 1
  let cU (raw : ℕ) (str : String) : Prim := .constant {w := w} raw str
  let blocks : List (SyncV × Prim) :=
    [(.inp, .inport 1), (.en, .inport 2), (.c0, cU 1 "1"), (.c1, cU 0 "0"),
     (.c2, cU D (toString D)), (.c3, .constant {w := 1} uc (toString uc)),
     (.counter, .counter {w := w, up := false, load := true, en := true}),
     (.logical, .logical .or 2 0),
     (.logical1, .logical .and 2 0), (.logical2, .logical .or 2 0),
     (.mux, .mux 2 0),
     (.rel, .relational "a=b" 0), (.rel1, .relational "a!=b" 0),
     (.out, .outport 1)] ++
    [(.warn "Logical0", .inert "xbsReplacements_r4/Warning"),
     (.warn "Logical10", .inert "xbsReplacements_r4/Warning"),
     (.warn "Relational10", .inert "xbsReplacements_r4/Warning")]
  let wires : List (Wire SyncV) :=
    [⟨.c0, 1, .rel, 1⟩, ⟨.c1, 1, .rel1, 2⟩,
     ⟨.counter, 1, .rel, 2⟩, ⟨.counter, 1, .rel1, 1⟩,
     ⟨.inp, 1, .counter, 1⟩, ⟨.inp, 1, .logical, 1⟩,
     ⟨.rel1, 1, .logical, 2⟩,
     ⟨.c2, 1, .counter, 2⟩, ⟨.c3, 1, .mux, 1⟩,
     ⟨.inp, 1, .mux, 2⟩, ⟨.rel, 1, .mux, 3⟩,
     ⟨.mux, 1, .out, 1⟩,
     ⟨.logical, 1, .logical1, 1⟩, ⟨.en, 1, .logical1, 2⟩,
     ⟨.inp, 1, .logical2, 1⟩, ⟨.logical1, 1, .logical2, 2⟩,
     ⟨.logical2, 1, .counter, 3⟩]
  let name : SyncV → String
    | .inp => "In" | .en => "en" | .delay => "delay"
    | .c0 => "Constant" | .c1 => "Constant1" | .c2 => "Constant2"
    | .c3 => "Constant3" | .counter => "Counter"
    | .logical => "Logical" | .logical1 => "Logical1" | .logical2 => "Logical2"
    | .mux => "Mux" | .rel => "Relational" | .rel1 => "Relational1"
    | .out => "Out" | .warn s => s!"warn period {s}"
  ⟨blocks, wires, name⟩

theorem syncDelayEn_eq (D : ℕ) :
    syncDelay "sync_delay_en" D = .ok (syncDelayEnDrawing D) := by
  rfl

/-- Counter state before sampling input cycle `t`. -/
def syncCountEn (D : ℕ) (s e : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if s t then D else if e t && decide (syncCountEn D s e t ≠ 0) then
      syncCountEn D s e t - 1 else syncCountEn D s e t

theorem syncCountEn_lt (D : ℕ) (s e : ℕ → Bool) (t : ℕ) :
    syncCountEn D s e t < 2 ^ syncBitWidth D := by
  induction t with
  | zero => simp [syncCountEn]
  | succ t ih =>
    simp only [syncCountEn]
    split_ifs <;> first | exact syncBitWidth_fits D | omega

/-- A sync reloads the counter even when the enable input is low. -/
theorem syncCountEn_load (D : ℕ) (s e : ℕ → Bool) (t : ℕ)
    (hs : s t = true) : syncCountEn D s e (t+1) = D := by
  simp [syncCountEn, hs]

private theorem prim_in (D : ℕ) :
    (syncDelayEnDrawing D).prim .inp = some (.inport 1) := by
  simp [syncDelayEnDrawing, Netlist.prim]
private theorem prim_en (D : ℕ) :
    (syncDelayEnDrawing D).prim .en = some (.inport 2) := by
  simp [syncDelayEnDrawing, Netlist.prim]
private theorem prim_counter (D : ℕ) :
    (syncDelayEnDrawing D).prim .counter =
      some (.counter {w := syncBitWidth D, up := false, load := true, en := true}) := by
  simp [syncDelayEnDrawing, Netlist.prim]
private theorem prim_c0 (D : ℕ) :
    (syncDelayEnDrawing D).prim .c0 =
      some (.constant {w := syncBitWidth D} 1 "1") := by
  simp [syncDelayEnDrawing, Netlist.prim]
private theorem prim_c1 (D : ℕ) :
    (syncDelayEnDrawing D).prim .c1 =
      some (.constant {w := syncBitWidth D} 0 "0") := by
  simp [syncDelayEnDrawing, Netlist.prim]
private theorem prim_c2 (D : ℕ) :
    (syncDelayEnDrawing D).prim .c2 =
      some (.constant {w := syncBitWidth D} D (toString D)) := by
  simp [syncDelayEnDrawing, Netlist.prim]
private theorem prim_c3 (D : ℕ) :
    (syncDelayEnDrawing D).prim .c3 =
      some (.constant {w := 1} (if D = 0 then 0 else 1)
        (toString (if D = 0 then (0 : ℕ) else 1))) := by
  simp [syncDelayEnDrawing, Netlist.prim]
private theorem prim_rel (D : ℕ) :
    (syncDelayEnDrawing D).prim .rel = some (.relational "a=b" 0) := by
  simp [syncDelayEnDrawing, Netlist.prim]
private theorem prim_rel1 (D : ℕ) :
    (syncDelayEnDrawing D).prim .rel1 = some (.relational "a!=b" 0) := by
  simp [syncDelayEnDrawing, Netlist.prim]
private theorem prim_logical (D : ℕ) :
    (syncDelayEnDrawing D).prim .logical = some (.logical .or 2 0) := by
  simp [syncDelayEnDrawing, Netlist.prim]
private theorem prim_logical1 (D : ℕ) :
    (syncDelayEnDrawing D).prim .logical1 = some (.logical .and 2 0) := by
  simp [syncDelayEnDrawing, Netlist.prim]
private theorem prim_logical2 (D : ℕ) :
    (syncDelayEnDrawing D).prim .logical2 = some (.logical .or 2 0) := by
  simp [syncDelayEnDrawing, Netlist.prim]
private theorem prim_mux (D : ℕ) :
    (syncDelayEnDrawing D).prim .mux = some (.mux 2 0) := by
  simp [syncDelayEnDrawing, Netlist.prim]
private theorem prim_out (D : ℕ) :
    (syncDelayEnDrawing D).prim .out = some (.outport 1) := by
  simp [syncDelayEnDrawing, Netlist.prim]

private theorem driver_counter1 (D : ℕ) :
    (syncDelayEnDrawing D).driver .counter 1 = some (.inp, 1) := by
  simp [syncDelayEnDrawing, Netlist.driver]
private theorem driver_counter2 (D : ℕ) :
    (syncDelayEnDrawing D).driver .counter 2 = some (.c2, 1) := by
  simp [syncDelayEnDrawing, Netlist.driver]
private theorem driver_counter3 (D : ℕ) :
    (syncDelayEnDrawing D).driver .counter 3 = some (.logical2, 1) := by
  simp [syncDelayEnDrawing, Netlist.driver]
private theorem driver_rel1a (D : ℕ) :
    (syncDelayEnDrawing D).driver .rel1 1 = some (.counter, 1) := by
  simp [syncDelayEnDrawing, Netlist.driver]
private theorem driver_rel1b (D : ℕ) :
    (syncDelayEnDrawing D).driver .rel1 2 = some (.c1, 1) := by
  simp [syncDelayEnDrawing, Netlist.driver]
private theorem driver_logical1 (D : ℕ) :
    (syncDelayEnDrawing D).driver .logical 1 = some (.inp, 1) := by
  simp [syncDelayEnDrawing, Netlist.driver]
private theorem driver_logical2 (D : ℕ) :
    (syncDelayEnDrawing D).driver .logical 2 = some (.rel1, 1) := by
  simp [syncDelayEnDrawing, Netlist.driver]
private theorem driver_logical1a (D : ℕ) :
    (syncDelayEnDrawing D).driver .logical1 1 = some (.logical, 1) := by
  simp [syncDelayEnDrawing, Netlist.driver]
private theorem driver_logical1b (D : ℕ) :
    (syncDelayEnDrawing D).driver .logical1 2 = some (.en, 1) := by
  simp [syncDelayEnDrawing, Netlist.driver]
private theorem driver_logical2a (D : ℕ) :
    (syncDelayEnDrawing D).driver .logical2 1 = some (.inp, 1) := by
  simp [syncDelayEnDrawing, Netlist.driver]
private theorem driver_logical2b (D : ℕ) :
    (syncDelayEnDrawing D).driver .logical2 2 = some (.logical1, 1) := by
  simp [syncDelayEnDrawing, Netlist.driver]
private theorem driver_rel1 (D : ℕ) :
    (syncDelayEnDrawing D).driver .rel 1 = some (.c0, 1) := by
  simp [syncDelayEnDrawing, Netlist.driver]
private theorem driver_rel2 (D : ℕ) :
    (syncDelayEnDrawing D).driver .rel 2 = some (.counter, 1) := by
  simp [syncDelayEnDrawing, Netlist.driver]
private theorem driver_mux1 (D : ℕ) :
    (syncDelayEnDrawing D).driver .mux 1 = some (.c3, 1) := by
  simp [syncDelayEnDrawing, Netlist.driver]
private theorem driver_mux2 (D : ℕ) :
    (syncDelayEnDrawing D).driver .mux 2 = some (.inp, 1) := by
  simp [syncDelayEnDrawing, Netlist.driver]
private theorem driver_mux3 (D : ℕ) :
    (syncDelayEnDrawing D).driver .mux 3 = some (.rel, 1) := by
  simp [syncDelayEnDrawing, Netlist.driver]
private theorem driver_out (D : ℕ) :
    (syncDelayEnDrawing D).driver .out 1 = some (.mux, 1) := by
  simp [syncDelayEnDrawing, Netlist.driver]

private theorem eval_c1 (D : ℕ) (inp : ℕ → ℕ → Option TV) (f t : ℕ) :
    (syncDelayEnDrawing D).eval inp (f+1) t .c1 1 =
      some ⟨{w := syncBitWidth D}, 0⟩ := by
  rw [(syncDelayEnDrawing D).eval_constant inp (prim_c1 D)]
  simp [fit, lo, hi, toBits]

private theorem eval_c2 (D : ℕ) (inp : ℕ → ℕ → Option TV) (f t : ℕ) :
    (syncDelayEnDrawing D).eval inp (f+1) t .c2 1 =
      some ⟨{w := syncBitWidth D}, D⟩ := by
  rw [(syncDelayEnDrawing D).eval_constant inp (prim_c2 D)]
  have hD : (D : ℤ) < 2 ^ syncBitWidth D := by exact_mod_cast syncBitWidth_fits D
  have hfit : fit .saturate false (syncBitWidth D) (D : ℤ) = D := by
    simp [fit, lo, hi]
    omega
  simp [hfit, toBits, Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ D) hD]

private theorem eval_c0 (D : ℕ) (inp : ℕ → ℕ → Option TV) (f t : ℕ) :
    (syncDelayEnDrawing D).eval inp (f+1) t .c0 1 =
      some ⟨{w := syncBitWidth D}, 1⟩ := by
  rw [(syncDelayEnDrawing D).eval_constant inp (prim_c0 D)]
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
    (syncDelayEnDrawing D).eval inp (f+1) t .c3 1 =
      some ⟨{w := 1}, if D = 0 then 0 else 1⟩ := by
  rw [(syncDelayEnDrawing D).eval_constant inp (prim_c3 D)]
  split_ifs <;> simp [fit, lo, hi, toBits]

private theorem eval_rel1 (D : ℕ) (inp : ℕ → ℕ → Option TV)
    (s e : ℕ → Bool) (_hs : ∀ u, inp 1 u = some (syncTV (s u)))
    (f t : ℕ)
    (hc : (syncDelayEnDrawing D).eval inp (f+1) t .counter 1 =
      some ⟨{w := syncBitWidth D}, syncCountEn D s e t⟩) :
    (syncDelayEnDrawing D).eval inp (f+2) t .rel1 1 =
      some (syncTV (decide (syncCountEn D s e t ≠ 0))) := by
  rw [(syncDelayEnDrawing D).eval_binary0 inp (prim_rel1 D)
    (driver_rel1a D) (driver_rel1b D) rfl rfl rfl rfl
    (by intro n h; cases h)]
  rw [hc, eval_c1 D inp f t]
  simp [Prim.evalComb, syncTV, TV.val, ofBits]

private theorem eval_logical (D : ℕ) (inp : ℕ → ℕ → Option TV)
    (s e : ℕ → Bool) (hs : ∀ u, inp 1 u = some (syncTV (s u)))
    (f t : ℕ)
    (hc : (syncDelayEnDrawing D).eval inp (f+1) t .counter 1 =
      some ⟨{w := syncBitWidth D}, syncCountEn D s e t⟩) :
    (syncDelayEnDrawing D).eval inp (f+3) t .logical 1 =
      some (syncTV (s t || decide (syncCountEn D s e t ≠ 0))) := by
  rw [(syncDelayEnDrawing D).eval_binary0 inp (prim_logical D)
    (driver_logical1 D) (driver_logical2 D) rfl rfl rfl rfl
    (by intro n h; cases h)]
  rw [(syncDelayEnDrawing D).eval_inport inp (prim_in D), hs,
    eval_rel1 D inp s e hs f t hc]
  cases hst : s t <;> by_cases hcnt : syncCountEn D s e t = 0 <;>
    simp [Prim.evalComb, syncTV, hcnt, List.range_succ, Bool.or]

private theorem eval_logical1 (D : ℕ) (inp : ℕ → ℕ → Option TV)
    (s e : ℕ → Bool) (hs : ∀ u, inp 1 u = some (syncTV (s u)))
    (he : ∀ u, inp 2 u = some (syncTV (e u)))
    (f t : ℕ)
    (hc : (syncDelayEnDrawing D).eval inp (f+1) t .counter 1 =
      some ⟨{w := syncBitWidth D}, syncCountEn D s e t⟩) :
    (syncDelayEnDrawing D).eval inp (f+4) t .logical1 1 =
      some (syncTV ((s t || decide (syncCountEn D s e t ≠ 0)) && e t)) := by
  rw [(syncDelayEnDrawing D).eval_binary0 inp (prim_logical1 D)
    (driver_logical1a D) (driver_logical1b D) rfl rfl rfl rfl
    (by intro n h; cases h)]
  have hlog := eval_logical D inp s e hs f t hc
  have hen : (syncDelayEnDrawing D).eval inp (f+3) t .en 1 =
      some (syncTV (e t)) := by
    rw [(syncDelayEnDrawing D).eval_inport inp (prim_en D), he]
  rw [hlog, hen]
  cases s t <;> cases e t <;> by_cases hcnt : syncCountEn D s e t = 0 <;>
    simp [Prim.evalComb, syncTV, hcnt, List.range_succ, Bool.or, Bool.and]

private theorem eval_logical2 (D : ℕ) (inp : ℕ → ℕ → Option TV)
    (s e : ℕ → Bool) (hs : ∀ u, inp 1 u = some (syncTV (s u)))
    (he : ∀ u, inp 2 u = some (syncTV (e u)))
    (f t : ℕ)
    (hc : (syncDelayEnDrawing D).eval inp (f+1) t .counter 1 =
      some ⟨{w := syncBitWidth D}, syncCountEn D s e t⟩) :
    (syncDelayEnDrawing D).eval inp (f+5) t .logical2 1 =
      some (syncTV (s t || ((s t || decide (syncCountEn D s e t ≠ 0)) && e t))) := by
  rw [(syncDelayEnDrawing D).eval_binary0 inp (prim_logical2 D)
    (driver_logical2a D) (driver_logical2b D) rfl rfl rfl rfl
    (by intro n h; cases h)]
  have hin : (syncDelayEnDrawing D).eval inp (f+4) t .inp 1 =
      some (syncTV (s t)) := by
    rw [(syncDelayEnDrawing D).eval_inport inp (prim_in D), hs]
  rw [hin, eval_logical1 D inp s e hs he f t hc]
  cases s t <;> cases e t <;> by_cases hcnt : syncCountEn D s e t = 0 <;>
    simp [Prim.evalComb, syncTV, hcnt, List.range_succ, Bool.or, Bool.and]

private theorem counter_step (D c : ℕ) (hc : c < 2 ^ syncBitWidth D)
    (b en : Bool) :
    (Prim.counter {w := syncBitWidth D, up := false, load := true, en := true}).stepState
      (some ⟨{w := syncBitWidth D}, c⟩)
      [some (syncTV b), some ⟨{w := syncBitWidth D}, D⟩,
       some (syncTV (b || ((b || decide (c ≠ 0)) && en)))] =
    some ⟨{w := syncBitWidth D},
      if b then D else if en && decide (c ≠ 0) then c - 1 else c⟩ := by
  have hw : 1 < 2 ^ syncBitWidth D := by
    have h : 2 ≤ syncBitWidth D := le_max_left _ _
    have : 2^2 ≤ 2 ^ syncBitWidth D := Nat.pow_le_pow_right (by decide) h
    omega
  have hD : (D : ℤ) < 2 ^ syncBitWidth D := by exact_mod_cast syncBitWidth_fits D
  have hload : toBits (syncBitWidth D) (D : ℤ) = D := by
    simp [toBits, Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ D) hD]
  have hmod (hz : c ≠ 0) : (c + 2 ^ syncBitWidth D - 1 % 2 ^ syncBitWidth D) %
      2 ^ syncBitWidth D = c - 1 := by
    have hcm : c - 1 < 2 ^ syncBitWidth D := by omega
    have h1 : 1 % 2 ^ syncBitWidth D = 1 := Nat.mod_eq_of_lt hw
    rw [h1]
    have he : c + 2 ^ syncBitWidth D - 1 = (c - 1) + 2 ^ syncBitWidth D := by omega
    rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt hcm]
  cases b <;> cases en <;> by_cases hz : c = 0 <;>
    simp [Prim.stepState, syncTV, hz, TV.val, ofBits, hload, hmod]

private theorem eval_counter_step (D : ℕ) (inp : ℕ → ℕ → Option TV)
    (s e : ℕ → Bool) (hs : ∀ u, inp 1 u = some (syncTV (s u)))
    (he : ∀ u, inp 2 u = some (syncTV (e u)))
    (f t : ℕ)
    (hlo : (syncDelayEnDrawing D).eval inp (f+1) t .counter 1 =
      some ⟨{w := syncBitWidth D}, syncCountEn D s e t⟩)
    (hhi : (syncDelayEnDrawing D).eval inp (f+5) t .counter 1 =
      some ⟨{w := syncBitWidth D}, syncCountEn D s e t⟩) :
    (syncDelayEnDrawing D).eval inp (f+6) (t+1) .counter 1 =
      some ⟨{w := syncBitWidth D}, syncCountEn D s e (t+1)⟩ := by
  rw [(syncDelayEnDrawing D).eval_counter_succ inp (prim_counter D)]
  have hlog := eval_logical2 D inp s e hs he f t hlo
  have hin : (syncDelayEnDrawing D).eval inp (f+5) t .inp 1 =
      some (syncTV (s t)) := by
    rw [(syncDelayEnDrawing D).eval_inport inp (prim_in D), hs]
  have hconst := eval_c2 D inp (f+4) t
  simp [Netlist.inputs, Prim.arity, driver_counter1, driver_counter2,
    driver_counter3, hhi, hin, hconst, hlog, List.range_succ]
  simpa [syncCountEn, ne_eq, decide_not] using
    (counter_step D (syncCountEn D s e t) (syncCountEn_lt D s e t) (s t) (e t))

/-- The generated counter follows the load/decrement/hold recurrence. Five units of fuel per
cycle traverse both extra enable gates and the relational feedback path. -/
theorem syncDelayEn_counter_eval (D : ℕ) (inp : ℕ → ℕ → Option TV)
    (s e : ℕ → Bool) (hs : ∀ u, inp 1 u = some (syncTV (s u)))
    (he : ∀ u, inp 2 u = some (syncTV (e u))) :
    ∀ t f, 5*t+1 ≤ f →
      (syncDelayEnDrawing D).eval inp f t .counter 1 =
        some ⟨{w := syncBitWidth D}, syncCountEn D s e t⟩ := by
  intro t
  induction t with
  | zero =>
    intro f hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g+1 := ⟨f-1, by omega⟩
    rw [(syncDelayEnDrawing D).eval_counter_zero inp (prim_counter D)]
    simp [syncCountEn]
  | succ t ih =>
    intro f hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g+6 := ⟨f-6, by omega⟩
    exact eval_counter_step D inp s e hs he g t (ih (g+1) (by omega))
      (ih (g+5) (by omega))

theorem syncDelayEn_counter_eval_generated (D : ℕ) (nl : Netlist SyncV)
    (hgen : syncDelay "sync_delay_en" D = .ok nl)
    (inp : ℕ → ℕ → Option TV) (s e : ℕ → Bool)
    (hs : ∀ u, inp 1 u = some (syncTV (s u)))
    (he : ∀ u, inp 2 u = some (syncTV (e u)))
    (t f : ℕ) (hf : 5*t+1 ≤ f) :
    nl.eval inp f t .counter 1 =
      some ⟨{w := syncBitWidth D}, syncCountEn D s e t⟩ := by
  have h : nl = syncDelayEnDrawing D :=
    Except.ok.inj (hgen.symm.trans (syncDelayEn_eq D))
  subst nl
  exact syncDelayEn_counter_eval D inp s e hs he t f hf

private theorem eval_rel (D : ℕ) (inp : ℕ → ℕ → Option TV)
    (s e : ℕ → Bool) (f t : ℕ)
    (hc : (syncDelayEnDrawing D).eval inp (f+1) t .counter 1 =
      some ⟨{w := syncBitWidth D}, syncCountEn D s e t⟩) :
    (syncDelayEnDrawing D).eval inp (f+2) t .rel 1 =
      some (syncTV (decide (syncCountEn D s e t = 1))) := by
  rw [(syncDelayEnDrawing D).eval_binary0 inp (prim_rel D)
    (driver_rel1 D) (driver_rel2 D) rfl rfl rfl rfl
    (by intro n h; cases h)]
  rw [eval_c0 D inp f t, hc]
  simp [Prim.evalComb, syncTV, TV.val, ofBits]
  norm_cast
  simp [eq_comm]

/-- The visible pulse is the input itself at delay zero, and otherwise the counter's
`count = 1` event. -/
def syncOutputEn (D : ℕ) (s e : ℕ → Bool) (t : ℕ) : Bool :=
  if D = 0 then s t else decide (syncCountEn D s e t = 1)

private theorem eval_mux (D : ℕ) (inp : ℕ → ℕ → Option TV)
    (s e : ℕ → Bool) (hs : ∀ u, inp 1 u = some (syncTV (s u)))
    (f t : ℕ)
    (hc : (syncDelayEnDrawing D).eval inp (f+1) t .counter 1 =
      some ⟨{w := syncBitWidth D}, syncCountEn D s e t⟩) :
    (syncDelayEnDrawing D).eval inp (f+3) t .mux 1 =
      some (syncTV (syncOutputEn D s e t)) := by
  rw [(syncDelayEnDrawing D).eval_comb0 inp (prim_mux D) rfl rfl rfl
    (by intro n h; cases h)]
  have hin : (syncDelayEnDrawing D).eval inp (f+2) t .inp 1 =
      some (syncTV (s t)) := by
    rw [(syncDelayEnDrawing D).eval_inport inp (prim_in D), hs]
  have hsel := eval_c3 D inp (f+1) t
  have hrel := eval_rel D inp s e f t hc
  simp [Netlist.inputsAll, Prim.arity, driver_mux1, driver_mux2,
    driver_mux3, List.range_succ, hsel, hin, hrel]
  by_cases hD : D = 0 <;> cases hst : s t <;>
    by_cases hcnt : syncCountEn D s e t = 1 <;>
    simp [Prim.evalComb, syncOutputEn, syncTV, hD, hst, hcnt]

/-- Reference evaluation of the full generated graph, with an explicit fuel allowance for
the counter feedback and the output comparison/mux path. -/
theorem syncDelayEn_eval (D : ℕ) (inp : ℕ → ℕ → Option TV)
    (s e : ℕ → Bool) (hs : ∀ u, inp 1 u = some (syncTV (s u)))
    (he : ∀ u, inp 2 u = some (syncTV (e u))) :
    ∀ t f, 5*t+4 ≤ f →
      (syncDelayEnDrawing D).eval inp f t .out 1 =
        some (syncTV (syncOutputEn D s e t)) := by
  intro t f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g+4 := ⟨f-4, by omega⟩
  rw [(syncDelayEnDrawing D).eval_outport inp (prim_out D) (driver_out D)]
  exact eval_mux D inp s e hs g t
    (syncDelayEn_counter_eval D inp s e hs he t (g+1) (by omega))

/-- The same result for any netlist returned by the actual `syncDelay` generator. -/
theorem syncDelayEn_eval_generated (D : ℕ) (nl : Netlist SyncV)
    (hgen : syncDelay "sync_delay_en" D = .ok nl)
    (inp : ℕ → ℕ → Option TV) (s e : ℕ → Bool)
    (hs : ∀ u, inp 1 u = some (syncTV (s u)))
    (he : ∀ u, inp 2 u = some (syncTV (e u)))
    (t f : ℕ) (hf : 5*t+4 ≤ f) :
    nl.eval inp f t .out 1 = some (syncTV (syncOutputEn D s e t)) := by
  have h : nl = syncDelayEnDrawing D :=
    Except.ok.inj (hgen.symm.trans (syncDelayEn_eq D))
  subst nl
  exact syncDelayEn_eval D inp s e hs he t f hf

/-- Delay zero bypasses the counter and returns the current sync input. -/
theorem syncDelayEn_eval_zero (nl : Netlist SyncV)
    (hgen : syncDelay "sync_delay_en" 0 = .ok nl)
    (inp : ℕ → ℕ → Option TV) (s e : ℕ → Bool)
    (hs : ∀ u, inp 1 u = some (syncTV (s u)))
    (he : ∀ u, inp 2 u = some (syncTV (e u)))
    (t f : ℕ) (hf : 5*t+4 ≤ f) :
    nl.eval inp f t .out 1 = some (syncTV (s t)) := by
  rw [syncDelayEn_eval_generated 0 nl hgen inp s e hs he t f hf]
  rfl

/-- Before any input cycle has updated the counter, positive-delay output is low. -/
theorem syncDelayEn_eval_startup (D : ℕ) (hD : 0 < D) (nl : Netlist SyncV)
    (hgen : syncDelay "sync_delay_en" D = .ok nl)
    (inp : ℕ → ℕ → Option TV) (s e : ℕ → Bool)
    (hs : ∀ u, inp 1 u = some (syncTV (s u)))
    (he : ∀ u, inp 2 u = some (syncTV (e u)))
    (f : ℕ) (hf : 4 ≤ f) :
    nl.eval inp f 0 .out 1 = some (syncTV false) := by
  rw [syncDelayEn_eval_generated D nl hgen inp s e hs he 0 f (by omega)]
  simp [syncOutputEn, syncCountEn, show D ≠ 0 by omega]

/-- A low sync and low enable hold the count, including at one. -/
theorem syncCountEn_stall (D : ℕ) (s e : ℕ → Bool) (t : ℕ)
    (hs : s t = false) (he : e t = false) :
    syncCountEn D s e (t+1) = syncCountEn D s e t := by
  simp [syncCountEn, hs, he]

/-- The output can remain high for consecutive cycles while enable is low. -/
theorem syncDelayEn_stall_example (nl : Netlist SyncV)
    (hgen : syncDelay "sync_delay_en" 1 = .ok nl)
    (inp : ℕ → ℕ → Option TV)
    (hs : ∀ u, inp 1 u = some (syncTV (syncImpulse 0 u)))
    (he : ∀ u, inp 2 u = some (syncTV false))
    (f : ℕ) (hf : 14 ≤ f) :
    nl.eval inp f 1 .out 1 = some (syncTV true) ∧
      nl.eval inp f 2 .out 1 = some (syncTV true) := by
  constructor
  · rw [syncDelayEn_eval_generated 1 nl hgen inp (syncImpulse 0)
      (fun _ => false) hs he 1 f (by omega)]
    decide
  · rw [syncDelayEn_eval_generated 1 nl hgen inp (syncImpulse 0)
      (fun _ => false) hs he 2 f (by omega)]
    decide


end Casper.Blocks.SyncEn
