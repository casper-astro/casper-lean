/- Exact programmed countdown semantics of the actual sync_delay_prog graph. -/
import CasperLean.Blocks.SyncDelayProofs
import CasperLean.Core.FixedProofs

namespace Casper.Blocks
open Casper.HW Casper.Fixed

/-- Actual static programmable drawing: the width parameter is MaxDelay in the mask. -/
def syncDelayProgDrawing (w : ℕ) : Netlist SyncV :=
  let blocks : List (SyncV × Prim) :=
    [(.inp,.inport 1),(.delay,.inport 2),
     (.c0,.constant {w := w} 1 "1"),(.c1,.constant {w := w} 0 "0"),
     (.counter,.counter {w := w,up := false,load := true,en := true}),
     (.logical,.logical .or 2 0),(.rel,.relational "a=b" 0),
     (.rel1,.relational "a!=b" 0),(.out,.outport 1)]
  let wires : List (Wire SyncV) :=
    [⟨.c0,1,.rel,1⟩,⟨.c1,1,.rel1,2⟩,⟨.counter,1,.rel,2⟩,⟨.counter,1,.rel1,1⟩,
     ⟨.inp,1,.counter,1⟩,⟨.inp,1,.logical,1⟩,⟨.rel1,1,.logical,2⟩,
     ⟨.delay,1,.counter,2⟩,⟨.logical,1,.counter,3⟩,⟨.rel,1,.out,1⟩]
  let name : SyncV → String
    | .inp => "sync" | .en => "en" | .delay => "delay"
    | .c0 => "Constant" | .c1 => "Constant1" | .c2 => "Constant2" | .c3 => "Constant3"
    | .counter => "Counter" | .logical => "Logical" | .logical1 => "Logical1"
    | .logical2 => "Logical2" | .mux => "Mux" | .rel => "Relational"
    | .rel1 => "Relational1" | .out => "sync_out" | .warn s => s!"warn period {s}"
  ⟨blocks,wires,name⟩

/-- The original generator returns the programmable drawing, without cleanup. -/
theorem syncDelayProg_eq (w : ℕ) :
    syncDelay "sync_delay_prog" w = .ok (syncDelayProgDrawing w) := by rfl

/-- Programmed loads use the actual counter's decoded, width-truncated value. -/
def syncProgLoad (w : ℕ) (v : TV) : ℕ := toBits w v.val

/-- State before sampling cycle t. A new sync reloads even during a countdown. -/
def syncProgCount (w : ℕ) (s : ℕ → Bool) (d : ℕ → TV) : ℕ → ℕ
  | 0 => 0
  | t+1 => if s t then syncProgLoad w (d t)
      else if syncProgCount w s d t ≠ 0 then syncProgCount w s d t - 1
      else syncProgCount w s d t

/-- The programmable variant has no bypass: only count=1 drives its output. -/
def syncProgOutput (w : ℕ) (s : ℕ → Bool) (d : ℕ → TV) (t : ℕ) : Bool :=
  decide (syncProgCount w s d t = 1)

theorem syncProgCount_lt (w : ℕ) (s : ℕ → Bool) (d : ℕ → TV) (t : ℕ) :
    syncProgCount w s d t < 2^w := by
  induction t with
  | zero => simp [syncProgCount]
  | succ t ih =>
    simp only [syncProgCount]
    split_ifs <;> first | exact toBits_lt w (d t).val | omega

private theorem prim_in (w : ℕ) :
    (syncDelayProgDrawing w).prim .inp = some (.inport 1) := by
  simp [syncDelayProgDrawing, Netlist.prim]
private theorem prim_counter (w : ℕ) :
    (syncDelayProgDrawing w).prim .counter =
      some (.counter {w := w, up := false, load := true, en := true}) := by
  simp [syncDelayProgDrawing, Netlist.prim]
private theorem prim_c0 (w : ℕ) :
    (syncDelayProgDrawing w).prim .c0 =
      some (.constant {w := w} 1 "1") := by
  simp [syncDelayProgDrawing, Netlist.prim]
private theorem prim_c1 (w : ℕ) :
    (syncDelayProgDrawing w).prim .c1 =
      some (.constant {w := w} 0 "0") := by
  simp [syncDelayProgDrawing, Netlist.prim]

private theorem prim_rel (w : ℕ) :
    (syncDelayProgDrawing w).prim .rel = some (.relational "a=b" 0) := by
  simp [syncDelayProgDrawing, Netlist.prim]
private theorem prim_rel1 (w : ℕ) :
    (syncDelayProgDrawing w).prim .rel1 = some (.relational "a!=b" 0) := by
  simp [syncDelayProgDrawing, Netlist.prim]
private theorem prim_logical (w : ℕ) :
    (syncDelayProgDrawing w).prim .logical = some (.logical .or 2 0) := by
  simp [syncDelayProgDrawing, Netlist.prim]

private theorem prim_out (w : ℕ) :
    (syncDelayProgDrawing w).prim .out = some (.outport 1) := by
  simp [syncDelayProgDrawing, Netlist.prim]

private theorem driver_counter1 (w : ℕ) :
    (syncDelayProgDrawing w).driver .counter 1 = some (.inp, 1) := by
  simp [syncDelayProgDrawing, Netlist.driver]
private theorem driver_counter2 (w : ℕ) :
    (syncDelayProgDrawing w).driver .counter 2 = some (.delay, 1) := by
  simp [syncDelayProgDrawing, Netlist.driver]
private theorem driver_counter3 (w : ℕ) :
    (syncDelayProgDrawing w).driver .counter 3 = some (.logical, 1) := by
  simp [syncDelayProgDrawing, Netlist.driver]
private theorem driver_rel1a (w : ℕ) :
    (syncDelayProgDrawing w).driver .rel1 1 = some (.counter, 1) := by
  simp [syncDelayProgDrawing, Netlist.driver]
private theorem driver_rel1b (w : ℕ) :
    (syncDelayProgDrawing w).driver .rel1 2 = some (.c1, 1) := by
  simp [syncDelayProgDrawing, Netlist.driver]
private theorem driver_logical1 (w : ℕ) :
    (syncDelayProgDrawing w).driver .logical 1 = some (.inp, 1) := by
  simp [syncDelayProgDrawing, Netlist.driver]
private theorem driver_logical2 (w : ℕ) :
    (syncDelayProgDrawing w).driver .logical 2 = some (.rel1, 1) := by
  simp [syncDelayProgDrawing, Netlist.driver]
private theorem driver_rel1 (w : ℕ) :
    (syncDelayProgDrawing w).driver .rel 1 = some (.c0, 1) := by
  simp [syncDelayProgDrawing, Netlist.driver]
private theorem driver_rel2 (w : ℕ) :
    (syncDelayProgDrawing w).driver .rel 2 = some (.counter, 1) := by
  simp [syncDelayProgDrawing, Netlist.driver]

private theorem driver_out (w : ℕ) :
    (syncDelayProgDrawing w).driver .out 1 = some (.rel, 1) := by
  simp [syncDelayProgDrawing, Netlist.driver]

private theorem eval_c1 (w : ℕ) (inp : ℕ → ℕ → Option TV) (f t : ℕ) :
    (syncDelayProgDrawing w).eval inp (f+1) t .c1 1 =
      some ⟨{w := w}, 0⟩ := by
  rw [(syncDelayProgDrawing w).eval_constant inp (prim_c1 w)]
  simp [fit, lo, hi, toBits]

private theorem eval_c0 (w : ℕ) (hw : 0 < w) (inp : ℕ → ℕ → Option TV) (f t : ℕ) :
    (syncDelayProgDrawing w).eval inp (f+1) t .c0 1 =
      some ⟨{w := w}, 1⟩ := by
  rw [(syncDelayProgDrawing w).eval_constant inp (prim_c0 w)]
  have hpow : (1 : ℤ) < 2 ^ w := by
    have hn : (1 : ℕ) < 2 ^ w := Nat.one_lt_pow (by omega) (by decide)
    exact_mod_cast hn
  have hfit : fit .saturate false (w) (1 : ℤ) = 1 := by
    simp [fit, lo, hi]
    omega
  simp [hfit, toBits, Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ 1) hpow]

private theorem eval_rel1 (w : ℕ) (inp : ℕ → ℕ → Option TV)
    (s : ℕ → Bool) (d : ℕ → TV) (_hs : ∀ u, inp 1 u = some (syncTV (s u)))
    (f t : ℕ)
    (hc : (syncDelayProgDrawing w).eval inp (f+1) t .counter 1 =
      some ⟨{w := w}, syncProgCount w s d t⟩) :
    (syncDelayProgDrawing w).eval inp (f+2) t .rel1 1 =
      some (syncTV (decide (syncProgCount w s d t ≠ 0))) := by
  rw [(syncDelayProgDrawing w).eval_binary0 inp (prim_rel1 w)
    (driver_rel1a w) (driver_rel1b w) rfl rfl rfl rfl
    (by intro n h; cases h)]
  rw [hc, eval_c1 w inp f t]
  simp [Prim.evalComb, syncTV, TV.val, ofBits]

private theorem eval_logical (w : ℕ) (inp : ℕ → ℕ → Option TV)
    (s : ℕ → Bool) (d : ℕ → TV) (hs : ∀ u, inp 1 u = some (syncTV (s u)))
    (f t : ℕ)
    (hc : (syncDelayProgDrawing w).eval inp (f+1) t .counter 1 =
      some ⟨{w := w}, syncProgCount w s d t⟩) :
    (syncDelayProgDrawing w).eval inp (f+3) t .logical 1 =
      some (syncTV (s t || decide (syncProgCount w s d t ≠ 0))) := by
  rw [(syncDelayProgDrawing w).eval_binary0 inp (prim_logical w)
    (driver_logical1 w) (driver_logical2 w) rfl rfl rfl rfl
    (by intro n h; cases h)]
  rw [(syncDelayProgDrawing w).eval_inport inp (prim_in w), hs,
    eval_rel1 w inp s d hs f t hc]
  cases hst : s t <;> by_cases hcnt : syncProgCount w s d t = 0 <;>
    simp [Prim.evalComb, syncTV, hcnt, List.range_succ, Bool.or]

private theorem eval_rel (w : ℕ) (hw : 0 < w) (inp : ℕ → ℕ → Option TV)
    (s : ℕ → Bool) (d : ℕ → TV) (f t : ℕ)
    (hc : (syncDelayProgDrawing w).eval inp (f+1) t .counter 1 =
      some ⟨{w := w}, syncProgCount w s d t⟩) :
    (syncDelayProgDrawing w).eval inp (f+2) t .rel 1 =
      some (syncTV (decide (syncProgCount w s d t = 1))) := by
  rw [(syncDelayProgDrawing w).eval_binary0 inp (prim_rel w)
    (driver_rel1 w) (driver_rel2 w) rfl rfl rfl rfl
    (by intro n h; cases h)]
  rw [eval_c0 w hw inp f t, hc]
  simp [Prim.evalComb, syncTV, TV.val, ofBits]
  norm_cast
  simp [eq_comm]

private theorem prim_delay (w : ℕ) :
    (syncDelayProgDrawing w).prim .delay = some (.inport 2) := by
  simp [syncDelayProgDrawing,Netlist.prim]

/-- Actual counter step under its generated load and enable wiring. -/
theorem syncDelayProg_counter_step (w c : ℕ) (hw : 0 < w) (hc : c < 2^w)
    (b : Bool) (v : TV) (hv : v.ty.bp = 0) :
    (Prim.counter {w := w,up := false,load := true,en := true}).stepState
      (some ⟨{w := w},c⟩)
      [some (syncTV b),some v,some (syncTV (b || decide (c ≠ 0)))] =
    some ⟨{w := w},if b then syncProgLoad w v else if c ≠ 0 then c-1 else c⟩ := by
  have hpow : 1 < 2^w := Nat.one_lt_pow (by omega) (by decide)
  have hmod (hz : c ≠ 0) : (c + 2^w - 1 % 2^w) % 2^w = c-1 := by
    have hcm : c-1 < 2^w := by omega
    rw [Nat.mod_eq_of_lt hpow]
    have he : c + 2^w - 1 = (c-1) + 2^w := by omega
    rw [he,Nat.add_mod_right,Nat.mod_eq_of_lt hcm]
  cases b <;> by_cases hz : c = 0 <;>
    simp [Prim.stepState,syncTV,hz,hv,syncProgLoad,hmod]

private theorem eval_counter_step (w : ℕ) (hw : 0 < w) (inp : ℕ → ℕ → Option TV)
    (s : ℕ → Bool) (d : ℕ → TV)
    (hs : ∀ u, inp 1 u = some (syncTV (s u)))
    (hd : ∀ u, inp 2 u = some (d u)) (hbp : ∀ u, (d u).ty.bp = 0)
    (f t : ℕ)
    (hlo : (syncDelayProgDrawing w).eval inp (f+1) t .counter 1 =
      some ⟨{w := w},syncProgCount w s d t⟩)
    (hhi : (syncDelayProgDrawing w).eval inp (f+3) t .counter 1 =
      some ⟨{w := w},syncProgCount w s d t⟩) :
    (syncDelayProgDrawing w).eval inp (f+4) (t+1) .counter 1 =
      some ⟨{w := w},syncProgCount w s d (t+1)⟩ := by
  rw [(syncDelayProgDrawing w).eval_counter_succ inp (prim_counter w)]
  have hlog := eval_logical w inp s d hs f t hlo
  have hin : (syncDelayProgDrawing w).eval inp (f+3) t .inp 1 =
      some (syncTV (s t)) := by
    rw [(syncDelayProgDrawing w).eval_inport inp (prim_in w),hs]
  have hdelay : (syncDelayProgDrawing w).eval inp (f+3) t .delay 1 = some (d t) := by
    rw [(syncDelayProgDrawing w).eval_inport inp (prim_delay w),hd]
  simp [Netlist.inputs,Prim.arity,driver_counter1,driver_counter2,driver_counter3,
    hhi,hin,hdelay,hlog,List.range_succ]
  simpa [syncProgCount,ne_eq,decide_not] using
    (syncDelayProg_counter_step w (syncProgCount w s d t) hw (syncProgCount_lt w s d t)
      (s t) (d t) (hbp t))

/-- Every cycle of the actual generated counter follows the programmed recurrence.
The explicit fuel budget traverses the relational/OR feedback between state updates. -/
theorem syncDelayProg_counter_eval (w : ℕ) (hw : 0 < w) (inp : ℕ → ℕ → Option TV)
    (s : ℕ → Bool) (d : ℕ → TV)
    (hs : ∀ u, inp 1 u = some (syncTV (s u)))
    (hd : ∀ u, inp 2 u = some (d u)) (hbp : ∀ u, (d u).ty.bp = 0) :
    ∀ t f, 4*t+1 ≤ f →
      (syncDelayProgDrawing w).eval inp f t .counter 1 =
        some ⟨{w := w},syncProgCount w s d t⟩ := by
  intro t
  induction t with
  | zero =>
    intro f hf
    obtain ⟨g,rfl⟩ : ∃ g, f = g+1 := ⟨f-1,by omega⟩
    rw [(syncDelayProgDrawing w).eval_counter_zero inp (prim_counter w)]
    simp [syncProgCount]
  | succ t ih =>
    intro f hf
    obtain ⟨g,rfl⟩ : ∃ g, f = g+4 := ⟨f-4,by omega⟩
    exact eval_counter_step w hw inp s d hs hd hbp g t
      (ih (g+1) (by omega)) (ih (g+3) (by omega))

/-- Actual output evaluation, with no bypass when the programmed load is zero. -/
theorem syncDelayProg_eval (w : ℕ) (hw : 0 < w) (inp : ℕ → ℕ → Option TV)
    (s : ℕ → Bool) (d : ℕ → TV)
    (hs : ∀ u, inp 1 u = some (syncTV (s u)))
    (hd : ∀ u, inp 2 u = some (d u)) (hbp : ∀ u, (d u).ty.bp = 0)
    (t f : ℕ) (hf : 4*t+3 ≤ f) :
    (syncDelayProgDrawing w).eval inp f t .out 1 = some (syncTV (syncProgOutput w s d t)) := by
  obtain ⟨g,rfl⟩ : ∃ g, f = g+3 := ⟨f-3,by omega⟩
  rw [(syncDelayProgDrawing w).eval_outport inp (prim_out w) (driver_out w)]
  exact eval_rel w hw inp s d g t
    (syncDelayProg_counter_eval w hw inp s d hs hd hbp t (g+1) (by omega))

/-- Generator-linked counter contract for arbitrary present integer programming streams. -/
theorem syncDelayProg_counter_eval_generated (w : ℕ) (hw : 0 < w) (nl : Netlist SyncV)
    (hgen : syncDelay "sync_delay_prog" w = .ok nl)
    (inp : ℕ → ℕ → Option TV) (s : ℕ → Bool) (d : ℕ → TV)
    (hs : ∀ u, inp 1 u = some (syncTV (s u)))
    (hd : ∀ u, inp 2 u = some (d u)) (hbp : ∀ u, (d u).ty.bp = 0)
    (t f : ℕ) (hf : 4*t+1 ≤ f) :
    nl.eval inp f t .counter 1 = some ⟨{w := w},syncProgCount w s d t⟩ := by
  rw [syncDelayProg_eq] at hgen
  cases Except.ok.inj hgen
  exact syncDelayProg_counter_eval w hw inp s d hs hd hbp t f hf

/-- Generator-linked all-cycle programmed pulse contract. -/
theorem syncDelayProg_eval_generated (w : ℕ) (hw : 0 < w) (nl : Netlist SyncV)
    (hgen : syncDelay "sync_delay_prog" w = .ok nl)
    (inp : ℕ → ℕ → Option TV) (s : ℕ → Bool) (d : ℕ → TV)
    (hs : ∀ u, inp 1 u = some (syncTV (s u)))
    (hd : ∀ u, inp 2 u = some (d u)) (hbp : ∀ u, (d u).ty.bp = 0)
    (t f : ℕ) (hf : 4*t+3 ≤ f) :
    nl.eval inp f t .out 1 = some (syncTV (syncProgOutput w s d t)) := by
  rw [syncDelayProg_eq] at hgen
  cases Except.ok.inj hgen
  exact syncDelayProg_eval w hw inp s d hs hd hbp t f hf

/-- Successful actual generation together with the all-cycle recurrence semantics. -/
theorem syncDelayProg_correct (w : ℕ) (hw : 0 < w)
    (inp : ℕ → ℕ → Option TV) (s : ℕ → Bool) (d : ℕ → TV)
    (hs : ∀ u, inp 1 u = some (syncTV (s u)))
    (hd : ∀ u, inp 2 u = some (d u)) (hbp : ∀ u, (d u).ty.bp = 0) :
    ∃ nl, syncDelay "sync_delay_prog" w = .ok nl ∧
      ∀ t f, 4*t+3 ≤ f → nl.eval inp f t .out 1 = some (syncTV (syncProgOutput w s d t)) :=
  ⟨syncDelayProgDrawing w,syncDelayProg_eq w,syncDelayProg_eval w hw inp s d hs hd hbp⟩

/-- A sync reload wins over every outstanding countdown. -/
theorem syncProgCount_load (w : ℕ) (s : ℕ → Bool) (d : ℕ → TV) (t : ℕ)
    (hs : s t = true) : syncProgCount w s d (t+1) = syncProgLoad w (d t) := by
  simp [syncProgCount,hs]

/-- Without sync the counter decrements, stopping at zero. -/
theorem syncProgCount_decrement (w : ℕ) (s : ℕ → Bool) (d : ℕ → TV) (t : ℕ)
    (hs : s t = false) : syncProgCount w s d (t+1) = syncProgCount w s d t - 1 := by
  simp only [syncProgCount,hs,Bool.false_eq_true,↓reduceIte]
  split_ifs <;> omega

/-- Unsigned integer programming is reduced modulo the counter width. -/
theorem syncProgLoad_unsigned (w vwidth D : ℕ) :
    syncProgLoad w ⟨{w := vwidth},D⟩ = D % 2^w := by
  simp only [syncProgLoad,TV.val,ofBits,Bool.false_eq_true,toBits]
  norm_cast

/-- A single sync samples only that cycle's programmed value; later changes do not reload. -/
theorem syncProgCount_impulse (w t0 t : ℕ) (d : ℕ → TV) :
    syncProgCount w (syncImpulse t0) d t =
      if t ≤ t0 then 0 else syncProgLoad w (d t0) - (t-(t0+1)) := by
  induction t with
  | zero => simp [syncProgCount]
  | succ t ih =>
    rw [syncProgCount,ih]
    by_cases he : t = t0
    · subst t
      simp [syncImpulse]
    · by_cases hlt : t < t0
      · have : t+1 ≤ t0 := by omega
        have hnot : ¬ t0 < t := by omega
        simp [syncImpulse,he,this,hnot]
      · have hgt : t0 < t := by omega
        have hnext : t0 < t+1 := by omega
        simp only [syncImpulse,he,decide_false,Bool.false_eq_true,↓reduceIte]
        split_ifs <;> omega

/-- A positive sampled load produces one isolated pulse after that many cycles. -/
theorem syncProgOutput_impulse (w t0 t : ℕ) (d : ℕ → TV)
    (hd : 0 < syncProgLoad w (d t0)) :
    syncProgOutput w (syncImpulse t0) d t = decide (t = t0 + syncProgLoad w (d t0)) := by
  rw [syncProgOutput,syncProgCount_impulse]
  by_cases ht : t ≤ t0
  · simp [ht]
    omega
  · simp [ht]
    by_cases he : syncProgLoad w (d t0) - (t-(t0+1)) = 1 <;> simp [he]
    all_goals omega

/-- F7: an isolated sync with a zero sampled load is lost; there is no bypass. -/
theorem syncProgOutput_impulse_zero (w t0 t : ℕ) (d : ℕ → TV)
    (hd : syncProgLoad w (d t0) = 0) : syncProgOutput w (syncImpulse t0) d t = false := by
  simp [syncProgOutput,syncProgCount_impulse,hd]

/-- Startup output is low even if the sync input is high at the initial cycle. -/
theorem syncDelayProg_eval_startup (w : ℕ) (hw : 0 < w) (nl : Netlist SyncV)
    (hgen : syncDelay "sync_delay_prog" w = .ok nl)
    (inp : ℕ → ℕ → Option TV) (s : ℕ → Bool) (d : ℕ → TV)
    (hs : ∀ u, inp 1 u = some (syncTV (s u)))
    (hd : ∀ u, inp 2 u = some (d u)) (hbp : ∀ u, (d u).ty.bp = 0)
    (f : ℕ) (hf : 3 ≤ f) : nl.eval inp f 0 .out 1 = some (syncTV false) := by
  rw [syncDelayProg_eval_generated w hw nl hgen inp s d hs hd hbp 0 f (by omega)]
  rfl

/-- The actual generated graph delays an isolated sync by the sampled positive load. -/
theorem syncDelayProg_eval_impulse (w : ℕ) (hw : 0 < w) (nl : Netlist SyncV)
    (hgen : syncDelay "sync_delay_prog" w = .ok nl)
    (inp : ℕ → ℕ → Option TV) (t0 : ℕ) (d : ℕ → TV)
    (hs : ∀ u, inp 1 u = some (syncTV (syncImpulse t0 u)))
    (hd : ∀ u, inp 2 u = some (d u)) (hbp : ∀ u, (d u).ty.bp = 0)
    (hload : 0 < syncProgLoad w (d t0)) (t f : ℕ) (hf : 4*t+3 ≤ f) :
    nl.eval inp f t .out 1 = some (syncTV (decide (t = t0 + syncProgLoad w (d t0)))) := by
  rw [syncDelayProg_eval_generated w hw nl hgen inp (syncImpulse t0) d hs hd hbp t f hf,
    syncProgOutput_impulse w t0 t d hload]

/-- F7 on the generated graph: a zero-loaded isolated sync never appears at output. -/
theorem syncDelayProg_eval_zero_defect (w : ℕ) (hw : 0 < w) (nl : Netlist SyncV)
    (hgen : syncDelay "sync_delay_prog" w = .ok nl)
    (inp : ℕ → ℕ → Option TV) (t0 : ℕ) (d : ℕ → TV)
    (hs : ∀ u, inp 1 u = some (syncTV (syncImpulse t0 u)))
    (hd : ∀ u, inp 2 u = some (d u)) (hbp : ∀ u, (d u).ty.bp = 0)
    (hload : syncProgLoad w (d t0) = 0) (t f : ℕ) (hf : 4*t+3 ≤ f) :
    nl.eval inp f t .out 1 = some (syncTV false) := by
  rw [syncDelayProg_eval_generated w hw nl hgen inp (syncImpulse t0) d hs hd hbp t f hf,
    syncProgOutput_impulse_zero w t0 t d hload]

/-- A supported unsigned delay `0 < D < 2^w` gives the expected isolated pulse. -/
theorem syncDelayProg_eval_impulse_unsigned (w : ℕ) (hw : 0 < w) (nl : Netlist SyncV)
    (hgen : syncDelay "sync_delay_prog" w = .ok nl)
    (inp : ℕ → ℕ → Option TV) (t0 : ℕ) (d : ℕ → TV) (D vwidth : ℕ)
    (hD : 0 < D) (hfit : D < 2^w) (hprogram : d t0 = ⟨{w := vwidth},D⟩)
    (hs : ∀ u, inp 1 u = some (syncTV (syncImpulse t0 u)))
    (hd : ∀ u, inp 2 u = some (d u)) (hbp : ∀ u, (d u).ty.bp = 0)
    (t f : ℕ) (hf : 4*t+3 ≤ f) :
    nl.eval inp f t .out 1 = some (syncTV (decide (t = t0+D))) := by
  have hload : syncProgLoad w (d t0) = D := by
    rw [hprogram,syncProgLoad_unsigned,Nat.mod_eq_of_lt hfit]
  simpa [hload] using syncDelayProg_eval_impulse w hw nl hgen inp t0 d hs hd hbp
    (by omega) t f hf

/-- The actual counter enable wire is sync OR nonzero count. There is no external enable. -/
theorem syncDelayProg_enable_eval_generated (w : ℕ) (hw : 0 < w) (nl : Netlist SyncV)
    (hgen : syncDelay "sync_delay_prog" w = .ok nl)
    (inp : ℕ → ℕ → Option TV) (s : ℕ → Bool) (d : ℕ → TV)
    (hs : ∀ u, inp 1 u = some (syncTV (s u)))
    (hd : ∀ u, inp 2 u = some (d u)) (hbp : ∀ u, (d u).ty.bp = 0)
    (t f : ℕ) (hf : 4*t+3 ≤ f) :
    nl.eval inp f t .logical 1 =
      some (syncTV (s t || decide (syncProgCount w s d t ≠ 0))) := by
  rw [syncDelayProg_eq] at hgen
  cases Except.ok.inj hgen
  obtain ⟨g,rfl⟩ : ∃ g, f = g+3 := ⟨f-3,by omega⟩
  exact eval_logical w inp s d hs g t
    (syncDelayProg_counter_eval w hw inp s d hs hd hbp t (g+1) (by omega))

/-- Reloading replaces an unfinished countdown with the current programmed value. -/
theorem syncDelayProg_eval_reload (w : ℕ) (hw : 0 < w) (nl : Netlist SyncV)
    (hgen : syncDelay "sync_delay_prog" w = .ok nl)
    (inp : ℕ → ℕ → Option TV) (s : ℕ → Bool) (d : ℕ → TV)
    (hs : ∀ u, inp 1 u = some (syncTV (s u)))
    (hd : ∀ u, inp 2 u = some (d u)) (hbp : ∀ u, (d u).ty.bp = 0)
    (t f : ℕ) (hf : 4*(t+1)+1 ≤ f) (hload : s t = true) :
    nl.eval inp f (t+1) .counter 1 = some ⟨{w := w},syncProgLoad w (d t)⟩ := by
  rw [syncDelayProg_counter_eval_generated w hw nl hgen inp s d hs hd hbp (t+1) f hf,
    syncProgCount_load w s d t hload]

/-- With no sync, one cycle decrements the state and saturates at zero. -/
theorem syncDelayProg_eval_decrement (w : ℕ) (hw : 0 < w) (nl : Netlist SyncV)
    (hgen : syncDelay "sync_delay_prog" w = .ok nl)
    (inp : ℕ → ℕ → Option TV) (s : ℕ → Bool) (d : ℕ → TV)
    (hs : ∀ u, inp 1 u = some (syncTV (s u)))
    (hd : ∀ u, inp 2 u = some (d u)) (hbp : ∀ u, (d u).ty.bp = 0)
    (t f : ℕ) (hf : 4*(t+1)+1 ≤ f) (hload : s t = false) :
    nl.eval inp f (t+1) .counter 1 = some ⟨{w := w},syncProgCount w s d t-1⟩ := by
  rw [syncDelayProg_counter_eval_generated w hw nl hgen inp s d hs hd hbp (t+1) f hf,
    syncProgCount_decrement w s d t hload]

end Casper.Blocks
