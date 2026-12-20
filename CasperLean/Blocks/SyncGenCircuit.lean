/- The actual drawing interpreter refines the independent sync_gen recurrence. -/
import CasperLean.Blocks.SyncGenPrimitives

namespace Casper.Blocks.SyncGen

open Casper.HW

/-- A representation relation; its four fields are independent specification data. -/
def representedCells (r : Regs) (pastManual : Word) (pastReset : Bool) : Cells
  | .counter => some (countTV r.q)
  | .comparison => some (bit r.bcmp)
  | .manualDelay => some (wordTV pastManual)
  | .outputDelay => some (bit pastReset)

def manualNow (x : Inputs) (pastManual : Word) : Bool :=
  lsb x.sync && !lsb pastManual

theorem drawing_primitive (c : CoreConfig) (n : Node) :
    (drawing c).prim n = some (primitive c n) := by
  cases n <;> rfl

theorem drawing_state_cells (n : Node) :
    (∃ cell, cellAt n = some cell) ↔
      n = .counter ∨ n = .compReg ∨ n = .manualDelay ∨ n = .outputDelay := by
  cases n <;> simp [cellAt]

theorem drawing_cell_identity (cell : Cell) : cellAt (cellNode cell) = some cell := by
  cases cell <;> rfl

/-- Primitive register/Delay classification agrees exactly with the scheduler. -/
theorem drawing_storage_exhaustive (c : CoreConfig) (n : Node) :
    (∃ cell, cellAt n = some cell) ↔
      (primitive c n).stateful = true ∨ 0 < (primitive c n).latency ∨
      (∃ latency retiming, primitive c n = .delay latency retiming ∧ 0 < latency) := by
  cases n <;> simp [cellAt, primitive, Prim.stateful, Prim.latency]

theorem comb_stored (c : CoreConfig) (x : Inputs) (st : Cells) (f : Nat) (cell : Cell) :
    comb c x st (f + 1) (cellNode cell) = st cell := by
  cases cell <;> rfl

theorem comb_sync (c : CoreConfig) (x : Inputs) (st : Cells) (f : Nat) :
    comb c x st (f + 1) .sync = some (wordTV x.sync) := rfl

theorem comb_selector (c : CoreConfig) (x : Inputs) (st : Cells) (f : Nat) :
    comb c x st (f + 1) .selector = some (wordTV x.syncPeriodSel) := rfl

theorem comb_variable (c : CoreConfig) (x : Inputs) (st : Cells) (f : Nat) :
    comb c x st (f + 1) .variable = some (wordTV x.syncPeriodVar) := rfl

theorem comb_constant (c : CoreConfig) (x : Inputs) (st : Cells) (f : Nat) :
    comb c x st (f + 1) .constant = some (constantTV c.rawConstant) := rfl

theorem comb_selectorSlice (c : CoreConfig) (x : Inputs) (st : Cells) (f : Nat) :
    comb c x st (f + 2) .selectorSlice = some (bit (lsb x.syncPeriodSel)) := by
  change (Prim.sliceL 1 0 true false).evalComb [wordTV x.syncPeriodSel] = _
  exact slice_word x.syncPeriodSel

theorem comb_mux (c : CoreConfig) (x : Inputs) (st : Cells) (f : Nat) :
    comb c x st (f + 3) .mux = some (thresholdTV c.rawConstant x) := by
  change (do
    let select ← (Prim.sliceL 1 0 true false).evalComb [wordTV x.syncPeriodSel]
    (Prim.mux 2 0).evalComb [select, constantTV c.rawConstant, wordTV x.syncPeriodVar]) = _
  rw [slice_word]
  exact mux_threshold c.rawConstant x

theorem comb_comparison (c : CoreConfig) (x : Inputs) (r : Regs)
    (past : Word) (oldReset : Bool) (f : Nat) :
    comb c x (representedCells r past oldReset) (f + 4) .comparison =
      some (bit (decide (threshold c.rawConstant x ≤ (r.q : Int)))) := by
  change (((comb c x (representedCells r past oldReset) (f + 3) .mux).bind fun th =>
    some [countTV r.q, th]).bind (Prim.relational "a>=b" 0).evalComb) = _
  rw [comb_mux]
  exact comparison_eval c.rawConstant x r.q

theorem comb_manualSlice (c : CoreConfig) (x : Inputs) (r : Regs)
    (past : Word) (oldReset : Bool) (f : Nat) :
    comb c x (representedCells r past oldReset) (f + 4) .manualSlice =
      some (bit (manualNow x past)) := by
  change (do
    let inverted ← (Prim.inverter 0).evalComb [wordTV x.sync]
    let edge ← (Prim.logical .nor 2 0).evalComb [inverted, wordTV past]
    (Prim.sliceL 1 0 true false).evalComb [edge]) = _
  exact manual_edge_slice x.sync past

theorem comb_resetOr (c : CoreConfig) (x : Inputs) (r : Regs)
    (past : Word) (oldReset : Bool) (f : Nat) :
    comb c x (representedCells r past oldReset) (f + 5) .resetOr =
      some (bit (r.bcmp || manualNow x past)) := by
  change (do
    let manual ← comb c x (representedCells r past oldReset) (f + 4) .manualSlice
    (Prim.logical .or 2 0).evalComb [bit r.bcmp, manual]) = _
  rw [comb_manualSlice]
  exact or_bits r.bcmp (manualNow x past)

theorem comb_outputOr (c : CoreConfig) (x : Inputs) (r : Regs)
    (past : Word) (oldReset : Bool) (f : Nat) :
    comb c x (representedCells r past oldReset) (f + 5) .outputOr =
      some (bit (r.bcmp || manualNow x past)) := by
  change (do
    let manual ← comb c x (representedCells r past oldReset) (f + 4) .manualSlice
    (Prim.logical .or 2 0).evalComb [bit r.bcmp, manual]) = _
  rw [comb_manualSlice]
  exact or_bits r.bcmp (manualNow x past)

theorem comb_outputInvert (c : CoreConfig) (x : Inputs) (r : Regs)
    (past : Word) (oldReset : Bool) (f : Nat) :
    comb c x (representedCells r past oldReset) (f + 6) .outputInvert =
      some (bit (!(r.bcmp || manualNow x past))) := by
  change (do
    let cause ← comb c x (representedCells r past oldReset) (f + 5) .outputOr
    (Prim.inverter 0).evalComb [cause]) = _
  rw [comb_outputOr]
  exact inverter_bit (r.bcmp || manualNow x past)

theorem comb_outputNor (c : CoreConfig) (x : Inputs) (r : Regs)
    (past : Word) (oldReset : Bool) (f : Nat) :
    comb c x (representedCells r past oldReset) (f + 7) .outputNor =
      some (bit ((r.bcmp || manualNow x past) && !oldReset)) := by
  change (do
    let inverted ← comb c x (representedCells r past oldReset) (f + 6) .outputInvert
    (Prim.logical .nor 2 0).evalComb [inverted, bit oldReset]) = _
  rw [comb_outputInvert]
  simp only [Option.bind_eq_bind, Option.bind_some, nor_bits]
  cases r.bcmp || manualNow x past <;> cases oldReset <;> rfl

theorem comb_output (c : CoreConfig) (x : Inputs) (r : Regs)
    (past : Word) (oldReset : Bool) (f : Nat) :
    comb c x (representedCells r past oldReset) (f + 8) .out =
      some (bit ((r.bcmp || manualNow x past) && !oldReset)) := by
  change (do
    let output ← comb c x (representedCells r past oldReset) (f + 7) .outputNor
    some output) = _
  rw [comb_outputNor]
  rfl

theorem comb_inhibit (c : CoreConfig) (x : Inputs) (r : Regs)
    (past : Word) (oldReset : Bool) (f : Nat) :
    comb c x (representedCells r past oldReset) (f + 6) .inhibit =
      some (bit ((r.bcmp || manualNow x past) &&
        decide (threshold c.rawConstant x < (r.q : Int)))) := by
  have hg : comb c x (representedCells r past oldReset) (f + 5) .overshoot =
      some (bit (decide (threshold c.rawConstant x < (r.q : Int)))) := by
    change (((comb c x (representedCells r past oldReset) (f + 1 + 3) .mux).bind fun th =>
      some [countTV r.q, th]).bind (Prim.relational "a>b" 0).evalComb) = _
    rw [comb_mux]
    exact overshoot_eval c.rawConstant x r.q
  change (do
    let ins ← [comb c x (representedCells r past oldReset) (f + 5) .resetOr,
        comb c x (representedCells r past oldReset) (f + 5) .overshoot].mapM id
    (Prim.logical .and 2 0).evalComb ins) = _
  rw [comb_resetOr, hg]
  exact inhibit_eval _ _

theorem advance_represented (c : CoreConfig) (x : Inputs) (r : Regs)
    (past : Word) (oldReset : Bool) :
    advance c x (representedCells r past oldReset) =
      representedCells (tick (threshold c.rawConstant x) (manualNow x past) r)
        x.sync (r.bcmp || manualNow x past) := by
  funext cell
  cases cell with
  | counter =>
    change (Prim.counter counterConfig).stepState (some (countTV r.q))
      [comb c x (representedCells r past oldReset) (5 + 5) .resetOr] = _
    rw [comb_resetOr]
    exact counter_step r.q (r.bcmp || manualNow x past)
  | comparison =>
    change (Prim.regRE true false 0).stepState (some (bit r.bcmp))
      [comb c x (representedCells r past oldReset) (6 + 4) .comparison,
       comb c x (representedCells r past oldReset) (4 + 6) .inhibit] = _
    rw [comb_comparison, comb_inhibit]
    exact compReg_step r.bcmp (decide (threshold c.rawConstant x ≤ (r.q : Int)))
      ((r.bcmp || manualNow x past) && decide (threshold c.rawConstant x < (r.q : Int)))
  | manualDelay => exact advance_manual_delay c x (representedCells r past oldReset)
  | outputDelay =>
    change comb c x (representedCells r past oldReset) (5 + 5) .outputOr = _
    exact comb_outputOr c x r past oldReset 5

def previousSync (xs : Nat → Inputs) : Nat → Word
  | 0 => ⟨0, modulus_pos⟩
  | t + 1 => (xs t).sync

theorem previousSync_lsb (xs : Nat → Inputs) (t : Nat) :
    lsb (previousSync xs t) = previous (fun u => lsb (xs u).sync) t := by
  cases t <;> rfl

theorem manualNow_previousSync (xs : Nat → Inputs) (t : Nat) :
    manualNow (xs t) (previousSync xs t) = manualEdges xs t := by
  simp only [manualNow, previousSync_lsb, manualEdges, rise]

/-- All four executable state cells, at every clock and for every legal input history. -/
theorem state_complete (c : CoreConfig) (xs : Nat → Inputs) (t : Nat) :
    cells c xs t = representedCells (specRegs c.rawConstant xs t)
      (previousSync xs t) (previous (specReset c.rawConstant xs) t) := by
  induction t with
  | zero => funext cell; cases cell <;> rfl
  | succ t ih =>
    rw [cells, ih, advance_represented, manualNow_previousSync]
    rfl

/-- Public executable output refines an independently defined recurrence. -/
theorem execute_complete (c : CoreConfig) (xs : Nat → Inputs) (t : Nat) :
    execute c xs t = some (bit (specPulse c.rawConstant xs t)) := by
  unfold execute
  rw [state_complete]
  change comb c (xs t)
    (representedCells (specRegs c.rawConstant xs t) (previousSync xs t)
      (previous (specReset c.rawConstant xs) t)) (2 + 8) .out = _
  rw [comb_output, manualNow_previousSync]
  rfl

theorem output_fuel_independence (c : CoreConfig) (xs : Nat → Inputs) (t f : Nat) :
    comb c (xs t) (cells c xs t) (f + 8) .out = execute c xs t := by
  rw [state_complete, comb_output, execute_complete, manualNow_previousSync]
  rfl

theorem execute_metadata (c : CoreConfig) (xs : Nat → Inputs) (t : Nat) :
    ∃ value, execute c xs t = some value ∧ value.ty = boolTy ∧
      value.bits = (if specPulse c.rawConstant xs t then 1 else 0) ∧
      value.val = (if specPulse c.rawConstant xs t then 1 else 0) := by
  refine ⟨bit (specPulse c.rawConstant xs t), execute_complete c xs t, rfl, rfl, ?_⟩
  exact bit_value _

theorem cells_present (c : CoreConfig) (xs : Nat → Inputs) (t : Nat) (cell : Cell) :
    ∃ value, cells c xs t cell = some value := by
  rw [state_complete]
  cases cell <;> exact ⟨_, rfl⟩

theorem zero_fuel_absent (c : CoreConfig) (x : Inputs) (st : Cells) (n : Node) :
    comb c x st 0 n = none := rfl

theorem run_shape (c : CoreConfig) (xs : Nat → Inputs) (T : Nat) :
    (run c xs T).size = 1 ∧ ((run c xs T)[0]!).size = T + 1 := by
  simp [run]

theorem run_contract (c : CoreConfig) (xs : Nat → Inputs) (T : Nat) :
    run c xs T = #[(List.range (T + 1)).toArray.map
      (fun t => some (bit (specPulse c.rawConstant xs t)))] := by
  have hfun : execute c xs = fun t => some (bit (specPulse c.rawConstant xs t)) := by
    funext t
    exact execute_complete c xs t
  simp only [run, hfun]

end Casper.Blocks.SyncGen
