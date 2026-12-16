/-
  Complete public contract for `casper_library_misc/stopwatch` (SID 272),
  bridging actual recursive `Netlist.eval`, actual optimized `Netlist.run`,
  and `Netlist.out` to the independent Boolean and declarative specifications.
-/
import CasperLean.Blocks.StopwatchRun
import CasperLean.Blocks.StopwatchHistory

namespace Casper.Blocks.Stopwatch
open Casper.HW

/-! ## Public observation helpers and constructive input families -/

/-- Boolean observation of the actual `Logical` AND gate (`Counter1.en`). -/
def observedRunning (inp : ℕ → ℕ → Option TV) (t : ℕ) : Bool :=
  decide (drawing.eval inp (fuel t) t .logical 1 = some (bit true))

/-- Active-clock identities since the most recent reset, observed from actual execution. -/
def observedSinceResetClocks (start stop reset : ℕ → Bool) : ℕ → List ℕ
  | 0 => []
  | t + 1 =>
    if reset t then []
    else if observedRunning (booleanInputs start stop reset) t then
      observedSinceResetClocks start stop reset t ++ [t]
    else observedSinceResetClocks start stop reset t

/-- Single start pulse at cycle 0. -/
def elapsedStart (t : ℕ) : Bool := decide (t = 0)

/-- Single stop pulse at cycle `d`. -/
def elapsedStop (d t : ℕ) : Bool := decide (t = d)

/-! ## Boolean bridge from word-level contract to 1-bit `running` and `count` -/

theorem boolean_wordReg1 (start reset : ℕ → Bool) (t : ℕ) :
    wordReg1 (fun u => some (bit (start u))) (fun u => some (bit (reset u))) t =
      some (reg1Bool start reset t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [wordReg1, ih, reg1Bool, Option.bind_eq_bind, Option.bind_some, low_bit]

theorem boolean_wordReg3 (start stop reset : ℕ → Bool) (t : ℕ) :
    wordReg3 (fun u => some (bit (start u))) (fun u => some (bit (stop u)))
        (fun u => some (bit (reset u))) t =
      some (reg3Bool start stop reset t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [wordReg3, ih, reg3Bool, orLow, Option.bind_eq_bind, Option.bind_some,
      bit_type, ite_true, boolTy, Nat.one_ne_zero, ite_false, low_bit]

theorem boolean_wordEnable (start stop reset : ℕ → Bool) (t : ℕ) :
    wordEnable (fun u => some (bit (start u))) (fun u => some (bit (stop u)))
        (fun u => some (bit (reset u))) t =
      some (running start stop reset t) := by
  simp only [wordEnable, boolean_wordReg3, boolean_wordReg1, Option.bind_eq_bind,
    Option.bind_some, boolean_reg_bisim]

theorem boolean_wordCount (start stop reset : ℕ → Bool) (t : ℕ) :
    wordCount (fun u => some (bit (start u))) (fun u => some (bit (stop u)))
        (fun u => some (bit (reset u))) t =
      some (count start stop reset t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [wordCount, ih, boolean_wordEnable, count, Option.bind_eq_bind,
      Option.bind_some, low_bit]

private theorem booleanInputs_port1 (start stop reset : ℕ → Bool) :
    booleanInputs start stop reset 1 = fun u => some (bit (start u)) := by
  funext u; simp [booleanInputs]

private theorem booleanInputs_port2 (start stop reset : ℕ → Bool) :
    booleanInputs start stop reset 2 = fun u => some (bit (stop u)) := by
  funext u; simp [booleanInputs]

private theorem booleanInputs_port3 (start stop reset : ℕ → Bool) :
    booleanInputs start stop reset 3 = fun u => some (bit (reset u)) := by
  funext u; simp [booleanInputs]

/-! ## Complete Boolean contracts on `execute`, `run`, `Netlist.run`, and `Netlist.out` -/

theorem boolean_contract (start stop reset : ℕ → Bool) (t : ℕ) :
    execute (booleanInputs start stop reset) t =
      some (countWord (count start stop reset t)) := by
  rw [execute_contract, booleanInputs_port1, booleanInputs_port2, booleanInputs_port3]
  simp [WordContract, boolean_wordCount]

theorem boolean_run_contract (start stop reset : ℕ → Bool) (T t : ℕ) (ht : t ≤ T) :
    (((run (booleanInputs start stop reset) T)[0]?.bind (·[t]?)).getD none) =
      some (countWord (count start stop reset t)) := by
  simp [run, show t < T + 1 by omega, boolean_contract]

theorem boolean_netlist_run_contract (start stop reset : ℕ → Bool) (T t : ℕ) (ht : t ≤ T) :
    (((drawing.run (booleanStreams start stop reset T) T)[0]?.bind (·[t]?)).getD none) =
      some (countWord (count start stop reset t)) := by
  rw [netlist_run_contract _ T t ht]
  have h1 : ∀ u < t,
      (((booleanStreams start stop reset T)[0]?.bind (·[u]?)).getD none) =
        some (bit (start u)) := by
    intro u hu; simp [booleanStreams, show u < T + 1 by omega]
  have h2 : ∀ u < t,
      (((booleanStreams start stop reset T)[1]?.bind (·[u]?)).getD none) =
        some (bit (stop u)) := by
    intro u hu; simp [booleanStreams, show u < T + 1 by omega]
  have h3 : ∀ u < t,
      (((booleanStreams start stop reset T)[2]?.bind (·[u]?)).getD none) =
        some (bit (reset u)) := by
    intro u hu; simp [booleanStreams, show u < T + 1 by omega]
  have hpre :
      wordCount
        (fun u => ((booleanStreams start stop reset T)[0]?.bind (·[u]?)).getD none)
        (fun u => ((booleanStreams start stop reset T)[1]?.bind (·[u]?)).getD none)
        (fun u => ((booleanStreams start stop reset T)[2]?.bind (·[u]?)).getD none) t =
      wordCount (fun u => some (bit (start u))) (fun u => some (bit (stop u)))
        (fun u => some (bit (reset u))) t := by
    clear ht
    induction t with
    | zero => rfl
    | succ t ih =>
      have ih' := ih (fun u hu => h1 u (by omega)) (fun u hu => h2 u (by omega))
        (fun u hu => h3 u (by omega))
      have hr1 : ∀ m ≤ t,
          wordReg1
            (fun u => ((booleanStreams start stop reset T)[0]?.bind (·[u]?)).getD none)
            (fun u => ((booleanStreams start stop reset T)[2]?.bind (·[u]?)).getD none) m =
          wordReg1 (fun u => some (bit (start u))) (fun u => some (bit (reset u))) m := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ihm =>
          simp only [wordReg1, ihm (by omega), h1 m (by omega), h3 m (by omega)]
      have hr3 : ∀ m ≤ t,
          wordReg3
            (fun u => ((booleanStreams start stop reset T)[0]?.bind (·[u]?)).getD none)
            (fun u => ((booleanStreams start stop reset T)[1]?.bind (·[u]?)).getD none)
            (fun u => ((booleanStreams start stop reset T)[2]?.bind (·[u]?)).getD none) m =
          wordReg3 (fun u => some (bit (start u))) (fun u => some (bit (stop u)))
            (fun u => some (bit (reset u))) m := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ihm =>
          simp only [wordReg3, ihm (by omega), h1 m (by omega), h2 m (by omega), h3 m (by omega)]
      simp only [wordCount, wordEnable, ih', hr1 t (Nat.le_refl _), hr3 t (Nat.le_refl _),
        h3 t (Nat.lt_succ_self _)]
  simp only [WordContract, hpre, boolean_wordCount, Option.map_some]

theorem boolean_netlist_out_contract (start stop reset : ℕ → Bool) (f_out t : ℕ) :
    drawing.out (booleanInputs start stop reset) f_out 1 t =
      some (countWord (count start stop reset t)) := by
  rw [netlist_out_eq_eval _ f_out (fuel t) t (Nat.le_refl _)]
  exact boolean_contract start stop reset t

theorem initialization (inp : ℕ → ℕ → Option TV) (start stop reset : ℕ → Bool) :
    execute inp 0 = some (countWord 0) ∧
    execute (booleanInputs start stop reset) 1 = some (countWord 0) := by
  refine ⟨by rw [execute_contract]; rfl, ?_⟩
  rw [boolean_contract]
  simp [count, running]

theorem execute_metadata (inp : ℕ → ℕ → Option TV) (t : ℕ) (v : TV)
    (h : execute inp t = some v) :
    v.ty = countTy ∧ v.bits < 2 ^ 32 ∧ v.val = (v.bits : ℤ) := by
  rw [execute_contract] at h
  unfold WordContract at h
  cases hc : wordCount (inp 1) (inp 2) (inp 3) t with
  | none => simp [hc] at h
  | some c =>
    simp [hc] at h
    subst h
    exact ⟨rfl, countWord_canonical c, countWord_val c⟩

/-! ## Numerical, interval, wrap-around, hold, resume, and reset contracts -/

theorem execute_elapsed_mod (start stop reset : ℕ → Bool) (t_start t_stop : ℕ)
    (hord : t_start < t_stop) (hst : start t_start = true) (hsp : stop t_stop = true)
    (hnosp : ∀ k, t_start ≤ k → k < t_stop → stop k = false)
    (hnor : ∀ k, t_start ≤ k → k ≤ t_stop → reset k = false) :
    execute (booleanInputs start stop reset) (t_stop + 1) =
      some (countWord (count start stop reset (t_start + 1) + (t_stop - t_start))) := by
  obtain ⟨-, hc⟩ := elapsed_interval start stop reset t_start t_stop hord hst hsp hnosp hnor
  rw [boolean_contract, hc, countWord_mod]

theorem execute_elapsed_exact (start stop reset : ℕ → Bool) (t_start t_stop : ℕ)
    (hord : t_start < t_stop) (hst : start t_start = true) (hsp : stop t_stop = true)
    (hnosp : ∀ k, t_start ≤ k → k < t_stop → stop k = false)
    (hnor : ∀ k, t_start ≤ k → k ≤ t_stop → reset k = false)
    (hzero : count start stop reset (t_start + 1) = 0)
    (hsmall : t_stop - t_start < 2 ^ 32) :
    execute (booleanInputs start stop reset) (t_stop + 1) =
      some ⟨countTy, t_stop - t_start⟩ := by
  obtain ⟨-, hc⟩ :=
    elapsed_interval_exact start stop reset t_start t_stop hord hst hsp hnosp hnor hzero hsmall
  rw [boolean_contract, hc]
  simp only [countWord, Nat.mod_eq_of_lt hsmall]

theorem execute_wrap_around (start stop reset : ℕ → Bool) (t_start : ℕ)
    (hst : start t_start = true) (hsp : stop (t_start + 2 ^ 32) = true)
    (hnosp : ∀ k, t_start ≤ k → k < t_start + 2 ^ 32 → stop k = false)
    (hnor : ∀ k, t_start ≤ k → k ≤ t_start + 2 ^ 32 → reset k = false)
    (hzero : count start stop reset (t_start + 1) = 0) :
    execute (booleanInputs start stop reset) (t_start + 2 ^ 32) =
      some ⟨countTy, 2 ^ 32 - 1⟩ ∧
    execute (booleanInputs start stop reset) (t_start + 2 ^ 32 + 1) =
      some ⟨countTy, 0⟩ := by
  obtain ⟨hmax, hwrap, -⟩ := wrap_around_exact start stop reset t_start hst hsp hnosp hnor hzero
  refine ⟨?_, ?_⟩
  · rw [boolean_contract, hmax]
    simp [countWord]
  · rw [boolean_contract, hwrap]
    simp [countWord]

theorem execute_resume_without_reset (start stop reset : ℕ → Bool) (t1 t2 t3 t4 : ℕ)
    (h12 : t1 < t2) (h23 : t2 < t3) (h34 : t3 < t4)
    (hst1 : start t1 = true) (hsp2 : stop t2 = true)
    (hst3 : start t3 = true) (hsp4 : stop t4 = true)
    (hnosp1 : ∀ k, t1 ≤ k → k < t2 → stop k = false)
    (hnost_mid : ∀ k, t2 < k → k < t3 → start k = false)
    (hnosp2 : ∀ k, t3 ≤ k → k < t4 → stop k = false)
    (hnor : ∀ k, t1 ≤ k → k ≤ t4 → reset k = false) :
    execute (booleanInputs start stop reset) (t4 + 1) =
      some (countWord (count start stop reset (t1 + 1) + (t2 - t1) + (t4 - t3))) := by
  obtain ⟨-, hc⟩ := resume_without_reset start stop reset t1 t2 t3 t4
    h12 h23 h34 hst1 hsp2 hst3 hsp4 hnosp1 hnost_mid hnosp2 hnor
  rw [boolean_contract, hc, countWord_mod]

theorem execute_mid_count_reset (start stop reset : ℕ → Bool) (t_rst k : ℕ)
    (hr : reset t_rst = true)
    (hnost : ∀ u, t_rst + 1 ≤ u → u < t_rst + 1 + k → start u = false) :
    ∀ d, d ≤ k → execute (booleanInputs start stop reset) (t_rst + 1 + d) =
      some (countWord 0) := by
  intro d hd
  rw [boolean_contract, (mid_count_reset start stop reset t_rst k hr hnost d hd).2]

theorem execute_hold_after_stop (start stop reset : ℕ → Bool) (t_stop k : ℕ)
    (hsp : stop t_stop = true)
    (hnost : ∀ u, t_stop + 1 ≤ u → u < t_stop + 1 + k → start u = false)
    (hnor : ∀ u, t_stop + 1 ≤ u → u < t_stop + 1 + k → reset u = false) :
    ∀ d, d ≤ k → execute (booleanInputs start stop reset) (t_stop + 1 + d) =
      execute (booleanInputs start stop reset) (t_stop + 1) := by
  intro d hd
  have hrun := stop_priority start stop reset t_stop hsp
  rw [boolean_contract, boolean_contract,
    (hold_while_stopped start stop reset (t_stop + 1) k hrun hnost hnor d hd).2]

/-! ## Timing and latency contracts on actual execution -/

theorem start_latency_exact (start stop reset : ℕ → Bool) (t0 : ℕ)
    (hidle : running start stop reset t0 = false)
    (hst : start t0 = true) (hsp : stop t0 = false)
    (hr0 : reset t0 = false) (hr1 : reset (t0 + 1) = false) :
    execute (booleanInputs start stop reset) (t0 + 1) =
      execute (booleanInputs start stop reset) t0 ∧
    execute (booleanInputs start stop reset) (t0 + 2) =
      some (countWord (count start stop reset t0 + 1)) := by
  have hc1 : count start stop reset (t0 + 1) = count start stop reset t0 :=
    stopped_holds_count start stop reset t0 hidle hr0
  have hrun1 : running start stop reset (t0 + 1) = true :=
    start_enables start stop reset t0 hst hsp hr0
  have hc2 : count start stop reset (t0 + 2) = (count start stop reset t0 + 1) % 2 ^ 32 := by
    have := running_increments_count start stop reset (t0 + 1) hrun1 hr1
    rw [hc1] at this
    exact this
  refine ⟨by rw [boolean_contract, boolean_contract, hc1], ?_⟩
  rw [boolean_contract, hc2, countWord_mod]

theorem stop_latency_exact (start stop reset : ℕ → Bool) (t0 : ℕ)
    (hrun : running start stop reset t0 = true)
    (hsp : stop t0 = true) (hr0 : reset t0 = false) (hr1 : reset (t0 + 1) = false) :
    execute (booleanInputs start stop reset) (t0 + 1) =
      some (countWord (count start stop reset t0 + 1)) ∧
    execute (booleanInputs start stop reset) (t0 + 2) =
      execute (booleanInputs start stop reset) (t0 + 1) := by
  have hc1 := running_increments_count start stop reset t0 hrun hr0
  have hstop1 := stop_priority start stop reset t0 hsp
  have hc2 := stopped_holds_count start stop reset (t0 + 1) hstop1 hr1
  refine ⟨by rw [boolean_contract, hc1, countWord_mod],
    by rw [boolean_contract, boolean_contract, hc2]⟩

theorem reset_synchronous_latency (start stop reset : ℕ → Bool) (t0 : ℕ)
    (hr : reset t0 = true) :
    execute (booleanInputs start stop reset) (t0 + 1) = some (countWord 0) ∧
    execute (booleanInputs start stop reset) (t0 + 2) = some (countWord 0) := by
  obtain ⟨-, h1, h2⟩ := reset_priority start stop reset t0 hr
  exact ⟨by rw [boolean_contract, h1], by rw [boolean_contract, h2]⟩

/-! ## Simultaneous control priority matrix & 4-state register reachability -/

theorem simultaneous_reset_beats_start (start stop reset : ℕ → Bool) (t0 : ℕ)
    (hst : start t0 = true) (hr : reset t0 = true) :
    drawing.eval (booleanInputs start stop reset) (fuel (t0 + 1)) (t0 + 1) .reg1 1 =
      some (bit false) ∧
    drawing.eval (booleanInputs start stop reset) (fuel (t0 + 1)) (t0 + 1) .logical 1 =
      some (bit false) ∧
    execute (booleanInputs start stop reset) (t0 + 1) = some (countWord 0) ∧
    execute (booleanInputs start stop reset) (t0 + 2) = some (countWord 0) := by
  have _ := hst
  refine ⟨?_, ?_, ?_⟩
  · rw [reg1_contract _ (t0 + 1) (fuel (t0 + 1)) (by dsimp [fuel]; omega),
      booleanInputs_port1, booleanInputs_port3, boolean_wordReg1]
    simp [reg1Bool, hr]
  · rw [logical_contract _ (t0 + 1) (fuel (t0 + 1)) (by dsimp [fuel]; omega),
      booleanInputs_port1, booleanInputs_port2, booleanInputs_port3, boolean_wordEnable]
    simp [running, hr]
  · exact reset_synchronous_latency start stop reset t0 hr

theorem simultaneous_stop_beats_start (start stop reset : ℕ → Bool) (t0 : ℕ)
    (hst : start t0 = true) (hsp : stop t0 = true)
    (hr0 : reset t0 = false) (hr1 : reset (t0 + 1) = false) :
    drawing.eval (booleanInputs start stop reset) (fuel (t0 + 1)) (t0 + 1) .reg1 1 =
      some (bit true) ∧
    drawing.eval (booleanInputs start stop reset) (fuel (t0 + 1)) (t0 + 1) .reg3 1 =
      some (bit false) ∧
    drawing.eval (booleanInputs start stop reset) (fuel (t0 + 1)) (t0 + 1) .logical 1 =
      some (bit false) ∧
    execute (booleanInputs start stop reset) (t0 + 2) =
      execute (booleanInputs start stop reset) (t0 + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [reg1_contract _ (t0 + 1) (fuel (t0 + 1)) (by dsimp [fuel]; omega),
      booleanInputs_port1, booleanInputs_port3, boolean_wordReg1]
    simp [reg1Bool, hst, hr0]
  · rw [reg3_contract _ (t0 + 1) (fuel (t0 + 1)) (by dsimp [fuel]; omega),
      booleanInputs_port1, booleanInputs_port2, booleanInputs_port3, boolean_wordReg3]
    simp [reg3Bool, hsp]
  · rw [logical_contract _ (t0 + 1) (fuel (t0 + 1)) (by dsimp [fuel]; omega),
      booleanInputs_port1, booleanInputs_port2, booleanInputs_port3, boolean_wordEnable]
    simp [running, hsp]
  · have hrun := stop_priority start stop reset t0 hsp
    rw [boolean_contract, boolean_contract,
      stopped_holds_count start stop reset (t0 + 1) hrun hr1]

theorem simultaneous_all_three (start stop reset : ℕ → Bool) (t0 : ℕ)
    (hst : start t0 = true) (hsp : stop t0 = true) (hr : reset t0 = true) :
    drawing.eval (booleanInputs start stop reset) (fuel (t0 + 1)) (t0 + 1) .reg1 1 =
      some (bit false) ∧
    drawing.eval (booleanInputs start stop reset) (fuel (t0 + 1)) (t0 + 1) .reg3 1 =
      some (bit false) ∧
    execute (booleanInputs start stop reset) (t0 + 1) = some (countWord 0) ∧
    execute (booleanInputs start stop reset) (t0 + 2) = some (countWord 0) := by
  have _ := hst
  refine ⟨?_, ?_, ?_⟩
  · rw [reg1_contract _ (t0 + 1) (fuel (t0 + 1)) (by dsimp [fuel]; omega),
      booleanInputs_port1, booleanInputs_port3, boolean_wordReg1]
    simp [reg1Bool, hr]
  · rw [reg3_contract _ (t0 + 1) (fuel (t0 + 1)) (by dsimp [fuel]; omega),
      booleanInputs_port1, booleanInputs_port2, booleanInputs_port3, boolean_wordReg3]
    simp [reg3Bool, hsp]
  · exact reset_synchronous_latency start stop reset t0 hr

/-- Constructive witness that the physical two-register state `(Register1, Register3)`
visits all four Boolean pairs `(0,0)`, `(1,1)`, `(1,0)`, and `(0,1)` on actual
execution, justifying why the 1-bit `running` contract is a genuine bisimulation
quotient rather than an assumption of a 1-bit implementation. -/
theorem register_four_states_reachable :
    let inp := booleanInputs periodicStart periodicStop periodicReset
    (drawing.eval inp (fuel 0) 0 .reg1 1 = some (bit false) ∧
      drawing.eval inp (fuel 0) 0 .reg3 1 = some (bit false)) ∧
    (drawing.eval inp (fuel 1) 1 .reg1 1 = some (bit true) ∧
      drawing.eval inp (fuel 1) 1 .reg3 1 = some (bit true)) ∧
    (drawing.eval inp (fuel 3) 3 .reg1 1 = some (bit true) ∧
      drawing.eval inp (fuel 3) 3 .reg3 1 = some (bit false)) ∧
    (drawing.eval inp (fuel 4) 4 .reg1 1 = some (bit false) ∧
      drawing.eval inp (fuel 4) 4 .reg3 1 = some (bit true)) := by
  dsimp only
  have h1 : ∀ t, drawing.eval (booleanInputs periodicStart periodicStop periodicReset)
      (fuel t) t .reg1 1 = some (bit (reg1Bool periodicStart periodicReset t)) := by
    intro t
    rw [reg1_contract _ t (fuel t) (by dsimp [fuel]; omega),
      booleanInputs_port1, booleanInputs_port3, boolean_wordReg1]
    rfl
  have h3 : ∀ t, drawing.eval (booleanInputs periodicStart periodicStop periodicReset)
      (fuel t) t .reg3 1 = some (bit (reg3Bool periodicStart periodicStop periodicReset t)) := by
    intro t
    rw [reg3_contract _ t (fuel t) (by dsimp [fuel]; omega),
      booleanInputs_port1, booleanInputs_port2, booleanInputs_port3, boolean_wordReg3]
    rfl
  simp only [h1, h3]
  decide

/-! ## Event / active-clock identity and ordering on actual execution -/

theorem observed_running_exact (start stop reset : ℕ → Bool) (t : ℕ) :
    observedRunning (booleanInputs start stop reset) t =
      running start stop reset t := by
  unfold observedRunning
  rw [logical_contract _ t (fuel t) (by dsimp [fuel]; omega),
    booleanInputs_port1, booleanInputs_port2, booleanInputs_port3, boolean_wordEnable]
  cases running start stop reset t <;> decide

theorem observed_active_clocks_exact (start stop reset : ℕ → Bool) (t : ℕ) :
    observedSinceResetClocks start stop reset t =
      sinceResetClocks start stop reset t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [observedSinceResetClocks, sinceResetClocks, ih, observed_running_exact]

theorem active_clock_identity (start stop reset : ℕ → Bool) (t : ℕ) :
    (∀ k, k ∈ observedSinceResetClocks start stop reset t ↔
      k < t ∧ Active start stop reset k ∧ ∀ r, k ≤ r → r < t → reset r = false) ∧
    (observedSinceResetClocks start stop reset t).Nodup ∧
    (observedSinceResetClocks start stop reset t).Pairwise (fun u v => u < v) ∧
    execute (booleanInputs start stop reset) t =
      some (countWord (observedSinceResetClocks start stop reset t).length) := by
  rw [observed_active_clocks_exact]
  refine ⟨sinceResetClocks_spec start stop reset t,
    sinceResetClocks_nodup start stop reset t,
    sinceResetClocks_ordered start stop reset t, ?_⟩
  rw [boolean_contract, count_eq_sinceResetClocks_mod, countWord_mod]

/-! ## Causality and prefix consistency -/

private theorem wordCount_prefix_pub {st1 sp1 rs1 st2 sp2 rs2 : ℕ → Option TV} (t : ℕ)
    (hst : ∀ u < t, st1 u = st2 u) (hsp : ∀ u < t, sp1 u = sp2 u)
    (hrs : ∀ u < t, rs1 u = rs2 u) :
    wordCount st1 sp1 rs1 t = wordCount st2 sp2 rs2 t := by
  have hr1 : ∀ m ≤ t, wordReg1 st1 rs1 m = wordReg1 st2 rs2 m := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [wordReg1, ih (by omega), hst m (by omega), hrs m (by omega)]
  have hr3 : ∀ m ≤ t, wordReg3 st1 sp1 rs1 m = wordReg3 st2 sp2 rs2 m := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [wordReg3, ih (by omega), hst m (by omega), hsp m (by omega), hrs m (by omega)]
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [wordCount, wordEnable,
      ih (fun u hu => hst u (by omega)) (fun u hu => hsp u (by omega))
        (fun u hu => hrs u (by omega))
        (fun m hm => hr1 m (by omega)) (fun m hm => hr3 m (by omega)),
      hrs t (by omega), hr1 t (by omega), hr3 t (by omega)]

theorem prefix_consistency (inp inp' : ℕ → ℕ → Option TV) (t : ℕ)
    (hst : ∀ u < t, inp 1 u = inp' 1 u)
    (hsp : ∀ u < t, inp 2 u = inp' 2 u)
    (hrs : ∀ u < t, inp 3 u = inp' 3 u) :
    execute inp t = execute inp' t := by
  rw [execute_contract, execute_contract]
  unfold WordContract
  rw [wordCount_prefix_pub t hst hsp hrs]

theorem run_prefix (inp : ℕ → ℕ → Option TV) (T U t : ℕ) (hT : t ≤ T) (hU : t ≤ U) :
    (((run inp T)[0]?.bind (·[t]?)).getD none) =
      (((run inp U)[0]?.bind (·[t]?)).getD none) := by
  rw [run_contract inp T t hT, run_contract inp U t hU]

/-! ## Total optional-word boundary and poison theorems -/

theorem absent_count_sticky (st sp rs : ℕ → Option TV) (t k : ℕ)
    (h : wordCount st sp rs t = none) :
    wordCount st sp rs (t + k) = none := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    simp [wordCount, ih]

theorem missing_reset_poison (inp : ℕ → ℕ → Option TV) (t : ℕ) (h : inp 3 t = none) :
    execute inp (t + 1) = none := by
  rw [execute_contract]
  unfold WordContract
  simp only [wordCount, h]
  cases wordCount (inp 1) (inp 2) (inp 3) t <;> rfl

theorem missing_start_poison (inp : ℕ → ℕ → Option TV) (t : ℕ) (h : inp 1 t = none) :
    execute inp (t + 2) = none := by
  rw [execute_contract]
  unfold WordContract
  have hr1 : wordReg1 (inp 1) (inp 3) (t + 1) = none := by
    simp only [wordReg1, h]
    cases wordReg1 (inp 1) (inp 3) t <;> cases inp 3 t <;> rfl
  have hen : wordEnable (inp 1) (inp 2) (inp 3) (t + 1) = none := by
    simp only [wordEnable, hr1]
    cases wordReg3 (inp 1) (inp 2) (inp 3) (t + 1) <;> rfl
  show (wordCount (inp 1) (inp 2) (inp 3) ((t + 1) + 1)).map countWord = none
  conv_lhs => rw [wordCount]
  rw [hen]
  cases wordCount (inp 1) (inp 2) (inp 3) (t + 1) <;> cases inp 3 (t + 1) <;> rfl

theorem missing_stop_poison (inp : ℕ → ℕ → Option TV) (t : ℕ) (h : inp 2 t = none) :
    execute inp (t + 2) = none := by
  rw [execute_contract]
  unfold WordContract
  have hr3 : wordReg3 (inp 1) (inp 2) (inp 3) (t + 1) = none := by
    simp only [wordReg3, h]
    cases wordReg3 (inp 1) (inp 2) (inp 3) t <;> rfl
  have hen : wordEnable (inp 1) (inp 2) (inp 3) (t + 1) = none := by
    simp [wordEnable, hr3]
  show (wordCount (inp 1) (inp 2) (inp 3) ((t + 1) + 1)).map countWord = none
  conv_lhs => rw [wordCount]
  rw [hen]
  cases wordCount (inp 1) (inp 2) (inp 3) (t + 1) <;> cases inp 3 (t + 1) <;> rfl

theorem start_reset_type_mismatch_poison (inp : ℕ → ℕ → Option TV) (t : ℕ) (vx vr : TV)
    (hs : inp 1 t = some vx) (hr : inp 3 t = some vr) (hne : vr.ty ≠ vx.ty) :
    execute inp (t + 2) = none := by
  rw [execute_contract]
  unfold WordContract
  have hor : orLow (inp 1 t) (inp 3 t) = none := by
    simp [orLow, hs, hr, hne]
  have hr3 : wordReg3 (inp 1) (inp 2) (inp 3) (t + 1) = none := by
    simp only [wordReg3, hor]
    cases wordReg3 (inp 1) (inp 2) (inp 3) t <;> cases inp 2 t <;> rfl
  have hen : wordEnable (inp 1) (inp 2) (inp 3) (t + 1) = none := by
    simp [wordEnable, hr3]
  show (wordCount (inp 1) (inp 2) (inp 3) ((t + 1) + 1)).map countWord = none
  conv_lhs => rw [wordCount]
  rw [hen]
  cases wordCount (inp 1) (inp 2) (inp 3) (t + 1) <;> cases inp 3 (t + 1) <;> rfl

theorem zero_width_or_boundary (st sp rs : ℕ → Option TV) (t : ℕ) (vx vr : TV)
    (hs : st t = some vx) (hr : rs t = some vr) (hty : vr.ty = vx.ty) (hw : vx.ty.w = 0) :
    orLow (st t) (rs t) = some false := by
  have _ := sp
  simp [orLow, hs, hr, hty, hw]

/-- `stop` enters `Register3.rst` directly without passing through `Logical1`,
so in the total repository interpreter a non-Boolean `stop` word is decoded by
its low bit without raising a type-equality error against `start`/`reset`. -/
theorem stop_independent_type_allowed :
    let inp : ℕ → ℕ → Option TV := fun p _ =>
      if p = 1 then some (bit true)
      else if p = 2 then some ⟨{ w := 8 }, 0⟩
      else if p = 3 then some (bit false)
      else none
    execute inp 2 = some ⟨countTy, 1⟩ := by
  dsimp only
  rw [execute_contract]
  decide

/-! ## Progress and constructive non-vacuous witnesses -/

theorem bounded_increment_delivery (start stop reset : ℕ → Bool) (t0 : ℕ)
    (hst : start t0 = true) (hsp : stop t0 = false)
    (hr0 : reset t0 = false) (hr1 : reset (t0 + 1) = false) :
    execute (booleanInputs start stop reset) (t0 + 2) =
      some (countWord (count start stop reset (t0 + 1) + 1)) ∧
    execute (booleanInputs start stop reset) (t0 + 2) ≠
      execute (booleanInputs start stop reset) (t0 + 1) := by
  have hrun := start_enables start stop reset t0 hst hsp hr0
  have hc2 := running_increments_count start stop reset (t0 + 1) hrun hr1
  have hlt := count_lt_modulus start stop reset (t0 + 1)
  refine ⟨by rw [boolean_contract, hc2, countWord_mod], ?_⟩
  rw [boolean_contract, boolean_contract, hc2]
  intro heq
  have hbits : (count start stop reset (t0 + 1) + 1) % 2 ^ 32 =
      count start stop reset (t0 + 1) := by
    have := Option.some.inj heq
    have := (countWord_inj _ _ (Nat.mod_lt _ (Nat.two_pow_pos 32)) hlt).mp this
    exact this
  have hmod : (count start stop reset (t0 + 1) + 1) % 2 ^ 32 ≠
      count start stop reset (t0 + 1) := by omega
  exact hmod hbits

/-- For every representable positive duration `d < 2^32`, there is a concrete
Boolean input history for which BOTH `execute` (`Netlist.eval`) and actual
`drawing.run` (`Netlist.run`) deliver and hold `⟨countTy, d⟩` from `d + 1` onward. -/
theorem arbitrary_elapsed_witness (d : ℕ) (hd : 0 < d) (hlt : d < 2 ^ 32)
    (t : ℕ) (ht : d + 1 ≤ t) :
    execute (booleanInputs elapsedStart (elapsedStop d) (fun _ => false)) t =
      some ⟨countTy, d⟩ ∧
    (((drawing.run (booleanStreams elapsedStart (elapsedStop d) (fun _ => false) t) t)[0]?.bind
      (·[t]?)).getD none) = some ⟨countTy, d⟩ := by
  have hel := elapsed_interval_exact elapsedStart (elapsedStop d) (fun _ => false) 0 d
    hd (by decide) (by simp [elapsedStop])
    (fun k _ hk => by simp [elapsedStop]; omega)
    (fun _ _ _ => rfl)
    (by simp [count, running])
    (by omega)
  have hhold := hold_while_stopped elapsedStart (elapsedStop d) (fun _ => false)
    (d + 1) (t - (d + 1)) hel.1
    (fun u hu _ => by simp [elapsedStart]; omega)
    (fun _ _ _ => rfl)
    (t - (d + 1)) (Nat.le_refl _)
  have e : d + 1 + (t - (d + 1)) = t := by omega
  rw [e] at hhold
  have hct : count elapsedStart (elapsedStop d) (fun _ => false) t = d := by
    rw [hhold.2, hel.2]
    omega
  have hcw : countWord d = ⟨countTy, d⟩ := by
    simp only [countWord, Nat.mod_eq_of_lt hlt]
  refine ⟨?_, ?_⟩
  · rw [boolean_contract, hct, hcw]
  · rw [boolean_netlist_run_contract _ _ _ _ t (Nat.le_refl t), hct, hcw]

private theorem periodic_cycle_step (n : ℕ) :
    running periodicStart periodicStop periodicReset (4 * n) = false ∧
    count periodicStart periodicStop periodicReset (4 * n) = 0 ∧
    count periodicStart periodicStop periodicReset (4 * n + 3) = 2 ∧
    running periodicStart periodicStop periodicReset (4 * n + 4) = false ∧
    count periodicStart periodicStop periodicReset (4 * n + 4) = 0 := by
  have h0 : running periodicStart periodicStop periodicReset (4 * n) = false ∧
      count periodicStart periodicStop periodicReset (4 * n) = 0 := by
    cases n with
    | zero => simp [running, count]
    | succ k =>
      have hr : periodicReset (4 * k + 3) = true := by
        simp [periodicReset]
      have hpr := reset_priority periodicStart periodicStop periodicReset (4 * k + 3) hr
      have e : 4 * (k + 1) = (4 * k + 3) + 1 := by omega
      rw [e]
      exact ⟨hpr.1, hpr.2.1⟩
  have hst0 : periodicStart (4 * n) = true := by simp [periodicStart]
  have hsp0 : periodicStop (4 * n) = false := by simp [periodicStop]
  have hrs0 : periodicReset (4 * n) = false := by simp [periodicReset]
  have hsp1 : periodicStop (4 * n + 1) = false := by simp [periodicStop]
  have hrs1 : periodicReset (4 * n + 1) = false := by simp [periodicReset]
  have hsp2 : periodicStop (4 * n + 2) = true := by simp [periodicStop]
  have hrs2 : periodicReset (4 * n + 2) = false := by simp [periodicReset]
  have hrs3 : periodicReset (4 * n + 3) = true := by simp [periodicReset]
  have hc1 : count periodicStart periodicStop periodicReset (4 * n + 1) = 0 := by
    rw [stopped_holds_count _ _ _ _ h0.1 hrs0, h0.2]
  have hel := elapsed_interval_exact periodicStart periodicStop periodicReset
    (4 * n) (4 * n + 2) (by omega) hst0 hsp2
    (fun k h1 h2 => by
      have : k = 4 * n ∨ k = 4 * n + 1 := by omega
      rcases this with rfl | rfl <;> assumption)
    (fun k h1 h2 => by
      have : k = 4 * n ∨ k = 4 * n + 1 ∨ k = 4 * n + 2 := by omega
      rcases this with rfl | rfl | rfl <;> assumption)
    hc1 (by omega)
  have hc3 : count periodicStart periodicStop periodicReset (4 * n + 3) = 2 := by
    have e1 : 4 * n + 2 + 1 = 4 * n + 3 := by omega
    have e2 : 4 * n + 2 - 4 * n = 2 := by omega
    rw [e1, e2] at hel
    exact hel.2
  have hpr3 := reset_priority periodicStart periodicStop periodicReset (4 * n + 3) hrs3
  have e4 : 4 * n + 3 + 1 = 4 * n + 4 := by omega
  rw [e4] at hpr3
  exact ⟨h0.1, h0.2, hc3, hpr3.1, hpr3.2.1⟩

/-- Unbounded periodic measurement and reset cycles on actual execution. -/
theorem unbounded_periodic_progress (n : ℕ) :
    execute (booleanInputs periodicStart periodicStop periodicReset) (4 * n + 3) =
      some ⟨countTy, 2⟩ ∧
    execute (booleanInputs periodicStart periodicStop periodicReset) (4 * n + 4) =
      some ⟨countTy, 0⟩ := by
  obtain ⟨-, -, hc3, -, hc4⟩ := periodic_cycle_step n
  refine ⟨?_, ?_⟩
  · rw [boolean_contract, hc3]; rfl
  · rw [boolean_contract, hc4]; rfl

/-- General input-side progress: recurring clean start pulses produce
arbitrarily late counter increments on actual execution. -/
theorem fair_measurement_progress (start stop reset : ℕ → Bool)
    (fair : ∀ bound, ∃ s, bound ≤ s ∧ start s = true ∧ stop s = false ∧
      reset s = false ∧ reset (s + 1) = false)
    (bound : ℕ) :
    ∃ t, bound < t ∧
      execute (booleanInputs start stop reset) (t + 1) =
        some (countWord (count start stop reset t + 1)) ∧
      execute (booleanInputs start stop reset) (t + 1) ≠
        execute (booleanInputs start stop reset) t := by
  obtain ⟨s, hbs, hst, hsp, hr0, hr1⟩ := fair bound
  obtain ⟨hinc, hne⟩ := bounded_increment_delivery start stop reset s hst hsp hr0 hr1
  exact ⟨s + 1, by omega, hinc, hne⟩

/-- Non-vacuity witness for `fair_measurement_progress`. -/
theorem fair_measurement_witness :
    ∀ bound, ∃ s, bound ≤ s ∧ periodicStart s = true ∧ periodicStop s = false ∧
      periodicReset s = false ∧ periodicReset (s + 1) = false := by
  intro bound
  refine ⟨4 * bound, by omega, ?_, ?_, ?_, ?_⟩
  · simp [periodicStart]
  · simp [periodicStop]
  · simp [periodicReset]
  · simp [periodicReset]

end Casper.Blocks.Stopwatch
