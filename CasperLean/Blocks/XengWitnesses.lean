import CasperLean.Blocks.XengConfig
import CasperLean.Blocks.XengSource

/-! Numerical nonvacuity and source-boundary witnesses. These results establish
that the composed domain includes useful nonempty families; they do not replace
the arbitrary-history executable contract or assert vendor acceptance. -/
namespace Casper.Xeng

def witnessRaw (c : Config) : RawConfig :=
  ⟨c.rawAnts, c.bits, c.accLen, c.addLatency, c.multLatency, c.bramLatency,
    c.useBramDelay, c.multTypes, c.demux.factor⟩

theorem witness_raw_roundtrip (c : Config) (hb : 0 < (witnessRaw c).bits)
    (ha : 0 < (witnessRaw c).accLen) : ofRaw (witnessRaw c) c.demux hb ha = c := by
  cases c
  rfl

theorem witness_raw_resolves (c : Config) (hd : DrawLegal c) :
    resolve (witnessRaw c) = .resolved c := by
  have h := hd.1
  have hn : (antennas c : Int) = rawAntennas (witnessRaw c) := by
    change ((max 4 c.rawAnts).toNat : Int) = max 4 c.rawAnts
    have hh : (4 : Int) ≤ max 4 c.rawAnts := le_max_left _ _
    omega
  have hbase : rawBaselineCount (witnessRaw c) = (baselineCount c : Int) := by
    unfold rawBaselineCount baselineCount
    rw [← hn]
    omega
  have hzero : (witnessRaw c).ants ≠ 0 := h.1
  have hac : ¬rawBaselineCount (witnessRaw c) + 1 ≥ (witnessRaw c).accLen := by
    change ¬rawBaselineCount (witnessRaw c) + 1 ≥ (c.accLen : Int)
    rw [hbase]
    have hh := h.2.2.1
    omega
  have hm : ¬((witnessRaw c).multTypes.length ≠ 1 ∧
      ((witnessRaw c).multTypes.length : Int) ≠ rawBaselineCount (witnessRaw c) + 1) := by
    change ¬(c.multTypes.length ≠ 1 ∧
      (c.multTypes.length : Int) ≠ rawBaselineCount (witnessRaw c) + 1)
    rw [hbase]
    rcases h.2.2.2.1 with hh | hh <;> omega
  have hfive : rawAntennas (witnessRaw c) ≠ 5 := by
    rw [← hn]
    rcases h.2.1 with hh | hh <;> omega
  have hb : 0 < (witnessRaw c).bits := by
    change (0 : Int) < c.bits
    have hh := c.bits_pos
    omega
  have ha : 0 < (witnessRaw c).accLen := by
    change (0 : Int) < c.accLen
    have hh := c.accLen_pos
    omega
  have hlat : ¬badLatency (witnessRaw c) := by
    have hl : 0 < c.multLatency + c.addLatency := (auto_legal c h).1.2.2.1
    simp only [witnessRaw, badLatency]
    omega
  have hbram : ¬badBram (witnessRaw c) := by
    have hj : 0 < baselineCount c := by
      have hl := antenna_lower_bound c
      unfold baselineCount
      omega
    intro hbad
    have active : CasperLean.BaselineTap.useBram (baselineConfig c 0) = true :=
      decide_eq_true hbad.1
    have bound := (baseline_legal c h ⟨0, hj⟩).2.2.2.2.2.2.1 active
    simp only [baselineConfig] at bound
    simp only [badBram, witnessRaw] at hbad
    omega
  have hcodes : validCodes (witnessRaw c).multTypes ≠ false := by
    change validCodes c.multTypes ≠ false
    rw [hd.2.1]
    decide
  unfold resolve
  rw [if_neg hzero, if_neg hfive, if_neg hlat, if_neg hac, dif_pos hb,
    if_neg hbram, if_neg hm, if_neg hcodes]
  rw [show (witnessRaw c).demux = (c.demux.factor : Int) from rfl,
    Blocks.XengDescramble4Ant.demux_resolve_roundtrip]
  simp only [dif_pos ha, witness_raw_roundtrip]
  exact (scheduled_iff _ _).mpr ⟨rfl, h, hd.2.2⟩

/-- Standalone child execution remains available even if the parent rejects
a selector or read schedule. -/
def fourParamWitness (width extra : Nat) (demux : Blocks.XengDescramble4Ant.Demux)
    (bram : Bool) (code : Int) : Config :=
  ⟨4, width + 1, extra + 4, 1, 1, 2, if bram then 1 else 0, [code], demux,
    by omega, by omega⟩

theorem four_param_legal (width extra : Nat) (demux : Blocks.XengDescramble4Ant.Demux)
    (bram : Bool) (code : Int) (bound : extra + 4 ≤ 2^48) : Legal (fourParamWitness width extra demux bram code) := by
  have hfit : extra + 4 ≤ 2 ^ Cmac.bitGrowth (extra + 4) :=
    Cmac.Numerics.count_fits_growth _ (by omega)
  have hcap : 4 * (extra + 4) ≤ 2 ^ (2 + Cmac.bitGrowth (extra + 4)) := by
    rw [Nat.pow_add]
    change 4 * (extra + 4) ≤ 4 * 2 ^ Cmac.bitGrowth (extra + 4)
    exact Nat.mul_le_mul_left 4 hfit
  have hants : antennas (fourParamWitness width extra demux bram code) = 4 := by
    simp [antennas, fourParamWitness]
  have hbase : baselineCount (fourParamWitness width extra demux bram code) = 2 := by
    simp only [baselineCount, hants]
  refine ⟨?_, Or.inl hants, ?_, Or.inl rfl, ?_, ?_, ?_, ?_⟩
  · change (4 : Int) ≠ 0
    decide
  · rw [hbase]
    change 3 < extra + 4
    omega
  · change (0 : Int) < 1 + 1 + ((extra + 4 : Nat) : Int) + 4 / 2 + 2
    omega
  · cases bram <;>
      simp [AutoTap.Legal, AutoTap.childConfig, DualPolCmac.Legal, DualPolCmac.latency,
        AutoTap.loopLength, AutoTap.halfCeil, AutoTap.halfFloor, AutoTap.syncLength,
        AutoTap.ramLatency, AutoTap.loopDelay, AutoTap.BramBounds, autoConfig, antennas, fourParamWitness] <;> omega
  · intro j
    have hj : j.val < 2 := by
      simpa only [hbase] using j.isLt
    have hsep : (j.val + 1) * (extra + 4) < 2 ^ (2 + Cmac.bitGrowth (extra + 4)) := by
      rw [Nat.pow_add]
      change (j.val + 1) * (extra + 4) < 4 * 2 ^ Cmac.bitGrowth (extra + 4)
      have hcases : j.val = 0 ∨ j.val = 1 := by omega
      rcases hcases with he | he <;> simp only [he, Nat.zero_add, Nat.one_mul]
      all_goals omega
    have hg : Cmac.bitGrowth 4 = 2 := by decide
    unfold CasperLean.BaselineTap.Legal
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [baselineConfig, hants] using (show 0 < (4 : Nat) by decide)
    · simp [DualPolCmac.Legal, DualPolCmac.latency, CasperLean.BaselineTap.childConfig,
        baselineConfig, fourParamWitness]
    · change 0 < Cmac.bitGrowth (antennas (fourParamWitness width extra demux bram code)) +
        Cmac.bitGrowth (extra + 4)
      rw [hants, hg]
      omega
    · change antennas (fourParamWitness width extra demux bram code) * (extra + 4) ≤
        2 ^ (Cmac.bitGrowth (antennas (fourParamWitness width extra demux bram code)) +
          Cmac.bitGrowth (extra + 4))
      rw [hants, hg]
      exact hcap
    · change (j.val + 1) * (extra + 4) <
        2 ^ (Cmac.bitGrowth (antennas (fourParamWitness width extra demux bram code)) +
          Cmac.bitGrowth (extra + 4))
      rw [hants, hg]
      exact hsep
    · change 2 ≤ extra + 4
      omega
    · intro _
      change (1 : Int) ≤ 2 ∧ 2 + 1 < ((extra + 4 : Nat) : Int) ∧ extra + 4 ≤ 2^53
      omega
    · change antennas (fourParamWitness width extra demux bram code) * (extra + 4) ≤ 2^53
      rw [hants]
      omega
    · change (j.val + 1) * (extra + 4) ≤ 2^53
      have hm := Nat.mul_le_mul_right (extra + 4) (show j.val + 1 ≤ 2 by omega)
      omega
    · exact hants.le.trans (by decide)
    · exact bound
  · intro hbad
    exact False.elim (hbad hants)

theorem four_param_resolves (width extra : Nat) (demux : Blocks.XengDescramble4Ant.Demux)
    (bram : Bool) (code : Int) (bound : extra + 4 ≤ 2^48)
    (hc : validCodes [code] = true)
    (hd : ScheduleDomain (fourParamWitness width extra demux bram code))
    (hs : ScheduleFits (fourParamWitness width extra demux bram code)) :
    resolve (witnessRaw (fourParamWitness width extra demux bram code)) =
      .resolved (fourParamWitness width extra demux bram code) :=
  witness_raw_resolves _ ⟨four_param_legal width extra demux bram code bound, hc, hd, hs⟩

def branchWitness (ants : Int) (demux : Blocks.XengDescramble4Ant.Demux)
    (bram : Bool) (codes : List Int) : Config :=
  ⟨ants, 4, 128, 1, 1, 2, if bram then 1 else 0, codes, demux, by decide, by decide⟩

theorem four_scalar_legal (demux : Blocks.XengDescramble4Ant.Demux) (bram : Bool) (code : Int) :
    Legal (branchWitness 4 demux bram [code]) := by
  exact four_param_legal 3 124 demux bram code (by decide)

theorem six_scalar_legal (demux : Blocks.XengDescramble4Ant.Demux) (bram : Bool) (code : Int) :
    Legal (branchWitness 6 demux bram [code]) := by
  change Legal (branchWitness 6 demux bram [1])
  cases demux <;> cases bram <;> decide

/-- Legacy SLX child domain (CASPER-029). The parent blocks this schedule,
as seven_draw_rejected proves below. -/
theorem seven_scalar_legal (demux : Blocks.XengDescramble4Ant.Demux) (bram : Bool) (code : Int) :
    Legal (branchWitness 7 demux bram [code]) := by
  change Legal (branchWitness 7 demux bram [1])
  cases demux <;> cases bram <;> decide

theorem eight_scalar_legal (demux : Blocks.XengDescramble4Ant.Demux) (bram : Bool) (code : Int) :
    Legal (branchWitness 8 demux bram [code]) := by
  change Legal (branchWitness 8 demux bram [1])
  cases demux <;> cases bram <;> decide

theorem all_vector_branches_legal (demux : Blocks.XengDescramble4Ant.Demux) (bram : Bool) :
    Legal (branchWitness 4 demux bram [0, 1, 2]) ∧
    Legal (branchWitness 6 demux bram [0, 1, 2, -7]) ∧
    Legal (branchWitness 7 demux bram [0, 1, 2, -7]) ∧
    Legal (branchWitness 8 demux bram [0, 1, 2, -7, 4]) := by
  cases demux <;> cases bram <;> decide

theorem multiplier_vector_order (demux : Blocks.XengDescramble4Ant.Demux) (bram : Bool) :
    multiplier (branchWitness 8 demux bram [0, 1, 2, -7, 4]) 0 = 0 ∧
    multiplier (branchWitness 8 demux bram [0, 1, 2, -7, 4]) 1 = 1 ∧
    multiplier (branchWitness 8 demux bram [0, 1, 2, -7, 4]) 2 = 2 ∧
    multiplier (branchWitness 8 demux bram [0, 1, 2, -7, 4]) 3 = -7 ∧
    multiplier (branchWitness 8 demux bram [0, 1, 2, -7, 4]) 4 = 4 := by
  simp [multiplier, branchWitness]

theorem all_multiplier_implementations :
    AutoTap.implementation 0 = .behavioral ∧
    AutoTap.implementation 1 = .embedded ∧ AutoTap.implementation 2 = .standard := by decide

theorem other_multiplier_behavioral (code : Int) (h1 : code ≠ 1) (h2 : code ≠ 2) :
    AutoTap.implementation code = .behavioral := by simp [AutoTap.implementation, h1, h2]

theorem clamped_and_negative_legal (demux : Blocks.XengDescramble4Ant.Demux)
    (bram : Bool) (code : Int) :
    Legal (branchWitness 1 demux bram [code]) ∧ Legal (branchWitness 2 demux bram [code]) ∧
    Legal (branchWitness 3 demux bram [code]) ∧ Legal (branchWitness (-3) demux bram [code]) := by
  change Legal (branchWitness 1 demux bram [1]) ∧ Legal (branchWitness 2 demux bram [1]) ∧
    Legal (branchWitness 3 demux bram [1]) ∧ Legal (branchWitness (-3) demux bram [1])
  cases demux <;> cases bram <;> decide

theorem clamp_window_alignment (demux : Blocks.XengDescramble4Ant.Demux) (bram : Bool) :
    windowDelay (branchWitness 1 demux bram [1]) = 134 ∧
    windowDelay (branchWitness 2 demux bram [1]) = 134 ∧
    windowDelay (branchWitness 3 demux bram [1]) = 134 ∧
    windowDelay (branchWitness 4 demux bram [1]) = 134 ∧
    windowDelay (branchWitness (-3) demux bram [1]) = 134 := by
  dsimp only [windowDelay, antennas, branchWitness]
  decide

def nonpowerGeneralWitness (demux : Blocks.XengDescramble4Ant.Demux) (bram : Bool) : Config :=
  ⟨7, 4, 17, 1, 1, 2, if bram then 1 else 0, [0, 1, 2, -7], demux, by decide, by decide⟩

theorem nonpower_general_legal (demux : Blocks.XengDescramble4Ant.Demux) (bram : Bool) :
    Legal (nonpowerGeneralWitness demux bram) := by cases demux <;> cases bram <;> decide

theorem nonpower_four_legal (demux : Blocks.XengDescramble4Ant.Demux) (bram : Bool) :
    Legal (fourParamWitness 3 1 demux bram 1) := four_param_legal 3 1 demux bram 1 (by decide)

def dormantBramWitness : Config :=
  ⟨4, 4, 8, 1, 1, -100, 0, [2], .one, by decide, by decide⟩

theorem dormant_negative_bram_legal : Legal dormantBramWitness := by decide

theorem dormant_negative_bram_resolves :
    resolve (witnessRaw dormantBramWitness) = .resolved dormantBramWitness :=
  witness_raw_resolves _ (by decide +kernel)

theorem fallback_resolves :
    resolve fallbackDefault = .resolved (branchWitness 8 .one true [1]) := rfl

theorem explicit_source_failures :
    resolve {fallbackDefault with ants := 5} = .fiveAntennasRejected ∧
    resolve {fallbackDefault with multTypes := []} = .multiplierCountRejected ∧
    resolve {fallbackDefault with multTypes := [1, 2]} = .multiplierCountRejected ∧
    resolve {fallbackDefault with accLen := 5} = .accumulationRejected ∧
    resolve {fallbackDefault with accLen := 0} = .accumulationRejected ∧
    resolve {fallbackDefault with accLen := -1} = .accumulationRejected :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem source_validation_priority :
    resolve {fallbackDefault with ants := 0, accLen := -1, bits := 0, multTypes := []} = .empty ∧
    resolve {fallbackDefault with ants := 5, accLen := 3, multTypes := [], bits := 0} =
      .fiveAntennasRejected ∧
    resolve {fallbackDefault with multTypes := [], bits := 0} =
      .bitWidthRejected ∧
    resolve {fallbackDefault with ants := 5, bits := 0, addLatency := -1} =
      .fiveAntennasRejected := ⟨rfl, rfl, rfl, rfl⟩

theorem primitive_boundary_examples :
    resolve {fallbackDefault with bits := 0} = .bitWidthRejected ∧
    resolve {fallbackDefault with bits := -1} = .bitWidthRejected ∧
    resolve {fallbackDefault with addLatency := -1} = .cmacLatencyRejected ∧
    resolve {fallbackDefault with multLatency := -1} = .cmacLatencyRejected ∧
    resolve {fallbackDefault with demux := 3} = .unsupportedDemuxRejected :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

def zeroLatencyWitness : Config :=
  {branchWitness 4 .one true [1] with addLatency := 0, multLatency := 0}
def negativeBramWitness : Config := {branchWitness 4 .one true [1] with bramLatency := -1}
def overlongBramWitness : Config := {branchWitness 4 .one true [1] with bramLatency := 127}
def negativeWindowWitness : Config := branchWitness (-300) .one false [1]
def fractionalPivotWitness : Config := branchWitness 9 .one true [1]

theorem guarded_parent_boundaries :
    resolve (witnessRaw zeroLatencyWitness) = .cmacLatencyRejected ∧
    resolve (witnessRaw negativeBramWitness) = .bramSourceRejection ∧
    resolve (witnessRaw overlongBramWitness) = .bramSourceRejection ∧
    resolve (witnessRaw negativeWindowWitness) = .resolved negativeWindowWitness ∧
    resolve (witnessRaw fractionalPivotWitness) = .writeCountRejected :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem seven_draw_rejected (demux : Blocks.XengDescramble4Ant.Demux) (bram : Bool) :
    resolve (witnessRaw (branchWitness 7 demux bram [1])) = .writeCountRejected := by
  cases demux <;> cases bram <;> rfl

theorem ordered_schedule_failures :
    resolve {fallbackDefault with ants := 4, accLen := 4, demux := 2} = .outputSpaceRejected ∧
    resolve {fallbackDefault with ants := 7} = .writeCountRejected ∧
    resolve {fallbackDefault with accLen := 8} = .readLifetimeRejected ∧
    resolve {fallbackDefault with multTypes := [-7]} = .multiplierCodeRejected :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem vector_draws (bram : Bool) :
    resolve (witnessRaw (branchWitness 4 .one bram [0, 1, 2])) =
      .resolved (branchWitness 4 .one bram [0, 1, 2]) ∧
    resolve (witnessRaw (branchWitness 6 .one bram [2, 2, 0, 1])) =
      .resolved (branchWitness 6 .one bram [2, 2, 0, 1]) := by
  cases bram <;> exact ⟨rfl, rfl⟩

theorem retained_stride_cases_draw (bram : Bool) :
    DrawLegal (fourParamWitness 3 1 .one bram 1) ∧
    DrawLegal {nonpowerGeneralWitness .one bram with rawAnts := 6, multTypes := [0, 1, 2, 1]} := by
  cases bram <;> decide +kernel

theorem nonpower_nine_draws (bram : Bool) :
    let c := fourParamWitness 3 5 .one bram 1
    DrawLegal c ∧ c.accLen = 9 ∧ c.bits = 4 ∧ 2 * c.bits + 1 + Cmac.bitGrowth c.accLen = 13 ∧
    (fourConfig c).laneBits = 13 ∧ (fourConfig c).inputBits = 104 ∧
    CasperLean.Blocks.XengDescramble.inputWidth (generalConfig c) = 13 := by
  cases bram <;> decide +kernel

theorem source_feedback_witnesses :
    Source.autoLoopDelay 4 5 + Source.tailDelay 4 5 = 20 ∧
    Source.autoLoopDelay 7 17 + Source.tailDelay 7 17 = 119 := by decide

end Casper.Xeng
