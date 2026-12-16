/- Complete resolved frontend and independent event-history specification for
   casper_library_delays/delay_bram_en_plus at xzackli/mlib_devel@6989d899ee09873333fdad1b6c182869bcfa027f.
   The SLX subsystem (SID 104) is byte-identical to baseline m2025a a56efef5.
   The checked frontend's diagnostics are Lean adapter policy, not vendor text. -/
import CasperLean.Blocks.DelayBramEnPlusRunProofs
import CasperLean.Blocks.CountLimitedEnabledProofs
import CasperLean.Blocks.SpramEnabledProofs
import CasperLean.Blocks.DelayBramProofs

namespace Casper.Blocks.DelayBramEnPlusComplete
open Casper.HW Casper.HW.Netlist

structure Config where
  delayLen : ℤ := 7
  bramLatency : ℤ := 4
  deriving Repr, DecidableEq

/-- Integer adapter: a nonpositive circular depth is rejected before latency.
Zero RAM latency is retained as a resolved Lean primitive mode. -/
def checked (p : Config) : Except String (Netlist DelayBramEnPlusV) :=
  if p.delayLen ≤ 0 then .error "delay_bram_en_plus: nonpositive resolved delay"
  else if p.bramLatency < 0 then .error "delay_bram_en_plus: negative resolved latency"
  else .ok (delayBramEnPlusDrawing p.delayLen.toNat p.bramLatency.toNat)

theorem configuration_coverage (p : Config) :
    (p.delayLen ≤ 0 ∧ checked p = .error "delay_bram_en_plus: nonpositive resolved delay") ∨
    (0 < p.delayLen ∧ p.bramLatency < 0 ∧
      checked p = .error "delay_bram_en_plus: negative resolved latency") ∨
    (0 < p.delayLen ∧ 0 ≤ p.bramLatency ∧
      checked p = .ok (delayBramEnPlusDrawing p.delayLen.toNat p.bramLatency.toNat)) := by
  by_cases hd : p.delayLen ≤ 0
  · exact Or.inl ⟨hd, by simp [checked, hd]⟩
  · by_cases hl : p.bramLatency < 0
    · exact Or.inr (Or.inl ⟨by omega, hl, by simp [checked, hd, hl]⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega, by simp [checked, hd, hl]⟩)

theorem defaults : checked ({} : Config) = .ok (delayBramEnPlusDrawing 7 4) := by
  norm_num [checked]

theorem checked_zero_delay (L : ℤ) :
    checked ⟨0,L⟩ = .error "delay_bram_en_plus: nonpositive resolved delay" := by
  simp [checked]

theorem checked_negative_latency (D L : ℤ) (hD : 0 < D) (hL : L < 0) :
    checked ⟨D,L⟩ = .error "delay_bram_en_plus: negative resolved latency" := by
  simp [checked, show ¬ D ≤ 0 by omega, hL]

theorem checked_success (D L : ℕ) (hD : 0 < D) :
    checked ⟨D,L⟩ = .ok (delayBramEnPlusDrawing D L) := by
  simp [checked, show D ≠ 0 by omega, show ¬ ((L : ℤ) < 0) by omega]

abbrev Inputs := Array (Array (Option TV))

/-- Input lookup only; independent specifications do not invoke the interpreter. -/
def sample (ins : Inputs) (j t : ℕ) : Option TV :=
  (ins.getD j #[]).getD t none

def enabled (ins : Inputs) (t : ℕ) : Bool :=
  match sample ins 1 t with | none => false | some v => v.bits != 0

def address (D : ℕ) (ins : Inputs) (t : ℕ) : ℕ := enabledCount (enabled ins) t % D

def bootTy (ins : Inputs) : Ty :=
  match sample ins 0 0 with | none => {w:=1} | some v => v.ty

/-- Timestamp of the last successful write to an address. This independent
event log has no primitive state, Array.set!, netlist, or execution call. Missing
data can advance the counter without writing, so older origins remain visible. -/
def lastWrite (D : ℕ) (ins : Inputs) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | t+1, a =>
    if enabled ins t = true ∧ (sample ins 0 t).isSome = true ∧ address D ins t = a
    then some t else lastWrite D ins t a

def cellValue (D : ℕ) (ins : Inputs) (t a : ℕ) : ℕ :=
  ((lastWrite D ins t a).bind (fun n => (sample ins 0 n).map TV.bits)).getD 0

/-- Public RAM contract: unconditional clock pipeline, read before any write,
latched initial format, optional read only when data and control are present. -/
def optionalDataSpec (D L : ℕ) (ins : Inputs) (t : ℕ) : Option TV :=
  if t < L then some ⟨bootTy ins,0⟩ else do
    let _ ← sample ins 0 (t-L)
    let _ ← sample ins 1 (t-L)
    pure ⟨bootTy ins, cellValue D ins (t-L) (address D ins (t-L))⟩

/-- Core ordinary-delay convention: current presence guards delayed validity;
startup uses the current control's metadata and zero bits. -/
def optionalValidSpec (L : ℕ) (ins : Inputs) (t : ℕ) : Option TV := do
  let now ← sample ins 1 t
  if L ≤ t then sample ins 1 (t-L) else pure {now with bits := 0}

def outputSpec (D L : ℕ) (ins : Inputs) (T : ℕ) : Inputs :=
  #[(List.range (T+1)).toArray.map (optionalDataSpec D L ins),
    (List.range (T+1)).toArray.map (optionalValidSpec L ins)]

theorem sample_eq (ins : Inputs) (j t : ℕ) :
    sample ins j t = (ins[j]?.bind (·[t]?)).getD none := by
  cases h : ins[j]? <;> simp [sample, Array.getD_eq_getD_getElem?, h]

theorem address_lt (D : ℕ) (hD : 0 < D) (ins : Inputs) (t : ℕ) :
    address D ins t < D := Nat.mod_lt _ hD

theorem lastWrite_before (D : ℕ) (ins : Inputs) (t a n : ℕ)
    (h : lastWrite D ins t a = some n) : n < t := by
  induction t with
  | zero => simp [lastWrite] at h
  | succ t ih =>
    simp only [lastWrite] at h
    split_ifs at h with hw
    · cases h; omega
    · exact Nat.lt_succ_of_lt (ih h)

theorem lastWrite_event (D : ℕ) (ins : Inputs) (t a n : ℕ)
    (h : lastWrite D ins t a = some n) :
    enabled ins n = true ∧ (sample ins 0 n).isSome = true ∧ address D ins n = a := by
  induction t with
  | zero => simp [lastWrite] at h
  | succ t ih =>
    simp only [lastWrite] at h
    split_ifs at h with hw
    · cases h; exact hw
    · exact ih h

theorem lastWrite_initial (D : ℕ) (ins : Inputs) (a : ℕ) :
    lastWrite D ins 0 a = none ∧ cellValue D ins 0 a = 0 := ⟨rfl,rfl⟩

theorem cellValue_step (D : ℕ) (ins : Inputs) (t a : ℕ) :
    cellValue D ins (t+1) a =
      match sample ins 0 t, sample ins 1 t with
      | some d, some e => if e.bits ≠ 0 ∧ address D ins t = a then d.bits
          else cellValue D ins t a
      | _, _ => cellValue D ins t a := by
  cases hd : sample ins 0 t <;> cases he : sample ins 1 t <;>
    simp [cellValue, lastWrite, enabled, hd, he]
  split_ifs <;> simp [hd]

/-- Source graph inventory, including both physical outputs and absence of reset. -/
theorem structure_inventory (D L : ℕ) :
    (delayBramEnPlusDrawing D L).blocks.length = 7 ∧
    (delayBramEnPlusDrawing D L).wires.length = 7 ∧
    (delayBramEnPlusDrawing D L).driver .ram 1 = some (.counter,1) ∧
    (delayBramEnPlusDrawing D L).driver .ram 2 = some (.din,1) ∧
    (delayBramEnPlusDrawing D L).driver .ram 3 = some (.en,1) ∧
    (delayBramEnPlusDrawing D L).driver .counter 1 = some (.en,1) ∧
    (delayBramEnPlusDrawing D L).driver .validDelay 1 = some (.en,1) ∧
    (delayBramEnPlusDrawing D L).driver .dout 1 = some (.ram,1) ∧
    (delayBramEnPlusDrawing D L).driver .valid 1 = some (.validDelay,1) := by
  simp [delayBramEnPlusDrawing, Netlist.driver]

/-- Exact ordered block inventory of the static seven-node subsystem. -/
theorem drawing_blocks_exact (D L : ℕ) :
    (delayBramEnPlusDrawing D L).blocks =
      [(.din, .inport 1), (.en, .inport 2), (.counter, delayBramEnPlusCounter D),
       (.validDelay, .delay L false), (.ram, delayBramEnPlusRam D L),
       (.dout, .outport 1), (.valid, .outport 2)] := rfl

/-- Exact ordered wire inventory of the static seven-node subsystem. -/
theorem drawing_wires_exact (D L : ℕ) :
    (delayBramEnPlusDrawing D L).wires =
      [⟨.ram, 1, .dout, 1⟩, ⟨.counter, 1, .ram, 1⟩, ⟨.din, 1, .ram, 2⟩,
       ⟨.en, 1, .ram, 3⟩, ⟨.en, 1, .counter, 1⟩, ⟨.en, 1, .validDelay, 1⟩,
       ⟨.validDelay, 1, .valid, 1⟩] := rfl

/-- Exact SLX block names for all seven static subsystem nodes. -/
theorem drawing_names_exact :
    delayBramEnPlusName .din = "din" ∧
    delayBramEnPlusName .en = "en" ∧
    delayBramEnPlusName .counter = "Counter" ∧
    delayBramEnPlusName .validDelay = "Delay" ∧
    delayBramEnPlusName .ram = "Single Port RAM" ∧
    delayBramEnPlusName .dout = "dout" ∧
    delayBramEnPlusName .valid = "valid" :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Complete modeled parameter inventory of the enabled count-limited Counter. -/
theorem counter_parameters_exact (D : ℕ) :
    delayBramEnPlusCounter D =
      .lib "xbsIndex_r4/Counter"
        [("cnt_type", "Count Limited"), ("cnt_to", toString (D - 1)), ("operation", "Up"),
         ("start_count", "0"), ("cnt_by_val", "1"), ("arith_type", "Unsigned"),
         ("n_bits", toString (delayBramBitwidth D)), ("bin_pt", "0"),
         ("load_pin", "off"), ("rst", "off"), ("en", "on"),
         ("use_behavioral_HDL", "off"), ("implementation", "Fabric"), ("use_rpm", "off")]
        1 1 (countLimitedSem (delayBramBitwidth D) (D - 1) true) := rfl

/-- Complete modeled parameter inventory of the read-before-write Single Port RAM. -/
theorem ram_parameters_exact (D L : ℕ) :
    delayBramEnPlusRam D L =
      .lib "xbsIndex_r4/Single Port RAM"
        [("depth", toString (2 ^ delayBramBitwidth D)), ("initVector", "0"),
         ("distributed_mem", "Block RAM"), ("write_mode", "Read Before Write"),
         ("rst", "off"), ("init_reg", "0"), ("en", "off"),
         ("optimize_latency", "off"), ("latency", toString L), ("optimize", "Area")]
        3 1 (spramSem (2 ^ delayBramBitwidth D) L false) := rfl

/-- Modeled primitive binding of the ungated valid-sideband Delay. -/
theorem valid_delay_parameters_exact (D L : ℕ) :
    (delayBramEnPlusDrawing D L).prim .validDelay = some (.delay L false) := by
  simp [Netlist.prim, delayBramEnPlusDrawing]

/-- Exact-natural address width floor matching `max(..., 2)`. -/
theorem bitwidth_ge_two (D : ℕ) : 2 ≤ delayBramBitwidth D :=
  Nat.le_max_left _ _

/-- Exact-natural address capacity: both `D - 1` (counter terminal) and `D` fit in `2 ^ BitWidth`. -/
theorem bitwidth_fits_strict (D : ℕ) (hD : 0 < D) :
    D - 1 < 2 ^ delayBramBitwidth D ∧ D ≤ 2 ^ delayBramBitwidth D := by
  have h := delayBramBitwidth_fits D
  exact ⟨by omega, h⟩

/-- Exact-natural minimality of `delayBramBitwidth` above the two-bit floor. -/
theorem bitwidth_minimal (D w : ℕ) (hD : 0 < D) (hw : 2 ≤ w) (hfit : D ≤ 2 ^ w) :
    delayBramBitwidth D ≤ w := by
  unfold delayBramBitwidth
  refine Nat.max_le.mpr ⟨hw, ?_⟩
  by_cases h1 : D = 1
  · subst h1
    simp
    omega
  · have hpos : D - 1 ≠ 0 := by omega
    have hlt : D - 1 < 2 ^ w := by omega
    have hlog := (Nat.log2_lt hpos).mpr hlt
    omega

/-- Exact-natural width at every power of two `2^k` (`k ≥ 2`). -/
theorem bitwidth_power_of_two (k : ℕ) (hk : 2 ≤ k) :
    delayBramBitwidth (2 ^ k) = k := by
  apply Nat.le_antisymm
  · exact bitwidth_minimal (2 ^ k) k (Nat.pow_pos (by omega)) hk (le_refl _)
  · have hfit := delayBramBitwidth_fits (2 ^ k)
    by_contra hlt
    have hpow : 2 ^ delayBramBitwidth (2 ^ k) < 2 ^ k :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    omega

/-- Exact-natural width just above every power of two `2^k + 1` (`k ≥ 1`). -/
theorem bitwidth_above_power_of_two (k : ℕ) (hk : 1 ≤ k) :
    delayBramBitwidth (2 ^ k + 1) = k + 1 := by
  apply Nat.le_antisymm
  · refine bitwidth_minimal (2 ^ k + 1) (k + 1) (Nat.succ_pos _) (by omega) ?_
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    rw [Nat.pow_succ]
    omega
  · have hfit := delayBramBitwidth_fits (2 ^ k + 1)
    by_contra hlt
    have hpow : 2 ^ delayBramBitwidth (2 ^ k + 1) ≤ 2 ^ k :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-- Exact-natural widths at the CASPER-346 binary64 divergence thresholds (`2^49+1`, `2^50+1`).
The unpatched SLX inline mask `ceil(log2(DelayLen))` rounds down under IEEE-754 binary64,
which remains an explicit external boundary of the resolved exact-natural model. -/
theorem bitwidth_casper346_boundary :
    delayBramBitwidth (2 ^ 49) = 49 ∧
    delayBramBitwidth (2 ^ 49 + 1) = 50 ∧
    delayBramBitwidth (2 ^ 50 + 1) = 51 :=
  ⟨bitwidth_power_of_two 49 (by omega),
   bitwidth_above_power_of_two 49 (by omega),
   bitwidth_above_power_of_two 50 (by omega)⟩

/-- Exact-natural terminal bound at the CASPER-415 binary64 threshold (`2^54`).
Under binary64 evaluation in the unpatched SLX mask, `DelayLen - 1` rounds back to `2^54`. -/
theorem bitwidth_casper415_boundary :
    delayBramBitwidth (2 ^ 54) = 54 ∧
    2 ^ 54 - 1 < 2 ^ delayBramBitwidth (2 ^ 54) :=
  ⟨bitwidth_power_of_two 54 (by omega),
   (bitwidth_fits_strict (2 ^ 54) (Nat.pow_pos (by omega))).1⟩

end Casper.Blocks.DelayBramEnPlusComplete
