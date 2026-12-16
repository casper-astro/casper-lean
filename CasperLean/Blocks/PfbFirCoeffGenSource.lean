import CasperLean.Core.Ports
import CasperLean.Blocks.PfbCoeffGenRuntime

/-!
Pinned `casper_library_pfbs/pfb_fir_coeff_gen` source model at
`xzackli/mlib_devel@6989d899ee09873333fdad1b6c182869bcfa027f`.

This file models the resolved source planner, conditional half-ROM folding vs
unfolded full-table fallback, finite 2D bank-grid RAM layout search, one-row
(`phase_bits = 0`) address support, exact `uint64` `doubles2unsigned` masking
and packing, `sprintf('%.17g', fwidth)` / `bohamwin` / Python window dispatch,
explicit port A & B address implementations, MATLAB 11-class equality,
standalone vs cell-element `strcmp` / `get_var`, `same_state` v3 /
`same_state_exact` / `save_state` / `invalidate_state` / ROM cache invalidation,
`reuse_block` preserved omitted parameters, and short-circuit child errors.
MATLAB floating-point evaluation and unset System Generator defaults remain
explicit external correspondence boundaries and are never correctness axioms.
-/
namespace Casper.PfbFirCoeffGen

def sourceRevision : String := "6989d899ee09873333fdad1b6c182869bcfa027f"
def catalogEntry : String := "casper_library_pfbs/pfb_fir_coeff_gen"

/-! ## Core geometry, configuration, and conditional folding -/

def ceilDiv (n d : Nat) : Nat := (n + d - 1) / d
def ceilLog2 (n : Nat) : Nat := if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1
def bankSize : Nat := 131072

structure Config where
  pfbSize : Nat
  nInputs : Nat
  taps : Nat
  width : Nat
  fan : Nat
  bram : Nat
  async : Bool
  area : Bool
  maxFanout : Nat
  addLatency : Int
  window : String
  fwidthNumerator : Int
  fwidthDenominator : Nat
  folded : Bool
  deriving DecidableEq, Repr

def Config.phaseBits (c : Config) : Nat := c.pfbSize - c.nInputs
def Config.lanes (c : Config) : Nat := 2 ^ c.nInputs
def Config.points (c : Config) : Nat := 2 ^ c.pfbSize
def Config.depth (c : Config) : Nat := 2 ^ c.phaseBits
def Config.half (c : Config) : Nat := c.lanes * (c.taps / 2)
def Config.count (c : Config) : Nat := 2 * c.half
def Config.storedTaps (c : Config) : Nat := if c.folded then c.taps / 2 else c.taps
def Config.romColumns (c : Config) : Nat := c.lanes * c.storedTaps
def Config.latency (c : Config) : Nat := c.fan + c.bram
def Config.halfWidth (c : Config) : Nat := c.half * c.width
def Config.romBusWidth (c : Config) : Nat := c.romColumns * c.width
def Config.packedWidth (c : Config) : Nat := c.count * c.width
def Config.bankCount (c : Config) : Nat := ceilDiv c.depth bankSize
def Config.rowsPerBank (c : Config) : Nat := min c.depth bankSize
def Config.bankDepth (c : Config) : Nat := max c.rowsPerBank 2
def Config.physAddrBits (c : Config) : Nat := ceilLog2 c.bankDepth

def Config.Valid (c : Config) : Prop :=
  c.nInputs ≤ c.pfbSize ∧ 4 ≤ c.taps ∧ c.taps % 2 = 0 ∧
  0 < c.width ∧ 0 < c.maxFanout ∧ 0 < c.fwidthDenominator

instance (c : Config) : Decidable c.Valid := inferInstanceAs (Decidable
  (c.nInputs ≤ c.pfbSize ∧ 4 ≤ c.taps ∧ c.taps % 2 = 0 ∧
  0 < c.width ∧ 0 < c.maxFanout ∧ 0 < c.fwidthDenominator))

theorem Config.lanes_pos (c : Config) : 0 < c.lanes := Nat.pow_pos (by decide)
theorem Config.depth_pos (c : Config) : 0 < c.depth := Nat.pow_pos (by decide)

theorem Config.geometry (c : Config) (h : c.nInputs ≤ c.pfbSize) :
    c.depth * c.lanes = c.points := by
  simp only [Config.depth, Config.phaseBits, Config.lanes, Config.points]
  rw [← Nat.pow_add, Nat.sub_add_cancel h]

theorem Config.bankDepth_ge_two (c : Config) : 2 ≤ c.bankDepth :=
  Nat.le_max_right _ _

/-- CASPER-188: `bus_dual_port_ram_init.m:148,158-160` enforces `min_depth = 2`
for equal-width Block RAM, so `a_phys_bits = b_phys_bits = ceil(log2(bank_depth)) ≥ 1`
even when `nInputs = pfbSize` (`depth = 1`). -/
theorem phys_addr_bits_positive (c : Config) : 1 ≤ c.physAddrBits := by
  have h2 := c.bankDepth_ge_two
  simp only [Config.physAddrBits, ceilLog2]
  have hne : ¬c.bankDepth ≤ 1 := by omega
  simp only [hne, ↓reduceIte]
  omega

theorem zero_address_width (c : Config) (h : c.nInputs = c.pfbSize) :
    c.depth = 1 ∧ c.phaseBits = 0 ∧ c.physAddrBits = 1 := by
  have hp : c.phaseBits = 0 := by simp [Config.phaseBits, h]
  have hd : c.depth = 1 := by simp [Config.depth, hp]
  have hr : c.rowsPerBank = 1 := by simp [Config.rowsPerBank, hd, bankSize]
  have hb : c.bankDepth = 2 := by simp [Config.bankDepth, hr]
  exact ⟨hd, hp, by simp [Config.physAddrBits, hb, ceilLog2]⟩

theorem valid_output_count (c : Config) (he : c.taps % 2 = 0) :
    c.count = c.lanes * c.taps := by
  have ht : 2 * (c.taps / 2) = c.taps := by omega
  simp only [Config.count, Config.half]
  calc
    2 * (c.lanes * (c.taps / 2)) = c.lanes * (2 * (c.taps / 2)) := by
      simp [Nat.mul_assoc, Nat.mul_comm]
    _ = c.lanes * c.taps := by rw [ht]

theorem valid_output_width (c : Config) (he : c.taps % 2 = 0) :
    c.packedWidth = c.lanes * c.taps * c.width := by
  rw [Config.packedWidth, valid_output_count c he]

theorem rom_columns_by_mode (c : Config) (he : c.taps % 2 = 0) :
    (c.folded = true → c.romColumns = c.half ∧ c.romBusWidth = c.halfWidth) ∧
    (c.folded = false → c.romColumns = c.count ∧ c.romBusWidth = c.packedWidth) := by
  constructor
  · intro hf
    simp [Config.romColumns, Config.storedTaps, Config.half, Config.romBusWidth,
      Config.halfWidth, hf]
  · intro hf
    have hc := valid_output_count c he
    simp [Config.romColumns, Config.storedTaps, Config.romBusWidth, Config.packedWidth, hf, hc]

/-! ## Finite 2D bank-grid layout search (CASPER-330) -/

def chunks (bits width : Nat) : Nat := ceilDiv bits width

def initialChunkWidth (c : Config) : Nat :=
  if c.area then
    if c.rowsPerBank ≥ 4096 then 9 else if c.rowsPerBank ≥ 2048 then 18 else 36
  else if c.rowsPerBank ≥ 32768 then 1 else if c.rowsPerBank ≥ 16384 then 2
  else if c.rowsPerBank ≥ 8192 then 4 else if c.rowsPerBank ≥ 4096 then 9
  else if c.rowsPerBank ≥ 2048 then 18 else 36

def AllowedChunkWidth (width : Nat) : Prop :=
  width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 9 ∨ width = 18 ∨ width = 36

theorem initial_chunk_width_allowed (c : Config) : AllowedChunkWidth (initialChunkWidth c) := by
  unfold initialChunkWidth
  split
  · split
    · simp [AllowedChunkWidth]
    · split <;> simp [AllowedChunkWidth]
  · split
    · simp [AllowedChunkWidth]
    · split
      · simp [AllowedChunkWidth]
      · split
        · simp [AllowedChunkWidth]
        · split
          · simp [AllowedChunkWidth]
          · split <;> simp [AllowedChunkWidth]

/-- Finite candidate widths of `bus_dual_port_ram_init.m:205-207` for equal-width
Block RAM (`lane_count = 1`): ascending subset of `[1, 2, 4, 9, 18, 36]`. -/
def layoutCandidates (c : Config) : List Nat :=
  [1, 2, 4, 9, 18, 36].filter (fun w => initialChunkWidth c ≤ w)

/-- Exact 2D bank-grid acceptance test of `bus_dual_port_ram_init.m:213-224`
(`bram_d = 55`, `maxy = 32768`, `bank_top = 8000`, `tile_rows = 128`,
`tile_pitch = 220`, `stride = 95`, `bus_expand_d = 10`, `yinc = 40`). -/
def layoutFits (total maxFanout banks w : Nat) : Bool :=
  let ctiv := ceilDiv total w
  let replication := ceilDiv ctiv maxFanout
  let span := max ctiv replication
  let bankWidth := 560 + 220 * ((span - 1) / 128)
  let inputPorts := 2 * ctiv + 6 * replication
  let spacing := min 10 (max 1 (4096 / inputPorts))
  let bankHeight := 20 + max (max (400 + spacing * inputPorts) (40 + 95 * min 128 span))
    (2 * (10 * ctiv + 40))
  decide (ctiv * 55 ≤ 32768) && decide (banks ≤ (24767 / bankHeight) * (32317 / bankWidth))

/-- Result of the finite `for max_word_size = candidates` search: the first
candidate satisfying `layoutFits`, or `none` (raising the explicit layout
overflow error at `candidates(end) = 36`). Never diverges. -/
def layoutWordSize? (c : Config) : Option Nat :=
  (layoutCandidates c).find? (fun w => layoutFits c.romBusWidth c.maxFanout c.bankCount w)

theorem layout_candidates_nonempty_and_bounded (c : Config) :
    36 ∈ layoutCandidates c ∧ (layoutCandidates c).length ≤ 6 ∧
    ∀ w ∈ layoutCandidates c, AllowedChunkWidth w := by
  have ha := initial_chunk_width_allowed c
  rcases ha with h | h | h | h | h | h <;>
    simp [layoutCandidates, h, AllowedChunkWidth]

/-- CASPER-330: the candidate loop always terminates in at most six steps,
either returning a fitting width in `[1, 2, 4, 9, 18, 36]` or proving every
candidate fails (triggering the explicit `error(...)`, never an infinite loop). -/
theorem layout_search_total (c : Config) :
    (∃ w, layoutWordSize? c = some w ∧ w ∈ layoutCandidates c ∧
      layoutFits c.romBusWidth c.maxFanout c.bankCount w = true) ∨
    (layoutWordSize? c = none ∧
      ∀ w ∈ layoutCandidates c,
        layoutFits c.romBusWidth c.maxFanout c.bankCount w = false) := by
  cases h : layoutWordSize? c with
  | some w =>
    left
    refine ⟨w, rfl, ?_, ?_⟩
    · exact List.mem_of_find?_eq_some h
    · exact List.find?_some h
  | none =>
    right
    refine ⟨rfl, ?_⟩
    intro w hw
    exact Bool.eq_false_iff.mpr (List.find?_eq_none.mp h w hw)

theorem layout_cap_exact (bits : Nat) :
    decide (chunks bits 36 * 55 ≤ 32768) = true ↔ bits ≤ 21420 := by
  change decide (((bits + 36 - 1) / 36) * 55 ≤ 32768) = true ↔ bits ≤ 21420
  simp only [decide_eq_true_eq]
  omega

theorem layoutFits_tile_cap (total maxFanout banks w : Nat)
    (h : layoutFits total maxFanout banks w = true) :
    chunks total w * 55 ≤ 32768 := by
  simp only [layoutFits, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem layoutFits_max_width_bound (total maxFanout banks w : Nat)
    (hw : AllowedChunkWidth w) (h : layoutFits total maxFanout banks w = true) :
    total ≤ 21420 := by
  have ht := layoutFits_tile_cap total maxFanout banks w h
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [chunks, ceilDiv] at ht <;> omega

theorem single_bank_layout_fits (total maxFanout : Nat)
    (hpos : 0 < total) (hcap : total ≤ 21420) (hf : 0 < maxFanout) :
    layoutFits total maxFanout 1 36 = true := by
  simp only [layoutFits, Bool.and_eq_true, decide_eq_true_eq]
  have hctiv_pos : 1 ≤ ceilDiv total 36 := by simp [ceilDiv]; omega
  have hctiv_le : ceilDiv total 36 ≤ 595 := by simp [ceilDiv]; omega
  have hrep_le : ceilDiv (ceilDiv total 36) maxFanout ≤ ceilDiv total 36 := by
    simp only [ceilDiv]
    have h1 : total + 36 - 1 ≥ 36 := by omega
    have hdiv : (ceilDiv total 36 + maxFanout - 1) / maxFanout ≤ ceilDiv total 36 := by
      have hm : 1 ≤ maxFanout := hf
      have hmul : ceilDiv total 36 + maxFanout - 1 < (ceilDiv total 36 + 1) * maxFanout := by
        have hstep : ceilDiv total 36 * 1 ≤ ceilDiv total 36 * maxFanout :=
          Nat.mul_le_mul_left _ hm
        simp only [Nat.add_mul, Nat.one_mul]
        omega
      exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hmul))
    exact hdiv
  have hspan : max (ceilDiv total 36) (ceilDiv (ceilDiv total 36) maxFanout) ≤ 595 := by omega
  have hbw : 560 + 220 * ((max (ceilDiv total 36) (ceilDiv (ceilDiv total 36) maxFanout) - 1) / 128) ≤ 1440 := by
    omega
  have hbw_pos : 0 < 560 + 220 * ((max (ceilDiv total 36) (ceilDiv (ceilDiv total 36) maxFanout) - 1) / 128) := by
    omega
  have hcols : 1 ≤ 32317 / (560 + 220 * ((max (ceilDiv total 36) (ceilDiv (ceilDiv total 36) maxFanout) - 1) / 128)) := by
    exact Nat.le_div_iff_mul_le hbw_pos |>.mpr (by omega)
  have hports_le : 2 * ceilDiv total 36 + 6 * ceilDiv (ceilDiv total 36) maxFanout ≤ 4760 := by omega
  have hsp_le : min 10 (max 1 (4096 / (2 * ceilDiv total 36 + 6 * ceilDiv (ceilDiv total 36) maxFanout))) *
      (2 * ceilDiv total 36 + 6 * ceilDiv (ceilDiv total 36) maxFanout) ≤ 4760 := by
    generalize hp_eq : 2 * ceilDiv total 36 + 6 * ceilDiv (ceilDiv total 36) maxFanout = p at hports_le ⊢
    by_cases hp : p ≤ 4096
    · have hp0 : 0 < p := by
        rw [← hp_eq]
        omega
      have h1 : min 10 (max 1 (4096 / p)) ≤ 4096 / p := by
        have hq : 1 ≤ 4096 / p := (Nat.le_div_iff_mul_le hp0).mpr (by omega)
        have hmx : max 1 (4096 / p) = 4096 / p := Nat.max_eq_right hq
        rw [hmx]
        exact Nat.min_le_right 10 (4096 / p)
      have h2 := Nat.mul_le_mul_right p h1
      have h3 : (4096 / p) * p ≤ 4096 := Nat.div_mul_le_self 4096 p
      omega
    · have hq : 4096 / p = 0 := Nat.div_eq_of_lt (by omega)
      simp only [hq, show max 1 0 = 1 by decide, show min 10 1 = 1 by decide, Nat.one_mul]
      omega
  have hbh_le :
      20 + max (max (400 + min 10 (max 1 (4096 / (2 * ceilDiv total 36 + 6 * ceilDiv (ceilDiv total 36) maxFanout))) *
        (2 * ceilDiv total 36 + 6 * ceilDiv (ceilDiv total 36) maxFanout))
        (40 + 95 * min 128 (max (ceilDiv total 36) (ceilDiv (ceilDiv total 36) maxFanout))))
        (2 * (10 * ceilDiv total 36 + 40)) ≤ 12220 := by
    omega
  have hbh_pos :
      0 < 20 + max (max (400 + min 10 (max 1 (4096 / (2 * ceilDiv total 36 + 6 * ceilDiv (ceilDiv total 36) maxFanout))) *
        (2 * ceilDiv total 36 + 6 * ceilDiv (ceilDiv total 36) maxFanout))
        (40 + 95 * min 128 (max (ceilDiv total 36) (ceilDiv (ceilDiv total 36) maxFanout))))
        (2 * (10 * ceilDiv total 36 + 40)) := by
    omega
  have hrows : 1 ≤ 24767 /
      (20 + max (max (400 + min 10 (max 1 (4096 / (2 * ceilDiv total 36 + 6 * ceilDiv (ceilDiv total 36) maxFanout))) *
        (2 * ceilDiv total 36 + 6 * ceilDiv (ceilDiv total 36) maxFanout))
        (40 + 95 * min 128 (max (ceilDiv total 36) (ceilDiv (ceilDiv total 36) maxFanout))))
        (2 * (10 * ceilDiv total 36 + 40))) := by
    exact Nat.le_div_iff_mul_le hbh_pos |>.mpr (by omega)
  refine ⟨by omega, ?_⟩
  exact Nat.mul_pos hrows hcols

theorem Config.halfWidth_pos (c : Config) (hv : c.Valid) : 0 < c.halfWidth := by
  have ht : 0 < c.taps / 2 := by have := hv.2.1; omega
  exact Nat.mul_pos (Nat.mul_pos c.lanes_pos ht) hv.2.2.2.1

theorem Config.romBusWidth_pos (c : Config) (hv : c.Valid) : 0 < c.romBusWidth := by
  have ht : 0 < c.storedTaps := by
    simp only [Config.storedTaps]
    split <;> have := hv.2.1 <;> omega
  exact Nat.mul_pos (Nat.mul_pos c.lanes_pos ht) hv.2.2.2.1

theorem source_layout_terminates (c : Config) (hv : c.Valid)
    (hbank : c.bankCount = 1) (hcap : c.romBusWidth ≤ 21420) :
    ∃ w, layoutWordSize? c = some w ∧ AllowedChunkWidth w ∧
      layoutFits c.romBusWidth c.maxFanout c.bankCount w = true := by
  have h36mem := (layout_candidates_nonempty_and_bounded c).1
  have h36fit : layoutFits c.romBusWidth c.maxFanout c.bankCount 36 = true := by
    rw [hbank]
    exact single_bank_layout_fits c.romBusWidth c.maxFanout (c.romBusWidth_pos hv) hcap hv.2.2.2.2.1
  rcases layout_search_total c with ⟨w, hws, hmem, hfit⟩ | ⟨_, hnone⟩
  · exact ⟨w, hws, (layout_candidates_nonempty_and_bounded c).2.2 w hmem, hfit⟩
  · have := hnone 36 h36mem
    simp [h36fit] at this

theorem source_layout_stops (c : Config) (hv : c.Valid) (w : Nat)
    (hw : layoutWordSize? c = some w) :
    0 < chunks c.romBusWidth w ∧ AllowedChunkWidth w ∧
    layoutFits c.romBusWidth c.maxFanout c.bankCount w = true := by
  have hmem := List.mem_of_find?_eq_some hw
  have hall := (layout_candidates_nonempty_and_bounded c).2.2 w hmem
  have hfit := List.find?_some hw
  have hpos := c.romBusWidth_pos hv
  refine ⟨?_, hall, hfit⟩
  rcases hall with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [chunks, ceilDiv] <;> omega

/-! ## Raw configuration and exhaustive seven-case planner -/

structure RawConfig where
  pfbSize : Int
  nInputs : Int
  taps : Int
  width : Int
  fan : Int
  bram : Int
  async : String
  optimization : String
  maxFanout : Int
  addLatency : Int
  window : String
  fwidthNumerator : Int
  fwidthDenominator : Int
  folded : Bool
  deriving DecidableEq, Repr

def maskDefaults : RawConfig :=
  ⟨5, 0, 0, 12, 1, 2, "off", "Area", 1, 1, "hamming", 1, 1, true⟩

def fallbackDefaults : RawConfig :=
  ⟨5, 2, 4, 18, 2, 2, "off", "Area", 1, 1, "hamming", 1, 1, true⟩

/-- A representation-domain check, not an invented MATLAB validation guard. -/
def RawConfig.resolved (r : RawConfig) : Prop :=
  0 ≤ r.nInputs ∧ r.nInputs ≤ r.pfbSize ∧ 0 < r.width ∧
  0 ≤ r.fan ∧ 0 ≤ r.bram ∧ 0 < r.maxFanout ∧
  0 < r.fwidthDenominator ∧ (r.async = "on" ∨ r.async = "off") ∧
  (r.optimization = "Area" ∨ r.optimization = "Speed")

instance (r : RawConfig) : Decidable r.resolved := inferInstanceAs (Decidable
  (0 ≤ r.nInputs ∧ r.nInputs ≤ r.pfbSize ∧ 0 < r.width ∧
  0 ≤ r.fan ∧ 0 ≤ r.bram ∧ 0 < r.maxFanout ∧
  0 < r.fwidthDenominator ∧ (r.async = "on" ∨ r.async = "off") ∧
  (r.optimization = "Area" ∨ r.optimization = "Speed")))

def RawConfig.toConfig (r : RawConfig) : Config :=
  { pfbSize := r.pfbSize.toNat, nInputs := r.nInputs.toNat, taps := r.taps.toNat
    width := r.width.toNat, fan := r.fan.toNat, bram := r.bram.toNat
    async := r.async == "on", area := r.optimization == "Area"
    maxFanout := r.maxFanout.toNat, addLatency := r.addLatency, window := r.window
    fwidthNumerator := r.fwidthNumerator, fwidthDenominator := r.fwidthDenominator.toNat
    folded := r.folded }

inductive InitResult where
  | empty
  | tooFewTaps
  | oddTaps
  | externalResolution
  | ramLayoutOverflow
  | mungeSliceLimit
  | ready (config : Config)
  deriving DecidableEq, Repr

/-- Exhaustive seven-case source planner matching `pfb_fir_coeff_gen_init.m:65-84,
211-257`, `bus_dual_port_ram_init.m:205-229`, and `munge_init.m:90-92`:
1. `n_taps == 0` -> empty library configuration;
2. `n_taps < 4` -> literal minimum-tap error;
3. `mod(n_taps, 2) ~= 0` -> literal even-tap error;
4. unresolved raw domain -> explicit `externalResolution` boundary;
5. infeasible 2D bank-grid RAM layout -> explicit `ramLayoutOverflow` error;
6. folded mode with `outputs_required > 1024` -> child `munge` 1024-Slice error;
7. otherwise `.ready r.toConfig` (including `nInputs = pfbSize`, `phase_bits = 0`). -/
def plan (r : RawConfig) : InitResult :=
  if r.taps = 0 then .empty
  else if r.taps < 4 then .tooFewTaps
  else if r.taps % 2 ≠ 0 then .oddTaps
  else if ¬r.resolved then .externalResolution
  else if (layoutWordSize? r.toConfig).isNone then .ramLayoutOverflow
  else if r.folded ∧ 1024 < r.toConfig.half then .mungeSliceLimit
  else .ready r.toConfig

theorem configuration_partition (r : RawConfig) :
    (r.taps = 0 ∧ plan r = .empty) ∨
    (r.taps ≠ 0 ∧ r.taps < 4 ∧ plan r = .tooFewTaps) ∨
    (4 ≤ r.taps ∧ r.taps % 2 ≠ 0 ∧ plan r = .oddTaps) ∨
    (4 ≤ r.taps ∧ r.taps % 2 = 0 ∧ ¬r.resolved ∧
      plan r = .externalResolution) ∨
    (4 ≤ r.taps ∧ r.taps % 2 = 0 ∧ r.resolved ∧
      (layoutWordSize? r.toConfig).isNone = true ∧ plan r = .ramLayoutOverflow) ∨
    (4 ≤ r.taps ∧ r.taps % 2 = 0 ∧ r.resolved ∧
      (layoutWordSize? r.toConfig).isSome = true ∧
      r.folded = true ∧ 1024 < r.toConfig.half ∧ plan r = .mungeSliceLimit) ∨
    (4 ≤ r.taps ∧ r.taps % 2 = 0 ∧ r.resolved ∧
      (layoutWordSize? r.toConfig).isSome = true ∧
      (r.folded = false ∨ r.toConfig.half ≤ 1024) ∧
      plan r = .ready r.toConfig) := by
  by_cases hz : r.taps = 0
  · exact Or.inl ⟨hz, by simp [plan, hz]⟩
  by_cases hl : r.taps < 4
  · exact Or.inr (Or.inl ⟨hz, hl, by simp [plan, hz, hl]⟩)
  by_cases ho : r.taps % 2 ≠ 0
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, ho, by simp [plan, hz, hl, ho]⟩))
  by_cases hr : r.resolved
  · cases hlay : layoutWordSize? r.toConfig with
    | none =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by omega, by omega, hr, by simp, by simp [plan, hz, hl, ho, hr, hlay]⟩))))
    | some w =>
      by_cases hm : r.folded ∧ 1024 < r.toConfig.half
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨by omega, by omega, hr, by simp, hm.1, hm.2,
            by simp [plan, hz, hl, ho, hr, hlay, hm]⟩)))))
      · have hok : r.folded = false ∨ r.toConfig.half ≤ 1024 := by
          cases hf : r.folded with
          | false => exact Or.inl rfl
          | true =>
            right
            by_cases hle : r.toConfig.half ≤ 1024
            · exact hle
            · exact False.elim (hm ⟨hf, by omega⟩)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨by omega, by omega, hr, by simp, hok,
            by simp [plan, hz, hl, ho, hr, hlay, hm]⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨by omega, by omega, hr, by simp [plan, hz, hl, ho, hr]⟩)))

theorem empty_priority (r : RawConfig) (h : r.taps = 0) : plan r = .empty := by
  simp [plan, h]

theorem validation_min_before_odd (r : RawConfig) (h : r.taps < 0) :
    plan r = .tooFewTaps := by
  have hz : r.taps ≠ 0 := by omega
  have hl : r.taps < 4 := by omega
  simp [plan, hz, hl]

/-- CASPER-280 (restated): `pfb_fir_coeff_gen_init.m:65-84` still rejects odd
taps `≥ 4` strictly after `n_taps == 0` and `n_taps < 4`, while upstream
`pfb_fir_generic` now validates even taps before calling this generator. -/
theorem raw_odd_rejection (r : RawConfig) (ht : 4 ≤ r.taps)
    (ho : r.taps % 2 ≠ 0) :
    plan r = .oddTaps ∧ r.taps ≠ 0 ∧ ¬r.taps < 4 := by
  have hz : r.taps ≠ 0 := by omega
  have hl : ¬r.taps < 4 := by omega
  exact ⟨by simp [plan, hz, hl, ho], hz, hl⟩

theorem raw_ram_layout_overflow (r : RawConfig) (hr : r.resolved)
    (ht : 4 ≤ r.taps) (he : r.taps % 2 = 0)
    (hlay : layoutWordSize? r.toConfig = none) : plan r = .ramLayoutOverflow := by
  have hz : r.taps ≠ 0 := by omega
  have hl : ¬r.taps < 4 := by omega
  simp [plan, hz, hl, he, hr, hlay]

theorem raw_munge_slice_limit (r : RawConfig) (hr : r.resolved)
    (ht : 4 ≤ r.taps) (he : r.taps % 2 = 0)
    (hlay : (layoutWordSize? r.toConfig).isSome = true)
    (hf : r.folded = true) (hlim : 1024 < r.toConfig.half) :
    plan r = .mungeSliceLimit := by
  have hz : r.taps ≠ 0 := by omega
  have hl : ¬r.taps < 4 := by omega
  have hnone : (layoutWordSize? r.toConfig).isNone = false := by
    cases h : layoutWordSize? r.toConfig <;> simp [h] at hlay ⊢
  simp [plan, hz, hl, he, hr, hnone, hf, hlim]

theorem raw_ready (r : RawConfig) (hr : r.resolved)
    (ht : 4 ≤ r.taps) (he : r.taps % 2 = 0)
    (hlay : (layoutWordSize? r.toConfig).isSome = true)
    (hmunge : r.folded = false ∨ r.toConfig.half ≤ 1024) :
    plan r = .ready r.toConfig := by
  have hz : r.taps ≠ 0 := by omega
  have hl : ¬r.taps < 4 := by omega
  have hnone : (layoutWordSize? r.toConfig).isNone = false := by
    cases h : layoutWordSize? r.toConfig <;> simp [h] at hlay ⊢
  have hnotm : ¬(r.folded = true ∧ 1024 < r.toConfig.half) := by
    rcases hmunge with hf | hle
    · simp [hf]
    · intro h; omega
  simp [plan, hz, hl, he, hr, hnone, hnotm]

/-- CASPER-188: one-row (`nInputs = pfbSize`, `phase_bits = 0`, `depth = 1`)
configurations now succeed as `.ready` using `phase_zero` and padded physical
depth 2 (`physAddrBits = 1`). -/
theorem one_row_source_ready (r : RawConfig) (hr : r.resolved)
    (ht : 4 ≤ r.taps) (he : r.taps % 2 = 0) (heq : r.nInputs = r.pfbSize)
    (hcap : r.toConfig.romBusWidth ≤ 21420)
    (hmunge : r.folded = false ∨ r.toConfig.half ≤ 1024) :
    plan r = .ready r.toConfig ∧ r.toConfig.phaseBits = 0 ∧
    r.toConfig.depth = 1 ∧ r.toConfig.physAddrBits = 1 := by
  have hv : r.toConfig.Valid := by
    rcases hr with ⟨hi, hip, hw, hf, hb, hm, hd, ha, ho⟩
    change r.nInputs.toNat ≤ r.pfbSize.toNat ∧ 4 ≤ r.taps.toNat ∧
      r.taps.toNat % 2 = 0 ∧ 0 < r.width.toNat ∧ 0 < r.maxFanout.toNat ∧
      0 < r.fwidthDenominator.toNat
    omega
  have hne : r.toConfig.nInputs = r.toConfig.pfbSize := by
    simp [RawConfig.toConfig, heq]
  have hz := zero_address_width r.toConfig hne
  have hbank : r.toConfig.bankCount = 1 := by
    simp [Config.bankCount, hz.1, ceilDiv, bankSize]
  obtain ⟨w, hws, _, _⟩ := source_layout_terminates r.toConfig hv hbank hcap
  have hsome : (layoutWordSize? r.toConfig).isSome = true := by simp [hws]
  exact ⟨raw_ready r hr ht he hsome hmunge, hz.2.1, hz.1, hz.2.2⟩

theorem raw_resolved_config_valid (r : RawConfig) (hr : r.resolved)
    (ht : 4 ≤ r.taps) (he : r.taps % 2 = 0) : r.toConfig.Valid := by
  rcases hr with ⟨hi, hip, hw, hf, hb, hm, hd, ha, ho⟩
  change r.nInputs.toNat ≤ r.pfbSize.toNat ∧ 4 ≤ r.taps.toNat ∧
    r.taps.toNat % 2 = 0 ∧ 0 < r.width.toNat ∧ 0 < r.maxFanout.toNat ∧
    0 < r.fwidthDenominator.toNat
  omega

theorem mask_is_empty : plan maskDefaults = .empty := by decide
theorem fallback_is_productive : plan fallbackDefaults = .ready fallbackDefaults.toConfig := by decide

theorem literal_mask_differences :
    maskDefaults.nInputs = 0 ∧ fallbackDefaults.nInputs = 2 ∧
    maskDefaults.taps = 0 ∧ fallbackDefaults.taps = 4 ∧
    maskDefaults.width = 12 ∧ fallbackDefaults.width = 18 ∧
    maskDefaults.fan = 1 ∧ fallbackDefaults.fan = 2 := by decide

/-! ## Coefficient indexing, `fwidth` `%.17g`, `bohamwin`, and window fallback -/

/-- Mathematical coefficient index, retaining tap, lane, and address identity. -/
def coefficientIndex (c : Config) (tap lane address : Nat) : Nat :=
  tap * c.points + lane + address * c.lanes

def columnIndex (c : Config) (column address : Nat) : Nat :=
  (column / c.lanes) * c.points + column % c.lanes + address * c.lanes

def helperConfig (c : Config) (lane : Nat) : Casper.PfbCoeffGen.Config :=
  { pfbSize := c.pfbSize, nInputs := c.nInputs, taps := c.taps, width := c.width
    lane := lane, fan := c.fan, bram := c.bram, debug := false, distributed := false
    window := c.window, fwidthNumerator := c.fwidthNumerator
    fwidthDenominator := c.fwidthDenominator }

def helperCoefficients (c : Config) (tap lane : Nat) :=
  Casper.PfbCoeffGen.helperCoefficients (helperConfig c lane) tap

def coefficientExpression (c : Config) (tap lane address : Nat) :=
  Casper.PfbCoeffGen.coefficientExpr (helperConfig c lane) tap address

/-- `pfb_fir_coeff_gen_init.m:153,187` formats `fwidth` with `sprintf('%.17g', fwidth)`
(IEEE-754 binary64 round-trip precision, fixing CASPER-064's 5-digit `num2str` truncation). -/
def fwidthFormatSpec : String := "%.17g"

theorem fwidth_sprintf_17g_contract (c : Config) (lane : Nat) :
    fwidthFormatSpec = "%.17g" ∧
    (helperConfig c lane).fwidthNumerator = c.fwidthNumerator ∧
    (helperConfig c lane).fwidthDenominator = c.fwidthDenominator :=
  ⟨rfl, rfl, rfl⟩

theorem helper_expression_mapping (c : Config) (tap lane : Nat) :
    helperCoefficients c tap lane =
      (List.range c.depth).map (coefficientExpression c tap lane) := by
  exact Casper.PfbCoeffGen.helper_coefficients_independent_spec (helperConfig c lane) tap

theorem helper_shape (c : Config) (tap lane : Nat) :
    (helperCoefficients c tap lane).length = c.depth := by
  exact Casper.PfbCoeffGen.helper_coefficients_length (helperConfig c lane) tap

theorem helper_config_valid (c : Config) (hv : c.Valid) (lane : Nat)
    (hl : lane < c.lanes) : (helperConfig c lane).Valid := by
  rcases hv with ⟨hg, ht, he, hw, hm, hd⟩
  change c.nInputs ≤ c.pfbSize ∧ 0 < c.taps ∧ 0 < c.width ∧
    lane < c.lanes ∧ 0 < c.fwidthDenominator
  exact ⟨hg, by omega, hw, hl, hd⟩

/-- Exact list of 18 `WindowType` options in `casper_library_pfbs.slx` (`mask.xml`). -/
def advertisedStockWindows : List String :=
  ["bartlett", "barthannwin", "blackman", "blackmanharris", "bohamwin",
   "chebwin", "flattopwin", "gausswin", "hamming", "hann", "kaiser",
   "nuttallwin", "parzenwin", "rectwin", "tukeywin", "triang"]

/-- CASPER-187: `pfb_coeff_gen_calc.m:60-62` and `python/window.py` both map the
legacy popup spelling `bohamwin` to `bohmanwin`. -/
theorem bohamwin_canonical_dispatch :
    Casper.PfbCoeffGen.canonicalWindow "bohamwin" = "bohmanwin" ∧
    Casper.PfbCoeffGen.Window.method "bohamwin" = some .bohmanwin ∧
    Casper.PfbCoeffGen.Window.method (Casper.PfbCoeffGen.canonicalWindow "bohamwin") = some .bohmanwin := by
  decide

/-- CASPER-192: every one of the 16 stock popup options in `mask.xml` (plus
`bohmanwin` and `hanning` aliases) dispatches to a stock recipe in `python/window.py`,
while `userwindow` dispatches to the user-supplied callable. -/
theorem all_advertised_windows_supported :
    advertisedStockWindows.all (fun name => (Casper.PfbCoeffGen.Window.method name).isSome) = true ∧
    Casper.PfbCoeffGen.Window.method "bohmanwin" = some .bohmanwin ∧
    Casper.PfbCoeffGen.Window.method "hanning" = some .hanning ∧
    Casper.PfbCoeffGen.Window.method "userwindow" = none := by
  decide

theorem pfb_fir_window_fallback_complete (o : Casper.PfbCoeffGen.Window.Math)
    (custom : Casper.PfbCoeffGen.Window.Custom) (w : Casper.PfbCoeffGen.Window.Stock)
    (c : Config) (hm : c.taps * c.points ≤ 2147483647) (s : List Rat) (indices : List Nat) :
    Casper.PfbCoeffGen.Window.calculate o custom (Casper.PfbCoeffGen.Window.advertised w)
        (c.taps * c.points) (fun _ _ => .undefined) .undefined (fun _ => some s) false indices =
      .ok (indices.map (fun i => if i = 0 then none
        else ((Casper.PfbCoeffGen.Window.vector o w (c.taps * c.points)).zipWith (· * ·) s)[i - 1]?)) :=
  (Casper.PfbCoeffGen.Window.stock_fallback o custom w (c.taps * c.points) hm s indices).1

theorem column_order (c : Config) (tap lane address : Nat) (hl : lane < c.lanes) :
    columnIndex c (tap * c.lanes + lane) address = coefficientIndex c tap lane address := by
  have hp := c.lanes_pos
  have hd : (tap * c.lanes + lane) / c.lanes = tap := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hl]
    simp
  simp [columnIndex, coefficientIndex, hd, Nat.add_mod, Nat.mod_eq_of_lt hl]

theorem coefficient_phase_bound (c : Config) (hg : c.nInputs ≤ c.pfbSize)
    (lane address : Nat) (hl : lane < c.lanes) (ha : address < c.depth) :
    lane + address * c.lanes < c.points := by
  have hm := Nat.mul_le_mul_right c.lanes (show address + 1 ≤ c.depth by omega)
  rw [c.geometry hg] at hm
  simp only [Nat.add_mul, Nat.one_mul] at hm
  omega

theorem coefficient_index_bound (c : Config) (hg : c.nInputs ≤ c.pfbSize)
    (tap lane address : Nat) (ht : tap < c.taps) (hl : lane < c.lanes)
    (ha : address < c.depth) : coefficientIndex c tap lane address < c.taps * c.points := by
  have hp := coefficient_phase_bound c hg lane address hl ha
  have hm := Nat.mul_le_mul_right c.points (show tap + 1 ≤ c.taps by omega)
  simp only [Nat.add_mul, Nat.one_mul] at hm
  simp only [coefficientIndex]
  omega

theorem coefficient_address_injective (c : Config) (tap lane a b : Nat)
    (h : coefficientIndex c tap lane a = coefficientIndex c tap lane b) : a = b := by
  have hm : a * c.lanes = b * c.lanes := by
    simp only [coefficientIndex] at h
    omega
  exact Nat.eq_of_mul_eq_mul_right c.lanes_pos hm

theorem mirror_is_involution (size index : Nat) (h : index < size) :
    size - 1 - (size - 1 - index) = index := by omega

theorem mirrored_index_in_range (size index : Nat) (h : index < size) :
    size - 1 - index < size := by omega

theorem coefficient_mirror_twice (c : Config) (tap lane address : Nat)
    (ht : tap < c.taps) (hl : lane < c.lanes) (ha : address < c.depth) :
    coefficientIndex c (c.taps - 1 - (c.taps - 1 - tap))
      (c.lanes - 1 - (c.lanes - 1 - lane))
      (c.depth - 1 - (c.depth - 1 - address)) = coefficientIndex c tap lane address := by
  rw [mirror_is_involution _ _ ht, mirror_is_involution _ _ hl, mirror_is_involution _ _ ha]

theorem half_column_decomposition (c : Config) (column : Nat) (hc : column < c.half) :
    column / c.lanes < c.taps / 2 ∧
    column = (column / c.lanes) * c.lanes + column % c.lanes := by
  have hd : (column / c.lanes) * c.lanes + column % c.lanes = column := by
    simpa [Nat.mul_comm] using Nat.div_add_mod column c.lanes
  constructor
  · by_cases hq : column / c.lanes < c.taps / 2
    · exact hq
    · have hm := Nat.mul_le_mul_left c.lanes
        (show c.taps / 2 ≤ column / c.lanes by omega)
      simp only [Config.half] at hc
      rw [Nat.mul_comm c.lanes (column / c.lanes)] at hm
      omega
  · exact hd.symm

theorem reverse_column_coordinates (c : Config) (column address : Nat)
    (hc : column < c.half) :
    columnIndex c (c.half - 1 - column) address =
      coefficientIndex c (c.taps / 2 - 1 - column / c.lanes)
        (c.lanes - 1 - column % c.lanes) address := by
  obtain ⟨hq, hd⟩ := half_column_decomposition c column hc
  have hr := Nat.mod_lt column c.lanes_pos
  have hqadd : (c.taps / 2 - 1 - column / c.lanes) + column / c.lanes + 1 =
      c.taps / 2 := by omega
  have hmul := congrArg (fun n : Nat => n * c.lanes) hqadd
  simp only [Nat.add_mul, Nat.one_mul] at hmul
  have hh : c.half = (c.taps / 2) * c.lanes := by
    simp [Config.half, Nat.mul_comm]
  have hrev : c.half - 1 - column =
      (c.taps / 2 - 1 - column / c.lanes) * c.lanes +
        (c.lanes - 1 - column % c.lanes) := by omega
  rw [hrev]
  apply column_order
  omega

theorem second_half_coordinates (c : Config) (column address : Nat)
    (hc : column < c.half) :
    columnIndex c (c.half + column) address =
      coefficientIndex c (c.taps / 2 + column / c.lanes)
        (column % c.lanes) address := by
  obtain ⟨hq, hd⟩ := half_column_decomposition c column hc
  have hr := Nat.mod_lt column c.lanes_pos
  have he : c.half + column =
      (c.taps / 2 + column / c.lanes) * c.lanes + column % c.lanes := by
    simp only [Nat.add_mul]
    have hh : c.half = (c.taps / 2) * c.lanes := by
      simp [Config.half, Nat.mul_comm]
    omega
  rw [he]
  exact column_order c _ _ _ hr

private theorem reflection_index_sum (c : Config) (hg : c.nInputs ≤ c.pfbSize)
    (tap lane address : Nat) (ht : tap < c.taps) (hl : lane < c.lanes)
    (ha : address < c.depth) :
    coefficientIndex c (c.taps - 1 - tap) (c.lanes - 1 - lane)
        (c.depth - 1 - address) + coefficientIndex c tap lane address + 1 =
      c.taps * c.points := by
  have htadd : (c.taps - 1 - tap) + tap + 1 = c.taps := by omega
  have haadd : (c.depth - 1 - address) + address + 1 = c.depth := by omega
  have hladd : (c.lanes - 1 - lane) + lane + 1 = c.lanes := by omega
  have htmul := congrArg (fun n : Nat => n * c.points) htadd
  have hamul := congrArg (fun n : Nat => n * c.lanes) haadd
  simp only [Nat.add_mul, Nat.one_mul] at htmul hamul
  rw [c.geometry hg] at hamul
  simp only [coefficientIndex]
  omega

/-- The folded-mode address-invert plus `munge` division reversal accesses the
globally reflected index `taps * points - 1 - columnIndex c (half + column) address`. -/
theorem source_reversed_half_global_index (c : Config) (hg : c.nInputs ≤ c.pfbSize)
    (he : c.taps % 2 = 0) (column address : Nat) (hc : column < c.half)
    (ha : address < c.depth) :
    columnIndex c (c.half - 1 - column) (c.depth - 1 - address) =
      c.taps * c.points - 1 - columnIndex c (c.half + column) address := by
  obtain ⟨hq, hd⟩ := half_column_decomposition c column hc
  have hr := Nat.mod_lt column c.lanes_pos
  have ht : c.taps / 2 + column / c.lanes < c.taps := by omega
  have htMirror : c.taps - 1 - (c.taps / 2 + column / c.lanes) =
      c.taps / 2 - 1 - column / c.lanes := by omega
  rw [reverse_column_coordinates c column _ hc, second_half_coordinates c column address hc]
  have hm := reflection_index_sum c hg (c.taps / 2 + column / c.lanes)
    (column % c.lanes) address ht hr ha
  rw [htMirror] at hm
  omega

def SymmetricCoefficients {α : Type u} (size : Nat) (coeff : Nat → α) : Prop :=
  ∀ k, k < size → coeff (size - 1 - k) = coeff k

theorem mirrored_value_if_symmetric {α : Type u} (c : Config) (coeff : Nat → α)
    (hg : c.nInputs ≤ c.pfbSize) (hs : SymmetricCoefficients (c.taps * c.points) coeff)
    (tap lane address : Nat) (ht : tap < c.taps) (hl : lane < c.lanes)
    (ha : address < c.depth) :
    coeff (coefficientIndex c (c.taps - 1 - tap) (c.lanes - 1 - lane)
      (c.depth - 1 - address)) = coeff (coefficientIndex c tap lane address) := by
  have hm := reflection_index_sum c hg tap lane address ht hl ha
  have heq : coefficientIndex c (c.taps - 1 - tap) (c.lanes - 1 - lane)
      (c.depth - 1 - address) = c.taps * c.points - 1 - coefficientIndex c tap lane address := by
    omega
  rw [heq]
  exact hs _ (coefficient_index_bound c hg tap lane address ht hl ha)

/-! ## Exact quantization, `uint64` `doubles2unsigned` packing (CASPER-326 / CASPER-337), and folding check (CASPER-028) -/

/-- Ties away from zero, in units of one coefficient LSB. -/
def roundAway (num : Int) (den : Nat) : Int :=
  if num < 0 then -((2 * (-num) + (den : Int)) / (2 * (den : Int)))
  else (2 * num + (den : Int)) / (2 * (den : Int))

def signedLimit (width : Nat) : Int := (2 : Int) ^ (width - 1)

def quantizedInteger (width : Nat) (num : Int) (den : Nat) : Int :=
  max (-signedLimit width) (min (signedLimit width - 1)
    (roundAway (num * signedLimit width) den))

def unsignedInteger (width : Nat) (num : Int) (den : Nat) : Int :=
  let q := quantizedInteger width num den
  if q < 0 then 2 * signedLimit width + q else q

def quantize (width : Nat) (num : Int) (den : Nat) : BitVec width :=
  BitVec.ofNat width (min ((unsignedInteger width num den).toNat) (2 ^ 64 - 1))

theorem signed_limit_positive (width : Nat) : 0 < signedLimit width :=
  Int.pow_pos (by decide)

theorem quantize_bounds (width : Nat) (num : Int) (den : Nat) :
    -signedLimit width ≤ quantizedInteger width num den ∧
    quantizedInteger width num den ≤ signedLimit width - 1 := by
  have := signed_limit_positive width
  simp only [quantizedInteger]
  omega

theorem unsigned_encoding_bound (width : Nat) (num : Int) (den : Nat) :
    0 ≤ unsignedInteger width num den ∧ unsignedInteger width num den < 2 * signedLimit width := by
  have := quantize_bounds width num den
  have := signed_limit_positive width
  simp only [unsignedInteger]
  split <;> omega

theorem signed_decode_exact (width : Nat) (num : Int) (den : Nat) :
    (if unsignedInteger width num den < signedLimit width
      then unsignedInteger width num den else unsignedInteger width num den - 2 * signedLimit width) =
      quantizedInteger width num den := by
  have := quantize_bounds width num den
  have := signed_limit_positive width
  simp only [unsignedInteger]
  split <;> split <;> omega

theorem quantize_exact (width : Nat) (num : Int) (den : Nat) :
    (quantize width num den).toNat =
      min (unsignedInteger width num den).toNat (2 ^ 64 - 1) % 2 ^ width := by
  simp [quantize]

theorem rounding_boundary_witness :
    roundAway 1 2 = 1 ∧ roundAway (-1) 2 = -1 ∧
    quantize 4 2 1 = BitVec.ofNat 4 7 ∧
    quantize 4 (-2) 1 = BitVec.ofNat 4 8 := by decide

theorem quantized_no_overflow_after_saturation (width : Nat) (num : Int) (den : Nat) :
    unsignedInteger width num den =
      (if quantizedInteger width num den < 0
       then 2 * signedLimit width + quantizedInteger width num den
       else quantizedInteger width num den) ∧
    -signedLimit width ≤ quantizedInteger width num den ∧
    quantizedInteger width num den ≤ signedLimit width - 1 :=
  ⟨rfl, quantize_bounds width num den⟩

theorem signed_range_power (width : Nat) (hw : 0 < width) :
    2 * signedLimit width = ((2 ^ width : Nat) : Int) := by
  cases width with
  | zero => omega
  | succ width =>
    change 2 * (2 : Int) ^ width = (2 : Int) ^ (width + 1)
    rw [Int.pow_succ, Int.mul_comm]

theorem unsigned_encoding_nat_bound (width : Nat) (num : Int) (den : Nat)
    (hw : 0 < width) : (unsignedInteger width num den).toNat < 2 ^ width := by
  have hu := unsigned_encoding_bound width num den
  apply (Int.toNat_lt hu.1).mpr
  rw [← signed_range_power width hw]
  exact hu.2

theorem quantize_no_uint64_clipping (width : Nat) (num : Int) (den : Nat)
    (hw : 0 < width) (h64 : width ≤ 64) :
    (quantize width num den).toNat = (unsignedInteger width num den).toNat := by
  have hu := unsigned_encoding_nat_bound width num den hw
  have hp : 2 ^ width ≤ 2 ^ 64 := Nat.pow_le_pow_of_le (by decide) h64
  have hc : (unsignedInteger width num den).toNat ≤ 2 ^ 64 - 1 := by omega
  rw [quantize_exact, Nat.min_eq_left hc, Nat.mod_eq_of_lt hu]

def signedWord (width : Nat) (word : BitVec width) : Int :=
  if word.toNat < 2 ^ (width - 1) then (word.toNat : Int)
  else (word.toNat : Int) - ((2 ^ width : Nat) : Int)

theorem quantize_signed_roundtrip (width : Nat) (num : Int) (den : Nat)
    (hw : 0 < width) (h64 : width ≤ 64) :
    signedWord width (quantize width num den) = quantizedInteger width num den := by
  have hu := (unsigned_encoding_bound width num den).1
  have he := Int.toNat_of_nonneg hu
  have hc : (unsignedInteger width num den).toNat < 2 ^ (width - 1) ↔
      unsignedInteger width num den < signedLimit width := by
    rw [Int.toNat_lt hu]
    rfl
  unfold signedWord
  rw [quantize_no_uint64_clipping width num den hw h64]
  simp only [hc, he]
  rw [← signed_range_power width hw]
  exact signed_decode_exact width num den

/-- Exact `doubles2unsigned.m:137-139` `uint64` mask:
`low_bits_mask(width) = bitshift(intmax('uint64'), min(64, max(0, width)) - 64)`.
Replaces the old binary64 `(2^extra)-1` mask (CASPER-337). -/
def lowBitsMask (width : Nat) : Nat :=
  (2 ^ 64 - 1) / 2 ^ (64 - min 64 width)

theorem lowBitsMask_exact (width : Nat) (h : width ≤ 64) :
    lowBitsMask width = 2 ^ width - 1 := by
  have hmin : min 64 width = width := Nat.min_eq_right h
  simp only [lowBitsMask, hmin]
  have hpos : 0 < 2 ^ (64 - width) := Nat.pow_pos (by decide)
  have hsplit : 2 ^ 64 = 2 ^ width * 2 ^ (64 - width) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' h]
  have hlt : 2 ^ (64 - width) - 1 < 2 ^ (64 - width) := by omega
  have heq : 2 ^ 64 - 1 = (2 ^ width - 1) * 2 ^ (64 - width) + (2 ^ (64 - width) - 1) := by
    have hp : 1 ≤ 2 ^ width := Nat.pow_pos (by decide)
    rw [hsplit]
    have hmul : (2 ^ width - 1) * 2 ^ (64 - width) + 2 ^ (64 - width) = 2 ^ width * 2 ^ (64 - width) := by
      have := Nat.sub_add_cancel hp
      calc
        (2 ^ width - 1) * 2 ^ (64 - width) + 2 ^ (64 - width)
            = (2 ^ width - 1 + 1) * 2 ^ (64 - width) := by rw [Nat.add_mul, Nat.one_mul]
        _ = 2 ^ width * 2 ^ (64 - width) := by rw [this]
    omega
  rw [heq, Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt, Nat.zero_add]

/-- State of the `doubles2unsigned.m:59-100` packing loop (rightmost column
first, filling each physical word from LSB to MSB). -/
structure PackState where
  done : List Nat
  word : Nat
  bits : Nat
  deriving DecidableEq, Repr

/-- Exact `uint64` slice-and-pack step of `doubles2unsigned.m:81-99` using
`lowBitsMask` (no binary64 mask rounding). -/
def packColumnExact (mws width : Nat) : Nat → PackState → Nat → Nat → PackState
  | 0, s, _, _ => s
  | fuel + 1, s, raw, offset =>
    if width ≤ offset then s
    else
      let take := min (width - offset) (mws - s.bits)
      let chunk := Nat.land (raw / 2 ^ offset) (lowBitsMask take)
      let word' := Nat.lor s.word (chunk * 2 ^ s.bits)
      let used' := s.bits + take
      if used' = mws then
        packColumnExact mws width fuel ⟨word' :: s.done, 0, 0⟩ raw (offset + take)
      else
        packColumnExact mws width fuel ⟨s.done, word', used'⟩ raw (offset + take)

def packedWordsExact (mws width : Nat) (cols : List Nat) : List Nat :=
  let s := cols.foldr (fun raw s => packColumnExact mws width (width + 1) s raw 0)
    ({ done := [], word := 0, bits := 0 } : PackState)
  if s.bits = 0 then s.done else s.word :: s.done

/-- Exact `doubles2unsigned.m:78-89` two's-complement negative encoding on
`uint64`: `(2^width - 1) ^^^ (mag - 1) = 2^width - mag` for `1 ≤ mag ≤ 2^(width - 1)`. -/
def twosComplementFromMagnitude (width mag : Nat) : Nat :=
  if mag = 0 then 0 else Nat.xor (lowBitsMask width) (mag - 1)

theorem doubles2unsigned_w55_exact :
    lowBitsMask 54 = 2 ^ 54 - 1 ∧
    lowBitsMask 55 = 2 ^ 55 - 1 ∧
    packedWordsExact 4 55 [2 ^ 55 - 1, 2 ^ 55 - 1] = [3] ++ List.replicate 27 15 := by
  decide

theorem doubles2unsigned_w64_exact :
    lowBitsMask 56 = 2 ^ 56 - 1 ∧
    lowBitsMask 64 = 2 ^ 64 - 1 ∧
    packedWordsExact 36 64 [2 ^ 64 - 1, 2 ^ 64 - 1] =
      [2 ^ 20 - 1, 2 ^ 36 - 1, 2 ^ 36 - 1, 2 ^ 36 - 1] := by
  decide

/-- CASPER-326: wide negative coefficients (`W = 54, 55, 64`, including `-1/2^53`
and `-1/2^63` which previously lost LSBs in binary64 `2 + x`) preserve every
two's-complement bit and pack losslessly. -/
theorem doubles2unsigned_wide_negative_exact :
    (quantize 54 (-1) (2 ^ 53)).toNat = 2 ^ 54 - 1 ∧
    twosComplementFromMagnitude 54 1 = 2 ^ 54 - 1 ∧
    (quantize 55 (-1) (2 ^ 54)).toNat = 2 ^ 55 - 1 ∧
    twosComplementFromMagnitude 55 1 = 2 ^ 55 - 1 ∧
    (quantize 64 (-1) (2 ^ 63)).toNat = 2 ^ 64 - 1 ∧
    twosComplementFromMagnitude 64 1 = 2 ^ 64 - 1 ∧
    packedWordsExact 36 64 [(quantize 64 (-1) (2 ^ 63)).toNat, (quantize 64 (-1) (2 ^ 63)).toNat] =
      [2 ^ 20 - 1, 2 ^ 36 - 1, 2 ^ 36 - 1, 2 ^ 36 - 1] := by
  decide

/-- CASPER-028: exact computable symmetry test from `pfb_fir_coeff_gen_init.m:156-158`
(`quantized = min(max(round(all_coeffs*scale), -scale), scale-1); folded = isequal(quantized, fliplr(quantized))`). -/
def computeFolded (c : Config) (coefficients : Nat → Int × Nat) : Bool :=
  (List.range (c.taps * c.points)).all fun k =>
    let mirror := c.taps * c.points - 1 - k
    decide (quantizedInteger c.width (coefficients k).1 (coefficients k).2 =
            quantizedInteger c.width (coefficients mirror).1 (coefficients mirror).2)

theorem computeFolded_iff_quantized_symmetric (c : Config) (coefficients : Nat → Int × Nat) :
    computeFolded c coefficients = true ↔
      SymmetricCoefficients (c.taps * c.points)
        (fun k => quantizedInteger c.width (coefficients k).1 (coefficients k).2) := by
  simp only [computeFolded, SymmetricCoefficients, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h k hk
    exact (h k hk).symm
  · intro h k hk
    exact (h k hk).symm

theorem folded_quantize_eq_direct (c : Config) (coefficients : Nat → Int × Nat)
    (hg : c.nInputs ≤ c.pfbSize) (he : c.taps % 2 = 0)
    (hfold : computeFolded c coefficients = true)
    (column address : Nat) (hc : column < c.half) (ha : address < c.depth) :
    quantize c.width
      (coefficients (columnIndex c (c.half - 1 - column) (c.depth - 1 - address))).1
      (coefficients (columnIndex c (c.half - 1 - column) (c.depth - 1 - address))).2 =
    quantize c.width
      (coefficients (columnIndex c (c.half + column) address)).1
      (coefficients (columnIndex c (c.half + column) address)).2 := by
  have hsym := (computeFolded_iff_quantized_symmetric c coefficients).mp hfold
  rw [source_reversed_half_global_index c hg he column address hc ha]
  obtain ⟨hq, _⟩ := half_column_decomposition c column hc
  have hr := Nat.mod_lt column c.lanes_pos
  have ht : c.taps / 2 + column / c.lanes < c.taps := by omega
  have hbound : columnIndex c (c.half + column) address < c.taps * c.points := by
    rw [second_half_coordinates c column address hc]
    exact coefficient_index_bound c hg _ _ _ ht hr ha
  have hqeq := hsym _ hbound
  simp only [quantize, unsignedInteger, hqeq]

/-! ## Explicit primitive parameters, wiring, and child contracts -/

inductive Node where
  | sync | din | syncDelay | dataDelay | syncOut | dout
  | phaseZero | counter | inverter
  | zeroData | zeroWrite | rom | reverse | concat | unusedRomB | coeffs
  | enable | validDelay | dvalid
  deriving DecidableEq, Repr

abbrev Port := Node × Nat
abbrev Wire := Port × Port

def forwardAddrNode (c : Config) : Node :=
  if c.phaseBits = 0 then .phaseZero else .counter

def reverseAddrNode (c : Config) : Node :=
  if c.folded && 0 < c.phaseBits then .inverter else forwardAddrNode c

/-- Exact wiring of `pfb_fir_coeff_gen_init.m:110-276` across all four
`(phaseBits = 0 vs > 0) × (folded vs unfolded)` topologies plus `async`. -/
def sourceWires (c : Config) : List Wire :=
  [((.sync, 1), (.syncDelay, 1)), ((.syncDelay, 1), (.syncOut, 1)),
   ((.din, 1), (.dataDelay, 1)), ((.dataDelay, 1), (.dout, 1))] ++
  (if 0 < c.phaseBits then [((.sync, 1), (.counter, 1))] else []) ++
  (if c.folded && 0 < c.phaseBits then [((.counter, 1), (.inverter, 1))] else []) ++
  [((forwardAddrNode c, 1), (.rom, 1)),
   ((.zeroData, 1), (.rom, 2)), ((.zeroData, 1), (.rom, 5)),
   ((.zeroWrite, 1), (.rom, 3)), ((.zeroWrite, 1), (.rom, 6))] ++
  (if c.folded then
    [((reverseAddrNode c, 1), (.rom, 4)),
     ((.rom, 2), (.reverse, 1)),
     ((.rom, 1), (.concat, 1)),
     ((.reverse, 1), (.concat, 2)),
     ((.concat, 1), (.coeffs, 1))]
   else
    [((forwardAddrNode c, 1), (.rom, 4)),
     ((.rom, 2), (.unusedRomB, 1)),
     ((.rom, 1), (.coeffs, 1))]) ++
  (if c.async then
    (if 0 < c.phaseBits then [((.enable, 1), (.counter, 2))] else []) ++
    [((.enable, 1), (.validDelay, 1)), ((.validDelay, 1), (.dvalid, 1))]
   else [])

def publicInputs (c : Config) : List (String × Nat) :=
  [("sync", 1), ("din", 2)] ++ if c.async then [("en", 3)] else []

def publicOutputs (c : Config) : List (String × Nat) :=
  [("sync_out", 1), ("dout", 2), ("coeffs", 3)] ++ if c.async then [("dvalid", 4)] else []

theorem interface_partition (c : Config) :
    (publicInputs c).length = (if c.async then 3 else 2) ∧
    (publicOutputs c).length = (if c.async then 4 else 3) ∧
    (sourceWires c).length =
      9 + (if 0 < c.phaseBits then 1 else 0) +
      (if c.folded && 0 < c.phaseBits then 1 else 0) +
      (if c.folded then 5 else 3) +
      (if c.async then (if 0 < c.phaseBits then 3 else 2) else 0) := by
  by_cases hp : 0 < c.phaseBits <;> cases hf : c.folded <;> cases ha : c.async <;>
    simp [publicInputs, publicOutputs, sourceWires, hp, hf, ha]

theorem phase_zero_wiring (c : Config) (h : c.phaseBits = 0) :
    forwardAddrNode c = .phaseZero ∧
    reverseAddrNode c = .phaseZero ∧
    ((.phaseZero, 1), (.rom, 1)) ∈ sourceWires c ∧
    ((.phaseZero, 1), (.rom, 4)) ∈ sourceWires c ∧
    ((.sync, 1), (.counter, 1)) ∉ sourceWires c ∧
    ((.enable, 1), (.counter, 2)) ∉ sourceWires c := by
  have hnot : ¬0 < c.phaseBits := by omega
  cases hf : c.folded <;> cases ha : c.async <;>
    simp [forwardAddrNode, reverseAddrNode, sourceWires, h, hf, ha]

theorem unfolded_wiring (c : Config) (hf : c.folded = false) :
    ((.rom, 1), (.coeffs, 1)) ∈ sourceWires c ∧
    ((.rom, 2), (.unusedRomB, 1)) ∈ sourceWires c ∧
    ((.rom, 2), (.reverse, 1)) ∉ sourceWires c ∧
    ((.concat, 1), (.coeffs, 1)) ∉ sourceWires c := by
  by_cases hp : 0 < c.phaseBits <;> cases ha : c.async <;>
    simp [sourceWires, forwardAddrNode, hf, hp, ha]

theorem readonly_rom_wiring (c : Config) :
    ((.zeroWrite, 1), (.rom, 3)) ∈ sourceWires c ∧
    ((.zeroWrite, 1), (.rom, 6)) ∈ sourceWires c := by
  simp [sourceWires]

/-- Exact block inventory of `pfb_fir_coeff_gen_init.m:110-276` across all
`(phaseBits = 0 vs > 0) × (folded vs unfolded) × async` topologies. -/
def sourceNodes (c : Config) : List Node :=
  [.sync, .syncDelay, .syncOut, .din, .dataDelay, .dout] ++
  (if c.phaseBits = 0 then [.phaseZero] else [.counter]) ++
  (if c.folded && 0 < c.phaseBits then [.inverter] else []) ++
  [.zeroData, .zeroWrite, .rom, .coeffs] ++
  (if c.folded then [.reverse, .concat] else [.unusedRomB]) ++
  (if c.async then [.enable, .validDelay, .dvalid] else [])

def publicOutputNodes (c : Config) : List Node :=
  [.syncOut, .dout, .coeffs] ++ if c.async then [.dvalid] else []

theorem sourceNodes_nodup (c : Config) : (sourceNodes c).Nodup := by
  by_cases hp : c.phaseBits = 0
  · cases hf : c.folded <;> cases ha : c.async <;>
      simp [sourceNodes, hp, hf, ha]
  · have hpos : 0 < c.phaseBits := by omega
    cases hf : c.folded <;> cases ha : c.async <;>
      simp [sourceNodes, hp, hpos, hf, ha]

theorem sourceNodes_mem_iff (c : Config) (n : Node) :
    n ∈ sourceNodes c ↔
      n = .sync ∨ n = .syncDelay ∨ n = .syncOut ∨
      n = .din ∨ n = .dataDelay ∨ n = .dout ∨
      n = .zeroData ∨ n = .zeroWrite ∨ n = .rom ∨ n = .coeffs ∨
      (c.phaseBits = 0 ∧ n = .phaseZero) ∨
      (0 < c.phaseBits ∧ n = .counter) ∨
      (c.folded = true ∧ 0 < c.phaseBits ∧ n = .inverter) ∨
      (c.folded = true ∧ (n = .reverse ∨ n = .concat)) ∨
      (c.folded = false ∧ n = .unusedRomB) ∨
      (c.async = true ∧ (n = .enable ∨ n = .validDelay ∨ n = .dvalid)) := by
  by_cases hp : c.phaseBits = 0
  · cases hf : c.folded <;> cases ha : c.async <;> cases n <;>
      simp [sourceNodes, hp, hf, ha]
  · have hpos : 0 < c.phaseBits := by omega
    cases hf : c.folded <;> cases ha : c.async <;> cases n <;>
      simp [sourceNodes, hp, hpos, hf, ha]

theorem sourceWires_nodup (c : Config) : (sourceWires c).Nodup := by
  by_cases hp : c.phaseBits = 0
  · cases hf : c.folded <;> cases ha : c.async <;>
      simp [sourceWires, forwardAddrNode, reverseAddrNode, hp, hf, ha]
  · have hpos : 0 < c.phaseBits := by omega
    cases hf : c.folded <;> cases ha : c.async <;>
      simp [sourceWires, forwardAddrNode, reverseAddrNode, hp, hpos, hf, ha]

theorem sourceWires_endpoints_in_sourceNodes (c : Config) :
    ∀ w ∈ sourceWires c, w.1.1 ∈ sourceNodes c ∧ w.2.1 ∈ sourceNodes c := by
  by_cases hp : c.phaseBits = 0
  · cases hf : c.folded <;> cases ha : c.async <;>
      intro w hw <;>
      simp [sourceWires, forwardAddrNode, reverseAddrNode, hp, hf, ha] at hw <;>
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [sourceNodes, hp, hf, ha]
  · have hpos : 0 < c.phaseBits := by omega
    cases hf : c.folded <;> cases ha : c.async <;>
      intro w hw <;>
      simp [sourceWires, forwardAddrNode, reverseAddrNode, hp, hpos, hf, ha] at hw <;>
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [sourceNodes, hp, hpos, hf, ha]

theorem sourceWires_complete_spec (c : Config) (w : Wire) :
    w ∈ sourceWires c ↔
      w = ((.sync, 1), (.syncDelay, 1)) ∨
      w = ((.syncDelay, 1), (.syncOut, 1)) ∨
      w = ((.din, 1), (.dataDelay, 1)) ∨
      w = ((.dataDelay, 1), (.dout, 1)) ∨
      (0 < c.phaseBits ∧ w = ((.sync, 1), (.counter, 1))) ∨
      (c.folded = true ∧ 0 < c.phaseBits ∧ w = ((.counter, 1), (.inverter, 1))) ∨
      (c.phaseBits = 0 ∧ w = ((.phaseZero, 1), (.rom, 1))) ∨
      (0 < c.phaseBits ∧ w = ((.counter, 1), (.rom, 1))) ∨
      w = ((.zeroData, 1), (.rom, 2)) ∨
      w = ((.zeroData, 1), (.rom, 5)) ∨
      w = ((.zeroWrite, 1), (.rom, 3)) ∨
      w = ((.zeroWrite, 1), (.rom, 6)) ∨
      (c.folded = true ∧ c.phaseBits = 0 ∧ w = ((.phaseZero, 1), (.rom, 4))) ∨
      (c.folded = true ∧ 0 < c.phaseBits ∧ w = ((.inverter, 1), (.rom, 4))) ∨
      (c.folded = true ∧
        (w = ((.rom, 2), (.reverse, 1)) ∨
         w = ((.rom, 1), (.concat, 1)) ∨
         w = ((.reverse, 1), (.concat, 2)) ∨
         w = ((.concat, 1), (.coeffs, 1)))) ∨
      (c.folded = false ∧ c.phaseBits = 0 ∧ w = ((.phaseZero, 1), (.rom, 4))) ∨
      (c.folded = false ∧ 0 < c.phaseBits ∧ w = ((.counter, 1), (.rom, 4))) ∨
      (c.folded = false ∧
        (w = ((.rom, 2), (.unusedRomB, 1)) ∨
         w = ((.rom, 1), (.coeffs, 1)))) ∨
      (c.async = true ∧ 0 < c.phaseBits ∧ w = ((.enable, 1), (.counter, 2))) ∨
      (c.async = true ∧
        (w = ((.enable, 1), (.validDelay, 1)) ∨
         w = ((.validDelay, 1), (.dvalid, 1)))) := by
  by_cases hp : c.phaseBits = 0
  · cases hf : c.folded <;> cases ha : c.async <;>
      simp [sourceWires, forwardAddrNode, reverseAddrNode, hp, hf, ha, or_assoc]
  · have hpos : 0 < c.phaseBits := by omega
    cases hf : c.folded <;> cases ha : c.async <;>
      simp [sourceWires, forwardAddrNode, reverseAddrNode, hp, hpos, hf, ha, or_assoc]

theorem public_output_drivers_complete (c : Config) :
    (∀ n ∈ publicOutputNodes c, n ∈ sourceNodes c) ∧
    (∀ w ∈ sourceWires c, w.2 = (.syncOut, 1) ↔ w = ((.syncDelay, 1), (.syncOut, 1))) ∧
    (((.syncDelay, 1), (.syncOut, 1)) ∈ sourceWires c) ∧
    (∀ w ∈ sourceWires c, w.2 = (.dout, 1) ↔ w = ((.dataDelay, 1), (.dout, 1))) ∧
    (((.dataDelay, 1), (.dout, 1)) ∈ sourceWires c) ∧
    (∀ w ∈ sourceWires c, w.2 = (.coeffs, 1) ↔
      w = ((if c.folded then .concat else .rom, 1), (.coeffs, 1))) ∧
    ((((if c.folded then .concat else .rom, 1), (.coeffs, 1)) ∈ sourceWires c)) ∧
    (c.async = true →
      (∀ w ∈ sourceWires c, w.2 = (.dvalid, 1) ↔ w = ((.validDelay, 1), (.dvalid, 1))) ∧
      (((.validDelay, 1), (.dvalid, 1)) ∈ sourceWires c)) ∧
    (c.async = false → ∀ w ∈ sourceWires c, w.2.1 ≠ .dvalid) := by
  by_cases hp : c.phaseBits = 0
  · cases hf : c.folded <;> cases ha : c.async <;>
      simp [publicOutputNodes, sourceNodes, sourceWires, forwardAddrNode, reverseAddrNode,
            hp, hf, ha]
  · have hpos : 0 < c.phaseBits := by omega
    cases hf : c.folded <;> cases ha : c.async <;>
      simp [publicOutputNodes, sourceNodes, sourceWires, forwardAddrNode, reverseAddrNode,
            hp, hpos, hf, ha]

theorem source_netlist_complete (c : Config) :
    (sourceNodes c).Nodup ∧
    (sourceWires c).Nodup ∧
    (∀ w ∈ sourceWires c, w.1.1 ∈ sourceNodes c ∧ w.2.1 ∈ sourceNodes c) ∧
    (∀ n, n ∈ sourceNodes c ↔
      n = .sync ∨ n = .syncDelay ∨ n = .syncOut ∨
      n = .din ∨ n = .dataDelay ∨ n = .dout ∨
      n = .zeroData ∨ n = .zeroWrite ∨ n = .rom ∨ n = .coeffs ∨
      (c.phaseBits = 0 ∧ n = .phaseZero) ∨
      (0 < c.phaseBits ∧ n = .counter) ∨
      (c.folded = true ∧ 0 < c.phaseBits ∧ n = .inverter) ∨
      (c.folded = true ∧ (n = .reverse ∨ n = .concat)) ∨
      (c.folded = false ∧ n = .unusedRomB) ∨
      (c.async = true ∧ (n = .enable ∨ n = .validDelay ∨ n = .dvalid))) ∧
    (∀ w, w ∈ sourceWires c ↔
      w = ((.sync, 1), (.syncDelay, 1)) ∨
      w = ((.syncDelay, 1), (.syncOut, 1)) ∨
      w = ((.din, 1), (.dataDelay, 1)) ∨
      w = ((.dataDelay, 1), (.dout, 1)) ∨
      (0 < c.phaseBits ∧ w = ((.sync, 1), (.counter, 1))) ∨
      (c.folded = true ∧ 0 < c.phaseBits ∧ w = ((.counter, 1), (.inverter, 1))) ∨
      (c.phaseBits = 0 ∧ w = ((.phaseZero, 1), (.rom, 1))) ∨
      (0 < c.phaseBits ∧ w = ((.counter, 1), (.rom, 1))) ∨
      w = ((.zeroData, 1), (.rom, 2)) ∨
      w = ((.zeroData, 1), (.rom, 5)) ∨
      w = ((.zeroWrite, 1), (.rom, 3)) ∨
      w = ((.zeroWrite, 1), (.rom, 6)) ∨
      (c.folded = true ∧ c.phaseBits = 0 ∧ w = ((.phaseZero, 1), (.rom, 4))) ∨
      (c.folded = true ∧ 0 < c.phaseBits ∧ w = ((.inverter, 1), (.rom, 4))) ∨
      (c.folded = true ∧
        (w = ((.rom, 2), (.reverse, 1)) ∨
         w = ((.rom, 1), (.concat, 1)) ∨
         w = ((.reverse, 1), (.concat, 2)) ∨
         w = ((.concat, 1), (.coeffs, 1)))) ∨
      (c.folded = false ∧ c.phaseBits = 0 ∧ w = ((.phaseZero, 1), (.rom, 4))) ∨
      (c.folded = false ∧ 0 < c.phaseBits ∧ w = ((.counter, 1), (.rom, 4))) ∨
      (c.folded = false ∧
        (w = ((.rom, 2), (.unusedRomB, 1)) ∨
         w = ((.rom, 1), (.coeffs, 1)))) ∨
      (c.async = true ∧ 0 < c.phaseBits ∧ w = ((.enable, 1), (.counter, 2))) ∨
      (c.async = true ∧
        (w = ((.enable, 1), (.validDelay, 1)) ∨
         w = ((.validDelay, 1), (.dvalid, 1))))) ∧
    ((∀ n ∈ publicOutputNodes c, n ∈ sourceNodes c) ∧
     (∀ w ∈ sourceWires c, w.2 = (.syncOut, 1) ↔ w = ((.syncDelay, 1), (.syncOut, 1))) ∧
     (((.syncDelay, 1), (.syncOut, 1)) ∈ sourceWires c) ∧
     (∀ w ∈ sourceWires c, w.2 = (.dout, 1) ↔ w = ((.dataDelay, 1), (.dout, 1))) ∧
     (((.dataDelay, 1), (.dout, 1)) ∈ sourceWires c) ∧
     (∀ w ∈ sourceWires c, w.2 = (.coeffs, 1) ↔
       w = ((if c.folded then .concat else .rom, 1), (.coeffs, 1))) ∧
     ((((if c.folded then .concat else .rom, 1), (.coeffs, 1)) ∈ sourceWires c)) ∧
     (c.async = true →
       (∀ w ∈ sourceWires c, w.2 = (.dvalid, 1) ↔ w = ((.validDelay, 1), (.dvalid, 1))) ∧
       (((.validDelay, 1), (.dvalid, 1)) ∈ sourceWires c)) ∧
     (c.async = false → ∀ w ∈ sourceWires c, w.2.1 ≠ .dvalid)) :=
  ⟨sourceNodes_nodup c,
   sourceWires_nodup c,
   sourceWires_endpoints_in_sourceNodes c,
   sourceNodes_mem_iff c,
   sourceWires_complete_spec c,
   public_output_drivers_complete c⟩

/-- CASPER-407 (not-fixed-at-target witness): `add_latency` is read by
`pfb_fir_coeff_gen_init.m:58` but has no effect on wiring or pipeline latency. -/
theorem unused_add_latency (c : Config) (n : Int) :
    sourceWires { c with addLatency := n } = sourceWires c ∧
    ({ c with addLatency := n } : Config).latency = c.latency :=
  ⟨rfl, rfl⟩

/-- Per-bank write strobe of `bus_dual_port_ram_init.m:1079-1098` (CASPER-347):
uses equality comparators `a=b` instead of a `2^(2^bank_bits)` one-hot ROM. -/
def bankWriteComparator (sel : Nat) (we : Bool) (bank : Nat) : Bool :=
  we && decide (sel = bank)

theorem bank_write_decode_no_onehot_rom (sel bank : Nat) (we : Bool) :
    bankWriteComparator sel false bank = false ∧
    bankWriteComparator sel we sel = we ∧
    (sel ≠ bank → bankWriteComparator sel we bank = false) := by
  refine ⟨rfl, by simp [bankWriteComparator], ?_⟩
  intro hne
  simp [bankWriteComparator, hne]

structure RomPlan where
  columns : Nat
  coefficientWidth : Nat
  binaryPoint : Int
  busWidth : Nat
  depth : Nat
  bankCount : Nat
  bankDepth : Nat
  physAddrBits : Nat
  fanLatency : Nat
  bramLatency : Nat
  maxFanout : Nat
  areaOptimization : Bool
  folded : Bool
  portAEnabled : Bool
  portBEnabled : Bool
  portAWrites : Bool
  portBWrites : Bool
  addressARegistered : Bool
  addressBRegistered : Bool
  dataARegistered : Bool
  dataBRegistered : Bool
  writeARegistered : Bool
  writeBRegistered : Bool
  addressAImplementation : String
  addressBImplementation : String
  bankSelectorDelayA : Nat
  bankSelectorDelayB : Nat
  bankWriteUsesOneHotRom : Bool
  widthRatioBits : Int
  deriving DecidableEq, Repr

/-- Exact ROM plan of `pfb_fir_coeff_gen_init.m:211-226` at `6989d899`. -/
def romPlan (c : Config) : RomPlan :=
  { columns := c.romColumns, coefficientWidth := c.width, binaryPoint := (c.width : Int) - 1
    busWidth := c.romBusWidth, depth := c.depth, bankCount := c.bankCount
    bankDepth := c.bankDepth, physAddrBits := c.physAddrBits
    fanLatency := c.fan, bramLatency := c.bram, maxFanout := c.maxFanout
    areaOptimization := c.area, folded := c.folded
    portAEnabled := false, portBEnabled := false
    portAWrites := false, portBWrites := false
    addressARegistered := true, addressBRegistered := true
    dataARegistered := false, dataBRegistered := false
    writeARegistered := false, writeBRegistered := false
    addressAImplementation := "core", addressBImplementation := "core"
    bankSelectorDelayA := c.fan + c.bram, bankSelectorDelayB := c.fan + c.bram
    bankWriteUsesOneHotRom := false, widthRatioBits := 0 }

/-- `pfb_fir_coeff_gen_init.m:220,223` explicitly passes both A and B
implementations as `'core'` (fixing CASPER-365). -/
def sourceAddressImplementationAssignments : List (String × String) :=
  [("addra_implementation", "core"), ("addrb_implementation", "core")]

theorem rom_plan_readonly (c : Config) :
    (romPlan c).portAWrites = false ∧ (romPlan c).portBWrites = false ∧
    (romPlan c).portAEnabled = false ∧ (romPlan c).portBEnabled = false ∧
    (romPlan c).bankWriteUsesOneHotRom = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem rom_plan_shape (c : Config) :
    (romPlan c).columns = c.lanes * c.storedTaps ∧
    (romPlan c).busWidth = c.romColumns * c.width ∧
    (romPlan c).binaryPoint = (c.width : Int) - 1 ∧
    (romPlan c).fanLatency + (romPlan c).bramLatency = c.latency ∧
    1 ≤ (romPlan c).physAddrBits :=
  ⟨rfl, rfl, rfl, rfl, phys_addr_bits_positive c⟩

theorem rom_address_registers_and_bank_select (c : Config) :
    (romPlan c).addressARegistered = true ∧ (romPlan c).addressBRegistered = true ∧
    (romPlan c).dataARegistered = false ∧ (romPlan c).dataBRegistered = false ∧
    (romPlan c).bankSelectorDelayA = c.latency ∧ (romPlan c).bankSelectorDelayB = c.latency :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CASPER-365: both port A and port B address implementations are explicitly
passed as `'core'` once each (replacing the old duplicate `addra_implementation`). -/
theorem explicit_AB_address_implementations (c : Config) :
    (romPlan c).addressAImplementation = "core" ∧
    (romPlan c).addressBImplementation = "core" ∧
    sourceAddressImplementationAssignments =
      [("addra_implementation", "core"), ("addrb_implementation", "core")] :=
  ⟨rfl, rfl, rfl⟩

/-- CASPER-407 (not-fixed-at-target witness). -/
theorem rom_plan_unused_add_latency (c : Config) (addLatency : Int) :
    romPlan { c with addLatency := addLatency } = romPlan c := rfl

theorem fixed_point_width_metadata (c : Config) :
    c.packedWidth = 2 * (c.lanes * (c.taps / 2)) * c.width := rfl

/-! ## Nonvacuity witnesses -/

def familyWitness (addressBits streamBits tapsExtra widthPred fan bram fanoutPred : Nat)
    (async area folded : Bool) (window : String) (fwidthNumerator : Int)
    (denominatorPred : Nat) : Config :=
  { pfbSize := addressBits + streamBits, nInputs := streamBits
    taps := 2 * (tapsExtra + 2), width := widthPred + 1
    fan := fan, bram := bram, async := async, area := area
    maxFanout := fanoutPred + 1, addLatency := 1, window := window
    fwidthNumerator := fwidthNumerator, fwidthDenominator := denominatorPred + 1
    folded := folded }

theorem family_witness_valid (addressBits streamBits tapsExtra widthPred fan bram fanoutPred : Nat)
    (async area folded : Bool) (window : String) (fwidthNumerator : Int)
    (denominatorPred : Nat) :
    (familyWitness addressBits streamBits tapsExtra widthPred fan bram fanoutPred
      async area folded window fwidthNumerator denominatorPred).Valid := by
  simp only [familyWitness, Config.Valid]
  omega

/-- Productive witness spanning ALL address widths INCLUDING `addressBits = 0`
(depth 1, `phase_bits = 0`), both latencies, async/sync, Area/Speed, and both
folded and unfolded ROM modes. -/
def productiveWitness (addressBits fan bram : Nat) (async area folded : Bool) : Config :=
  familyWitness addressBits 0 0 0 fan bram 0 async area folded "hamming" 1 0

theorem productive_witness (addressBits fan bram : Nat) (async area folded : Bool) :
    (productiveWitness addressBits fan bram async area folded).Valid ∧
    (productiveWitness addressBits fan bram async area folded).romBusWidth ≤ 21420 ∧
    (productiveWitness addressBits fan bram async area folded).depth = 2 ^ addressBits ∧
    1 ≤ (productiveWitness addressBits fan bram async area folded).physAddrBits := by
  refine ⟨family_witness_valid addressBits 0 0 0 fan bram 0 async area folded "hamming" 1 0,
    ?_, ?_, phys_addr_bits_positive _⟩
  · cases folded <;>
      simp [productiveWitness, familyWitness, Config.romBusWidth, Config.romColumns,
        Config.storedTaps, Config.lanes]
  · simp [productiveWitness, familyWitness, Config.depth, Config.phaseBits]

theorem productive_witness_source_geometry (addressBits fan bram : Nat)
    (async area folded : Bool) :
    (productiveWitness addressBits fan bram async area folded).nInputs ≤
      (productiveWitness addressBits fan bram async area folded).pfbSize ∧
    (productiveWitness addressBits fan bram async area folded).romBusWidth ≤ 21420 ∧
    (folded = false ∨ (productiveWitness addressBits fan bram async area folded).half ≤ 1024) := by
  cases folded <;>
    simp [productiveWitness, familyWitness, Config.romBusWidth, Config.romColumns,
      Config.storedTaps, Config.half, Config.lanes]

/-! ## MATLAB 11-class values, `strcmp` vs `get_var`, cache lifecycle, `reuse_block`, and short-circuit child errors -/

inductive MatlabClass where
  | double | single
  | int8 | uint8 | int16 | uint16 | int32 | uint32 | int64 | uint64
  | logical
  deriving DecidableEq, Repr

inductive MatlabScalar where
  | finite (num : Int) (den : Nat)
  | posInf
  | negInf
  | nan
  deriving DecidableEq, Repr

structure MatlabComplex where
  re : MatlabScalar
  im : MatlabScalar
  deriving DecidableEq, Repr

inductive MatlabValue where
  | numeric (cls : MatlabClass) (dims : List Nat) (elems : List MatlabComplex)
  | char (dims : List Nat) (utf16 : List Nat)
  | cell (dims : List Nat) (elems : List MatlabValue)

def shapeElementCount : List Nat → Nat
  | [] => 1
  | d :: ds => d * shapeElementCount ds

def asciiToUtf16 (s : String) : List Nat :=
  s.toList.map Char.toNat

def matlabChar (s : String) : MatlabValue :=
  let units := asciiToUtf16 s
  .char [1, units.length] units

def matlabReal (cls : MatlabClass) (n : Int) : MatlabValue :=
  .numeric cls [1, 1] [⟨.finite n 1, .finite 0 1⟩]

def valueClass : MatlabValue → String
  | .numeric .double _ _ => "double"
  | .numeric .single _ _ => "single"
  | .numeric .int8 _ _ => "int8"
  | .numeric .uint8 _ _ => "uint8"
  | .numeric .int16 _ _ => "int16"
  | .numeric .uint16 _ _ => "uint16"
  | .numeric .int32 _ _ => "int32"
  | .numeric .uint32 _ _ => "uint32"
  | .numeric .int64 _ _ => "int64"
  | .numeric .uint64 _ _ => "uint64"
  | .numeric .logical _ _ => "logical"
  | .char _ _ => "char"
  | .cell _ _ => "cell"

def valueDims : MatlabValue → List Nat
  | .numeric _ d _ => d
  | .char d _ => d
  | .cell d _ => d

def scalarEq (nanEq : Bool) : MatlabScalar → MatlabScalar → Bool
  | .finite n1 d1, .finite n2 d2 => d1 != 0 && d2 != 0 && n1 * (d2 : Int) == n2 * (d1 : Int)
  | .posInf, .posInf => true
  | .negInf, .negInf => true
  | .nan, .nan => nanEq
  | _, _ => false

def complexEq (nanEq : Bool) (a b : MatlabComplex) : Bool :=
  scalarEq nanEq a.re b.re && scalarEq nanEq a.im b.im

def listZipAll {α : Type} (p : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | x :: xs, y :: ys => p x y && listZipAll p xs ys
  | _, _ => false

mutual
  def matlabValueEq (nanEq : Bool) : MatlabValue → MatlabValue → Bool
    | .numeric _ d1 e1, .numeric _ d2 e2 =>
        d1 == d2 && listZipAll (complexEq nanEq) e1 e2
    | .char d1 u1, .char d2 u2 =>
        d1 == d2 && u1 == u2
    | .cell d1 e1, .cell d2 e2 =>
        d1 == d2 && matlabValueEqList nanEq e1 e2
    | _, _ => false

  def matlabValueEqList (nanEq : Bool) : List MatlabValue → List MatlabValue → Bool
    | [], [] => true
    | x :: xs, y :: ys => matlabValueEq nanEq x y && matlabValueEqList nanEq xs ys
    | _, _ => false
end

def isequal (a b : MatlabValue) : Bool := matlabValueEq false a b
def isequaln (a b : MatlabValue) : Bool := matlabValueEq true a b

mutual
  /-- Exact recursive `same_values(a, b)` from `casper_library/same_state.m:100-116`:
  requires matching `class`, matching `size`, recurses on cell elements, and uses
  `isequaln` on non-cell leaves. -/
  def sameValues : MatlabValue → MatlabValue → Bool
    | .cell d1 e1, .cell d2 e2 =>
        d1 == d2 && sameValuesList e1 e2
    | a, b =>
        valueClass a == valueClass b && valueDims a == valueDims b && isequaln a b

  def sameValuesList : List MatlabValue → List MatlabValue → Bool
    | [], [] => true
    | x :: xs, y :: ys => sameValues x y && sameValuesList xs ys
    | _, _ => false
end

theorem matlab_value_equality_contracts :
    -- All 11 numeric/logical classes are distinct in sameValues yet cross-class equal in isequal/isequaln
    sameValues (matlabReal .double 4) (matlabReal .single 4) = false ∧
    sameValues (matlabReal .double 4) (matlabReal .int8 4) = false ∧
    sameValues (matlabReal .double 4) (matlabReal .uint8 4) = false ∧
    sameValues (matlabReal .double 4) (matlabReal .int16 4) = false ∧
    sameValues (matlabReal .double 4) (matlabReal .uint16 4) = false ∧
    sameValues (matlabReal .double 4) (matlabReal .int32 4) = false ∧
    sameValues (matlabReal .double 4) (matlabReal .uint32 4) = false ∧
    sameValues (matlabReal .double 4) (matlabReal .int64 4) = false ∧
    sameValues (matlabReal .double 4) (matlabReal .uint64 4) = false ∧
    sameValues (matlabReal .double 1) (matlabReal .logical 1) = false ∧
    isequal (matlabReal .double 4) (matlabReal .int32 4) = true ∧
    isequal (matlabReal .double 1) (matlabReal .logical 1) = true ∧
    -- Signed infinities and real/imag NaN semantics
    isequal (.numeric .double [1, 1] [⟨.posInf, .finite 0 1⟩])
            (.numeric .double [1, 1] [⟨.posInf, .finite 0 1⟩]) = true ∧
    isequal (.numeric .double [1, 1] [⟨.posInf, .finite 0 1⟩])
            (.numeric .double [1, 1] [⟨.negInf, .finite 0 1⟩]) = false ∧
    isequal (.numeric .double [1, 1] [⟨.nan, .finite 0 1⟩])
            (.numeric .double [1, 1] [⟨.nan, .finite 0 1⟩]) = false ∧
    isequaln (.numeric .double [1, 1] [⟨.nan, .finite 0 1⟩])
             (.numeric .double [1, 1] [⟨.nan, .finite 0 1⟩]) = true ∧
    isequal (.numeric .double [1, 1] [⟨.finite 1 1, .nan⟩])
            (.numeric .double [1, 1] [⟨.finite 1 1, .nan⟩]) = false ∧
    isequaln (.numeric .double [1, 1] [⟨.finite 1 1, .nan⟩])
             (.numeric .double [1, 1] [⟨.finite 1 1, .nan⟩]) = true ∧
    -- Empty shapes are distinguished by dims
    isequaln (.numeric .double [0, 0] []) (.numeric .double [0, 1] []) = false ∧
    isequaln (.numeric .double [0, 1] []) (.numeric .double [1, 0] []) = false ∧
    -- UTF-16 BMP and surrogate pairs, distinct from numeric code points
    isequal (.char [1, 2] [0x03B1, 0x0041]) (.char [1, 2] [0x03B1, 0x0041]) = true ∧
    isequal (.char [1, 2] [0x03B1, 0x0041]) (.char [1, 2] [0x03B1, 0x0061]) = false ∧
    isequal (.char [1, 2] [0xD83D, 0xDE00]) (.char [1, 2] [0xD83D, 0xDE00]) = true ∧
    isequal (.char [1, 2] [0xD83D, 0xDE00]) (.char [1, 2] [0xD83D, 0xDE01]) = false ∧
    isequal (.char [1, 1] [65]) (matlabReal .double 65) = false ∧
    -- Nested cell class distinction in sameValues
    sameValues (.cell [1, 1] [matlabReal .double 4]) (.cell [1, 1] [matlabReal .int32 4]) = false := by
  decide

/-! ### Standalone `strcmp` vs cell-element `strcmp` in `get_var` -/

/-- Cell-element `strcmp(pattern, elem)` (used by `get_var.m` on
`names = varargin(1:2:end)`): matches ONLY row-shaped UTF-16 `char` arrays
(`dims == [1, target.length]`, or empty char for empty pattern). NEVER unwraps
scalar cells such as `{'n_taps'}` or `{{'n_taps'}}`, and rejects column char `['o';'n']`. -/
def matlabCharEq (pattern : String) (value : MatlabValue) : Bool :=
  let target := asciiToUtf16 pattern
  match value with
  | .char dims units =>
      if target.isEmpty then units.isEmpty && shapeElementCount dims == 0
      else dims == [1, target.length] && units == target
  | _ => false

/-- Standalone `if strcmp(pattern, value)` semantics (e.g. `strcmp(async, 'on')`,
`strcmp(WindowType, 'userwindow')`, `strcmp(bram_optimization, 'Area')`):
matches row-shaped `char` (`matlabCharEq`) OR a nonempty cell array whose every
element satisfies `matlabCharEq` (e.g. 1×1 scalar cell `{'on'}`); rejects
column char (`2×1`), nested cells (`{{'on'}}`), empty cells (`{}`), and non-char. -/
def matlabStrcmp (pattern : String) (value : MatlabValue) : Bool :=
  match value with
  | .char dims units => matlabCharEq pattern (.char dims units)
  | .cell dims elems =>
      !elems.isEmpty && shapeElementCount dims == elems.length &&
      elems.all (matlabCharEq pattern)
  | _ => false

/-- Odd-indexed key lookup from `get_var.m:34-43` (`names = varargin(1:2:end);
i = find(strcmp(varname, names), 1)`): only odd positions participate, comparison
uses `matlabCharEq` (never unwrapping nested cells), and the first match wins. -/
def lookupOddKey (key : String) : List MatlabValue → Option MatlabValue
  | k :: v :: rest => if matlabCharEq key k then some v else lookupOddKey key rest
  | _ => none

def getVarFuel : Nat → String → List MatlabValue → Option MatlabValue
  | 0, _, _ => none
  | fuel + 1, key, args =>
      match lookupOddKey key args with
      | some v => some v
      | none =>
          match lookupOddKey "defaults" args with
          | some (.cell _ defaultArgs) => getVarFuel fuel key defaultArgs
          | _ => none

def getVar (key : String) (args : List MatlabValue) : Option MatlabValue :=
  getVarFuel 4 key args

/-- Exact fallback defaults list from `pfb_fir_coeff_gen_init.m:27-40`. -/
def pfbFirCoeffGenDefaults : List MatlabValue :=
  [matlabChar "n_inputs", matlabReal .double 2,
   matlabChar "pfb_size", matlabReal .double 5,
   matlabChar "n_taps", matlabReal .double 4,
   matlabChar "n_bits_coeff", matlabReal .double 18,
   matlabChar "WindowType", matlabChar "hamming",
   matlabChar "fwidth", matlabReal .double 1,
   matlabChar "async", matlabChar "off",
   matlabChar "bram_latency", matlabReal .double 2,
   matlabChar "fan_latency", matlabReal .double 2,
   matlabChar "add_latency", matlabReal .double 1,
   matlabChar "max_fanout", matlabReal .double 1,
   matlabChar "bram_optimization", matlabChar "Area"]

/-- Exact call order of `pfb_fir_coeff_gen_init.m:49-60`:
`get_var(key, 'defaults', defaults, varargin{:})`. -/
def pfbFirCoeffGenGetVar (key : String) (varargin : List MatlabValue) : Option MatlabValue :=
  getVar key ([matlabChar "defaults", .cell [1, pfbFirCoeffGenDefaults.length] pfbFirCoeffGenDefaults] ++ varargin)

theorem strcmp_and_get_var_contracts :
    -- Standalone strcmp: positive row char & 1×1 scalar cell; negative column char, nested cell, empty cell, numeric
    matlabStrcmp "on" (matlabChar "on") = true ∧
    matlabStrcmp "on" (.cell [1, 1] [matlabChar "on"]) = true ∧
    matlabStrcmp "on" (.char [2, 1] [111, 110]) = false ∧
    matlabStrcmp "on" (.cell [1, 1] [.cell [1, 1] [matlabChar "on"]]) = false ∧
    matlabStrcmp "on" (.cell [0, 0] []) = false ∧
    matlabStrcmp "on" (matlabReal .double 1) = false ∧
    matlabStrcmp "userwindow" (.cell [1, 1] [matlabChar "userwindow"]) = true ∧
    matlabStrcmp "userwindow" (.cell [1, 1] [.cell [1, 1] [matlabChar "userwindow"]]) = false ∧
    -- get_var with exact ('defaults', defaults, varargin{:}) order:
    -- 1. Explicit key in varargin overrides defaults
    pfbFirCoeffGenGetVar "n_taps" [matlabChar "n_taps", matlabReal .double 8] = some (matlabReal .double 8) ∧
    -- 2. Missing key falls back to defaults
    pfbFirCoeffGenGetVar "n_taps" [] = some (matlabReal .double 4) ∧
    pfbFirCoeffGenGetVar "max_fanout" [] = some (matlabReal .double 1) ∧
    -- 3. Duplicate key in varargin: first occurrence wins
    pfbFirCoeffGenGetVar "n_taps" [matlabChar "n_taps", matlabReal .double 8, matlabChar "n_taps", matlabReal .double 12] =
      some (matlabReal .double 8) ∧
    -- 4. Key name appearing in a VALUE (even) position is ignored
    pfbFirCoeffGenGetVar "n_taps" [matlabChar "WindowType", matlabChar "n_taps"] =
      some (matlabReal .double 4) ∧
    -- 5. Cell-element strcmp in get_var NEVER unwraps {'n_taps'} or {{'n_taps'}} at key position
    pfbFirCoeffGenGetVar "n_taps" [.cell [1, 1] [matlabChar "n_taps"], matlabReal .double 8] =
      some (matlabReal .double 4) ∧
    pfbFirCoeffGenGetVar "n_taps" [.cell [1, 1] [.cell [1, 1] [matlabChar "n_taps"]], matlabReal .double 8] =
      some (matlabReal .double 4) ∧
    -- 6. Column-shaped char key ['n';'t'] is rejected
    getVar "nt" [.char [2, 1] [110, 116], matlabReal .double 8] = none ∧
    -- 7. Unknown key absent from both varargin and defaults returns none (NaN in MATLAB)
    pfbFirCoeffGenGetVar "nonexistent" [] = none :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Snapshot v3 cache lifecycle (`same_state`, `same_state_exact`, `save_state`, `invalidate_state`, ROM invalidation) -/

structure SavedUserData where
  version : Option Nat
  stateHash : Option Nat
  snapshot : Option (List MatlabValue)
  parameters : List (String × MatlabValue)

def lookupField (fields : List (String × MatlabValue)) (name : String) : Option MatlabValue :=
  match fields.find? (fun p => p.1 == name) with
  | some (_, v) => some v
  | none => none

def pairsToParams : List MatlabValue → List (String × MatlabValue)
  | .char _ units :: v :: rest =>
      let name := String.ofList (units.map Char.ofNat)
      (name, v) :: pairsToParams rest
  | _ :: _ :: rest => pairsToParams rest
  | _ => []

/-- `casper_library/same_state.m:90-98`. -/
def sameStateCheck (isLibrary : Bool) (ud : Option SavedUserData)
    (args : List MatlabValue) (computedHash : Nat) : Bool :=
  if isLibrary then false
  else
    match ud with
    | some s =>
        s.version == some 3 &&
        s.stateHash == some computedHash &&
        match s.snapshot with
        | some snap => sameValuesList snap args
        | none => false
    | none => false

/-- `casper_library/same_state_exact.m:4-23`. -/
def sameStateExactCheck (isLibrary : Bool) (ud : Option SavedUserData)
    (args : List MatlabValue) (computedHash : Nat) : Bool :=
  if !sameStateCheck isLibrary ud args computedHash then false
  else
    match ud with
    | some s =>
        let expected := pairsToParams args
        s.parameters.length == expected.length &&
        expected.all fun (name, val) =>
          match lookupField s.parameters name with
          | some prevVal => valueClass prevVal == valueClass val && isequaln prevVal val
          | none => false
    | none => false

/-- `casper_library/save_state.m:53-77`. -/
def saveStateRecord (isLibrary : Bool) (stateArgs paramArgs : List MatlabValue)
    (computedHash : Nat) : SavedUserData :=
  if isLibrary then
    { version := none, stateHash := none, snapshot := none, parameters := pairsToParams paramArgs }
  else
    { version := some 3, stateHash := some computedHash, snapshot := some stateArgs,
      parameters := pairsToParams paramArgs }

def saveStateApply (isLibrary separateKey userDataPersistent : Bool)
    (previous : Option SavedUserData) (stateArgs paramArgs : List MatlabValue)
    (computedHash : Nat) : Bool × Option SavedUserData :=
  let next := saveStateRecord isLibrary stateArgs paramArgs computedHash
  if separateKey && userDataPersistent then
    match previous with
    | some prev =>
        let sameMeta := prev.version == next.version && prev.stateHash == next.stateHash
        let sameKey := sameStateCheck isLibrary (some prev) stateArgs computedHash
        let sameParams :=
          prev.parameters.length == next.parameters.length &&
          next.parameters.all fun (name, val) =>
            match lookupField prev.parameters name with
            | some prevVal => valueClass prevVal == valueClass val && isequaln prevVal val
            | none => false
        if sameMeta && sameKey && sameParams then (false, some prev)
        else (true, some next)
    | none => (true, some next)
  else
    (true, some next)

/-- Exact `casper_library/invalidate_state.m:1-9` (`ud.state = []`):
clears ONLY `stateHash` while keeping `snapshot` and `parameters` intact. -/
def invalidateStateRecord (ud : Option SavedUserData) : Option SavedUserData :=
  ud.map fun s => { s with stateHash := none }

/-- Non-vacuous cache-clearing theorem for arbitrary populated `SavedUserData`:
`invalidate_state` (invoked by `delete_lines` at `pfb_fir_coeff_gen_init.m:62`
and inline on `existing_rom` at `pfb_fir_coeff_gen_init.m:204-208`) forces
`sameStateCheck` to miss for EVERY hash and EVERY key, while preserving both
`snapshot` and `parameters`. -/
theorem invalidate_state_clears_general_cache (oldUd : SavedUserData) :
    (∀ oldH oldKey, sameStateCheck false (invalidateStateRecord (some oldUd)) oldKey oldH = false) ∧
    (invalidateStateRecord (some oldUd)).map (·.snapshot) = some oldUd.snapshot ∧
    (invalidateStateRecord (some oldUd)).map (·.parameters) = some oldUd.parameters := by
  refine ⟨?_, rfl, rfl⟩
  intro oldH oldKey
  simp [invalidateStateRecord, sameStateCheck]

/-- Exact pre-`reuse_block` ROM cache-invalidation decision of
`pfb_fir_coeff_gen_init.m:195-209`. -/
inductive RomInvalidationAction where
  | noExistingRom
  | deleteRomBlock
  | clearRomStateHash
  | keepExistingRom
  deriving DecidableEq, Repr

def romInvalidationDecision (existingRom : Bool) (windowType : MatlabValue)
    (isBusDualPortRam sameInitVector : Bool) : RomInvalidationAction :=
  if !existingRom then .noExistingRom
  else if matlabStrcmp "userwindow" windowType then .deleteRomBlock
  else if isBusDualPortRam && !sameInitVector then .clearRomStateHash
  else .keepExistingRom

def applyRomInvalidation (action : RomInvalidationAction) (romUd : Option SavedUserData) :
    Option SavedUserData :=
  match action with
  | .noExistingRom => none
  | .deleteRomBlock => none
  | .clearRomStateHash => invalidateStateRecord romUd
  | .keepExistingRom => romUd

theorem rom_invalidation_clears_general_cache (oldRomUd : SavedUserData)
    (windowType : MatlabValue) :
    (matlabStrcmp "userwindow" windowType = true →
      romInvalidationDecision true windowType true true = .deleteRomBlock ∧
      ∀ oldH oldKey,
        sameStateCheck false (applyRomInvalidation .deleteRomBlock (some oldRomUd)) oldKey oldH = false) ∧
    (matlabStrcmp "userwindow" windowType = false →
      romInvalidationDecision true windowType true false = .clearRomStateHash ∧
      (∀ oldH oldKey,
        sameStateCheck false (applyRomInvalidation .clearRomStateHash (some oldRomUd)) oldKey oldH = false) ∧
      (applyRomInvalidation .clearRomStateHash (some oldRomUd)).map (·.snapshot) = some oldRomUd.snapshot ∧
      (applyRomInvalidation .clearRomStateHash (some oldRomUd)).map (·.parameters) = some oldRomUd.parameters) := by
  constructor
  · intro hu
    refine ⟨by simp [romInvalidationDecision, hu], ?_⟩
    intro oldH oldKey
    simp [applyRomInvalidation, sameStateCheck]
  · intro hnu
    refine ⟨by simp [romInvalidationDecision, hnu], ?_, rfl, rfl⟩
    intro oldH oldKey
    exact (invalidate_state_clears_general_cache oldRomUd).1 oldH oldKey

theorem cache_lifecycle_contracts :
    let args := [matlabChar "n_taps", matlabReal .double 4, matlabChar "WindowType", matlabChar "hamming"]
    let argsInt32 := [matlabChar "n_taps", matlabReal .int32 4, matlabChar "WindowType", matlabChar "hamming"]
    let saved := saveStateRecord false args args 99
    let invalidated := invalidateStateRecord (some saved)
    sameStateCheck false (some saved) args 99 = true ∧
    sameStateCheck true (some saved) args 99 = false ∧
    sameStateCheck false (some { saved with version := some 2 }) args 99 = false ∧
    sameStateCheck false (some saved) argsInt32 99 = false ∧
    sameStateCheck false invalidated args 99 = false ∧
    (invalidated.map fun s => s.stateHash) = some none ∧
    (invalidated.map fun s => s.snapshot.isSome) = some true ∧
    sameStateExactCheck false (some saved) args 99 = true ∧
    sameStateExactCheck false (some { saved with parameters := pairsToParams argsInt32 }) args 99 = false ∧
    (saveStateApply false true true (some saved) args args 99).1 = false ∧
    (saveStateApply false true true (some saved) args argsInt32 99).1 = true ∧
    (saveStateApply false false true (some saved) args args 99).1 = true := by
  decide

/-! ### `reuse_block` preserved omitted parameters & short-circuit callback order -/

structure ChildBlockState where
  refblk : String
  params : List (String × String)
  deriving DecidableEq, Repr

def setParamOne (params : List (String × String)) (k v : String) : List (String × String) :=
  if params.any (fun p => p.1 == k) then
    params.map fun p => if p.1 == k then (k, v) else p
  else
    params ++ [(k, v)]

def applyParams (params : List (String × String)) : List (String × String) → List (String × String)
  | [] => params
  | (k, v) :: rest => applyParams (setParamOne params k v) rest

def lookupParam (params : List (String × String)) (k : String) : Option String :=
  match params.find? (fun p => p.1 == k) with
  | some (_, v) => some v
  | none => none

/-- Exact `casper_library/reuse_block.m` update: reusing a matching direct child
updates only the supplied parameters and preserves all omitted parameters;
replacing a mismatched block or adding a new block starts from fresh library defaults. -/
def reuseBlockUpdate (existing : Option ChildBlockState) (refblk : String)
    (libDefaults overrides : List (String × String)) : ChildBlockState :=
  match existing with
  | some blk =>
      if blk.refblk == refblk then
        { refblk := blk.refblk, params := applyParams blk.params overrides }
      else
        { refblk := refblk, params := applyParams libDefaults overrides }
  | none =>
      { refblk := refblk, params := applyParams libDefaults overrides }

theorem reuse_block_preserves_omitted_params :
    let libDefaults := [("b_to_a_ratio_bits", "0"), ("addra_implementation", "core"), ("addrb_implementation", "core")]
    let existing : ChildBlockState :=
      { refblk := "casper_library_bus/bus_dual_port_ram"
        params := [("b_to_a_ratio_bits", "2"), ("addra_implementation", "behavioral"), ("addrb_implementation", "behavioral")] }
    let overrides := [("addra_implementation", "core"), ("addrb_implementation", "core")]
    let reused := reuseBlockUpdate (some existing) "casper_library_bus/bus_dual_port_ram" libDefaults overrides
    let replaced := reuseBlockUpdate (some { existing with refblk := "other/block" })
      "casper_library_bus/bus_dual_port_ram" libDefaults overrides
    lookupParam reused.params "b_to_a_ratio_bits" = some "2" ∧
    lookupParam reused.params "addra_implementation" = some "core" ∧
    lookupParam reused.params "addrb_implementation" = some "core" ∧
    lookupParam replaced.params "b_to_a_ratio_bits" = some "0" := by
  decide

/-- Callback execution trace modeling `pfb_fir_coeff_gen_init.m` order and
short-circuit error behavior (every error after `delete_lines` leaves parent
`UserData.state` cleared and skips downstream children and `save_state`). -/
structure CallbackOutcome where
  result : InitResult
  parentUserData : Option SavedUserData
  romInvoked : Bool
  mungeInvoked : Bool
  saveStateInvoked : Bool

def runInitCallback (r : RawConfig) (oldParentUd : SavedUserData)
    (stateArgs : List MatlabValue) (newHash : Nat) : CallbackOutcome :=
  -- Line 62: delete_lines(blk) -> invalidate_state(blk) clears UserData.state = []
  let cleared := invalidateStateRecord (some oldParentUd)
  match plan r with
  | .empty =>
      -- Lines 65-71: clean_blocks, AttributesFormatString='', save_state, return
      { result := .empty
        parentUserData := (saveStateApply false false true cleared stateArgs stateArgs newHash).2
        romInvoked := false, mungeInvoked := false, saveStateInvoked := true }
  | .tooFewTaps =>
      -- Lines 74-78: error('need at least 4 taps') before ROM/munge/save_state
      { result := .tooFewTaps, parentUserData := cleared
        romInvoked := false, mungeInvoked := false, saveStateInvoked := false }
  | .oddTaps =>
      -- Lines 80-84: error('Number of taps must be an even number') before ROM/munge/save_state
      { result := .oddTaps, parentUserData := cleared
        romInvoked := false, mungeInvoked := false, saveStateInvoked := false }
  | .externalResolution =>
      { result := .externalResolution, parentUserData := cleared
        romInvoked := false, mungeInvoked := false, saveStateInvoked := false }
  | .ramLayoutOverflow =>
      -- Line 211: bus_dual_port_ram errors before munge/concat/save_state
      { result := .ramLayoutOverflow, parentUserData := cleared
        romInvoked := true, mungeInvoked := false, saveStateInvoked := false }
  | .mungeSliceLimit =>
      -- Line 238: munge errors after ROM succeeds, before concat/en/save_state
      { result := .mungeSliceLimit, parentUserData := cleared
        romInvoked := true, mungeInvoked := true, saveStateInvoked := false }
  | .ready c =>
      -- Lines 211-280: ROM, optional munge/concat, optional async, clean_blocks, save_state
      { result := .ready c
        parentUserData := (saveStateApply false false true cleared stateArgs stateArgs newHash).2
        romInvoked := true, mungeInvoked := c.folded, saveStateInvoked := true }

/-- Non-vacuous short-circuit child-error and parent-cache-invalidation theorem
quantified over an arbitrary populated `oldParentUd : SavedUserData` and every
cached `(oldH, oldKey)`. -/
theorem callback_short_circuit_contracts (r : RawConfig) (oldParentUd : SavedUserData)
    (stateArgs : List MatlabValue) (newHash : Nat) :
    (plan r = .ramLayoutOverflow →
      let out := runInitCallback r oldParentUd stateArgs newHash
      out.romInvoked = true ∧ out.mungeInvoked = false ∧ out.saveStateInvoked = false ∧
      (∀ oldH oldKey, sameStateCheck false out.parentUserData oldKey oldH = false) ∧
      out.parentUserData.map (·.snapshot) = some oldParentUd.snapshot ∧
      out.parentUserData.map (·.parameters) = some oldParentUd.parameters) ∧
    (plan r = .mungeSliceLimit →
      let out := runInitCallback r oldParentUd stateArgs newHash
      out.romInvoked = true ∧ out.mungeInvoked = true ∧ out.saveStateInvoked = false ∧
      (∀ oldH oldKey, sameStateCheck false out.parentUserData oldKey oldH = false) ∧
      out.parentUserData.map (·.snapshot) = some oldParentUd.snapshot ∧
      out.parentUserData.map (·.parameters) = some oldParentUd.parameters) ∧
    (plan r = .tooFewTaps ∨ plan r = .oddTaps →
      let out := runInitCallback r oldParentUd stateArgs newHash
      out.romInvoked = false ∧ out.mungeInvoked = false ∧ out.saveStateInvoked = false ∧
      ∀ oldH oldKey, sameStateCheck false out.parentUserData oldKey oldH = false) := by
  have hinv := invalidate_state_clears_general_cache oldParentUd
  refine ⟨?_, ?_, ?_⟩
  · intro h
    refine ⟨by simp [runInitCallback, h], by simp [runInitCallback, h], by simp [runInitCallback, h],
      ?_, by simp [runInitCallback, h, invalidateStateRecord], by simp [runInitCallback, h, invalidateStateRecord]⟩
    intro oldH oldKey
    simpa [runInitCallback, h] using hinv.1 oldH oldKey
  · intro h
    refine ⟨by simp [runInitCallback, h], by simp [runInitCallback, h], by simp [runInitCallback, h],
      ?_, by simp [runInitCallback, h, invalidateStateRecord], by simp [runInitCallback, h, invalidateStateRecord]⟩
    intro oldH oldKey
    simpa [runInitCallback, h] using hinv.1 oldH oldKey
  · intro h
    rcases h with h | h
    · refine ⟨by simp [runInitCallback, h], by simp [runInitCallback, h], by simp [runInitCallback, h], ?_⟩
      intro oldH oldKey
      simpa [runInitCallback, h] using hinv.1 oldH oldKey
    · refine ⟨by simp [runInitCallback, h], by simp [runInitCallback, h], by simp [runInitCallback, h], ?_⟩
      intro oldH oldKey
      simpa [runInitCallback, h] using hinv.1 oldH oldKey

end Casper.PfbFirCoeffGen

namespace Casper.PfbFirCoeffGen
namespace Simulink
open Casper.Simulink

def control (c : Config) : Ports := bus (Fin c.async.toNat) flagTy

def inputs (c : Config) (ty : HW.Ty) : Ports := join (single ty) (control c)

def outputs (c : Config) (ty : HW.Ty) : Ports :=
  join (single ty) (join (single (packed c.packedWidth)) (control c))

def data (c : Config) (ty : HW.Ty) (x : Stream (inputs c ty)) (t : Nat) : BitVec ty.w :=
  (x t).data (.inl ())

def enabled (c : Config) (ty : HW.Ty) (x : Stream (inputs c ty)) (t : Nat) : Bool :=
  if h : 0 < c.async.toNat then ((x t).data (.inr ⟨0, h⟩)).getLsbD 0 else true

open Casper.PfbCoeffGen.Runtime in
structure Sample (c : Config) (ty : HW.Ty) (initial : BitVec ty.w)
    (x : Stream (inputs c ty)) (t : Nat) where
  dout : BitVec ty.w
  coeffs : BitVec c.packedWidth
  valid : Option Bool
  pulse : Bool
  data_eq : dout = delay initial c.latency (data c ty x) t
  valid_eq : valid = if c.async then some (delay false c.latency (enabled c ty x) t) else none
  pulse_eq : pulse = delay false c.latency (pulses x) t

/-- The interpreter imports this source module. Its instance in
`PfbFirGenericContract` binds all four observations to the same clock of `run`. -/
class Readout (Policy : Type) where
  run : Policy → (c : Config) → (ty : HW.Ty) → (Nat → Nat → BitVec c.width) →
    (initial : BitVec ty.w) → (x : Stream (inputs c ty)) → (t : Nat) → Sample c ty initial x t

variable {Policy : Type} [Readout Policy] (policy : Policy) (c : Config) (ty : HW.Ty)
  (rom : Nat → Nat → BitVec c.width) (initial : BitVec ty.w)

def frame (dout : BitVec ty.w) (coeffs : BitVec c.packedWidth) (valid : Option Bool)
    (pulse : Bool) : PortFrame (outputs c ty) :=
  ⟨Casper.Simulink.sumCase (fun _ => dout) (Casper.Simulink.sumCase (fun _ => coeffs)
    (fun _ => BitVec.ofBool (valid.getD false))), pulse⟩

def block : SimulinkBlock (inputs c ty) (outputs c ty) :=
  ⟨fun x t =>
    let y := Readout.run policy c ty rom initial x t
    frame c ty y.dout y.coeffs y.valid y.pulse⟩

theorem spec :
    (((if c.folded then Node.concat else Node.rom, 1), (Node.coeffs, 1)) ∈ sourceWires c) ∧
    Spec (block policy c ty rom initial) (fun x t => frame c ty
      (if t < c.latency then initial else data c ty x (t - c.latency))
      (Readout.run policy c ty rom initial x t).coeffs
      (if c.async then some (if t < c.latency then false else enabled c ty x (t - c.latency))
        else none)
      (if t < c.latency then false else pulses x (t - c.latency))) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, driver, _⟩ := source_netlist_complete c
  refine ⟨driver, fun x => funext fun t => ?_⟩
  simp only [block, Sample.data_eq, Sample.valid_eq, Sample.pulse_eq,
    Casper.PfbCoeffGen.Runtime.delay_closed]

theorem sync : SyncContract (block policy c ty rom initial) c.latency := by
  refine ⟨rfl, rfl, fun x => funext fun t => ?_⟩
  rw [(spec policy c ty rom initial).2 x]
  change (if t < c.latency then false else pulses x (t - c.latency)) = _
  unfold shift
  repeat (first | split | rfl | omega)

end Simulink
end Casper.PfbFirCoeffGen
