import Std

/-!
# Pinned `xeng_init.m` source structure

This module records the resolved, post-validation graph of the initializer at
`6989d899ee09873333fdad1b6c182869bcfa027f`.  Source locations, raw-expression
boundaries, and the signed configuration classifier are documented separately.
Node identity is independent of a rendered Simulink block path.  No statement
below asserts vendor execution or the numbering assigned to newly made public
ports, whose `Port` parameter the initializer leaves unset.
-/

namespace Casper.Xeng.Source

def initializerDefaults : List (String × String) :=
  [("n_ants", "8"), ("n_bits", "4"), ("use_ded_mult", "1"),
   ("use_bram_delay", "1"), ("demux_factor", "1"),
   ("add_latency", "1"), ("mult_latency", "1"), ("bram_latency", "2"),
   ("acc_len", "128")]

def maskDefaults : List (String × String) :=
  [("n_ants", "0"), ("n_bits", "4"), ("acc_len", "128"),
   ("demux_factor", "4"), ("add_latency", "1"), ("mult_latency", "1"),
   ("bram_latency", "2"), ("use_ded_mult", "1"), ("use_bram_delay", "1")]

def maskArgumentNames : List String :=
  ["n_ants", "n_bits", "acc_len", "demux_factor", "add_latency",
   "mult_latency", "bram_latency", "use_ded_mult", "use_bram_delay"]

def initializerReadNames : List String :=
  ["n_ants", "acc_len", "use_ded_mult", "mult_type", "use_bram_delay", "n_bits",
   "add_latency", "mult_latency", "bram_latency", "demux_factor"]

def maskDemuxChoices : List Nat := [1, 2, 4, 8]

def lookupText (key : String) : List (String × String) → Option String
  | [] => none
  | (name, value) :: rest => if key = name then some value else lookupText key rest

theorem defaults_are_distinct :
    lookupText "n_ants" maskDefaults = some "0" ∧
    lookupText "n_ants" initializerDefaults = some "8" ∧
    lookupText "demux_factor" maskDefaults = some "4" ∧
    lookupText "demux_factor" initializerDefaults = some "1" := by decide

theorem multiplier_callback_bound :
    "use_ded_mult" ∈ maskArgumentNames ∧
    "mult_type" ∉ maskArgumentNames ∧
    "mult_type" ∈ initializerReadNames ∧
    "use_ded_mult" ∈ initializerReadNames ∧
    lookupText "use_ded_mult" initializerDefaults = some "1" ∧
    lookupText "mult_type" initializerDefaults = none := by decide

theorem initializer_unique_bits_key :
    (initializerDefaults.filter (fun p => p.1 == "n_bits")).length = 1 := by decide

def effectiveAnts (raw : Int) : Int :=
  if raw = 0 then 0 else if raw < 4 then 4 else raw

def windowDelay (rawAnts accLen addLatency multLatency : Int) : Int :=
  addLatency + multLatency + accLen + (max 4 rawAnts / 2 + 1) + 1

theorem effective_empty : effectiveAnts 0 = 0 := by decide

theorem effective_clamp (raw : Int) (hne : raw ≠ 0) (hsmall : raw < 4) :
    effectiveAnts raw = 4 := by simp [effectiveAnts, hne, hsmall]

theorem effective_large (raw : Int) (hlarge : 4 ≤ raw) :
    effectiveAnts raw = raw := by
  have hne : raw ≠ 0 := by omega
  have hsmall : ¬raw < 4 := by omega
  simp [effectiveAnts, hne, hsmall]

/-- Nonempty draws read the delay only after the count has been clamped. -/
theorem clamp_before_delay (raw acc add mult : Int) (hsmall : raw < 4) :
    windowDelay raw acc add mult = windowDelay 4 acc add mult ∧
    windowDelay raw acc add mult = add + mult + acc + 4 := by
  simp only [windowDelay]
  omega

inductive DescramblerKind where
  | fourAnt
  | general
  deriving DecidableEq

def descramblerName : DescramblerKind → String
  | .fourAnt => "xeng_descramble_4ant"
  | .general => "xeng_descramble"

def descramblerFor (ants : Nat) : Option DescramblerKind :=
  if ants = 4 then some .fourAnt else if 6 ≤ ants then some .general else none

theorem four_ant_branch : descramblerFor 4 = some .fourAnt := by decide

theorem selected_antenna_supported (n : Nat) (kind : DescramblerKind)
    (h : descramblerFor n = some kind) : n ≠ 5 := by
  intro five
  subst n
  simp [descramblerFor] at h

theorem general_branch (ants : Nat) (h : 6 ≤ ants) :
    descramblerFor ants = some .general := by
  have hne : ants ≠ 4 := by omega
  simp [descramblerFor, hne, h]

theorem descrambler_partition (ants : Nat) :
    (descramblerFor ants = some .fourAnt ↔ ants = 4) ∧
    (descramblerFor ants = some .general ↔ 6 ≤ ants) ∧
    (descramblerFor ants = none ↔ ants ≠ 4 ∧ ants < 6) := by
  by_cases h4 : ants = 4
  · subst ants
    decide
  · by_cases h6 : 6 ≤ ants
    · simp [descramblerFor, h4, h6]
    · have hlt : ants < 6 := by omega
      simp [descramblerFor, h4, h6, hlt]

/-- Numeric fields here are already resolved and primitive size checks are
handled by the family classifier.  A signed BRAM setting is retained because
the SLR branch does not inspect that unused setting. -/
structure Parameters where
  rawAnts : Int
  ants : Nat
  bits : Nat
  accLen : Nat
  addLatency : Nat
  multLatency : Nat
  bramLatency : Int
  useBramDelay : Int
  multTypes : List Int
  demux : Nat

def taps (p : Parameters) : Nat := p.ants / 2
def metadataPeriod (p : Parameters) : Nat := p.ants * p.accLen

def ceilLog2 (n : Nat) : Nat :=
  if n ≤ 1 then 0 else (n - 1).log2 + 1

def accumulatorWidth (p : Parameters) : Nat :=
  2 * p.bits + 1 + ceilLog2 p.accLen

def descramblerSliceWidth (p : Parameters) : Nat :=
  2 * p.bits + p.accLen.log2 + 1

/-- This is a concrete cross-child packing counterexample, not a repair. -/
theorem nonpower_width_counterexample :
    2 * 4 + 1 + ceilLog2 5 = 12 ∧ 2 * 4 + Nat.log2 5 + 1 = 11 := by decide

def multiplierAt (xs : List Int) (i : Nat) : Option Int :=
  if xs.length = 1 then xs[0]? else xs[i]?

theorem scalar_multiplier_broadcast (x : Int) (i : Nat) :
    multiplierAt [x] i = some x := by simp [multiplierAt]

theorem vector_multiplier_selection (xs : List Int) (i : Nat) (h : xs.length ≠ 1) :
    multiplierAt xs i = xs[i]? := by simp [multiplierAt, h]

inductive BlockId where
  | named (name : String)
  | baseline (index : Nat)
  deriving DecidableEq

structure Port where
  block : BlockId
  number : Nat
  deriving DecidableEq

structure Wire where
  source : Port
  target : Port
  deriving DecidableEq

def wire (src : BlockId) (srcPort : Nat) (dst : BlockId) (dstPort : Nat) : Wire :=
  ⟨⟨src, srcPort⟩, ⟨dst, dstPort⟩⟩

inductive ParameterValue where
  | integer (value : Int)
  | text (value : String)
  deriving DecidableEq

structure Block where
  id : BlockId
  library : String
  parameters : List (String × ParameterValue)
  deriving DecidableEq

def integerParam (key : String) (value : Int) : String × ParameterValue :=
  (key, .integer value)

def textParam (key value : String) : String × ParameterValue :=
  (key, .text value)

def tapParameters (p : Parameters) : List (String × ParameterValue) :=
  [integerParam "n_ants" p.ants, integerParam "n_bits" p.bits,
   integerParam "acc_len" p.accLen, integerParam "add_latency" p.addLatency,
   integerParam "mult_latency" p.multLatency, integerParam "bram_latency" p.bramLatency,
   integerParam "use_bram_delay" p.useBramDelay]

def multiplierParameters (p : Parameters) (i : Nat) : List (String × ParameterValue) :=
  match multiplierAt p.multTypes i with
  | none => []
  | some x => [integerParam "mult_type" x]

def autoBlock (p : Parameters) : Block :=
  ⟨.named "auto_tap", "casper_library_correlator/auto_tap",
   tapParameters p ++ multiplierParameters p 0⟩

def baselineBlock (p : Parameters) (i : Nat) : Block :=
  ⟨.baseline i, "casper_library_correlator/baseline_tap",
   tapParameters p ++ [integerParam "ant_sep" i] ++ multiplierParameters p i⟩

def holdBlock (p : Parameters) (name : String) : Block :=
  ⟨.named name, "casper_library_misc/sample_and_hold",
   [integerParam "period" (metadataPeriod p), textParam "LinkStatus" "inactive"]⟩

def descramblerBlock (p : Parameters) (kind : DescramblerKind) : Block :=
  ⟨.named (descramblerName kind),
   "casper_library_correlator/" ++ descramblerName kind,
   (match kind with
    | .fourAnt => []
    | .general => [integerParam "num_ants" p.ants]) ++
   [integerParam "n_bits" p.bits, integerParam "demux_factor" p.demux,
    textParam "LinkStatus" "inactive", integerParam "acc_len" p.accLen]⟩

def staticNames : List String :=
  ["auto_tap", "Constant", "sample_and_hold1", "sample_and_hold2", "sample_and_hold3",
   "delay", "Constant1", "window_delay", "Term1", "Term2", "Term3",
   "sync_out", "acc", "valid", "mcnt_out", "sync_in", "ant", "window_valid", "mcnt_in"]

def staticBlocks (p : Parameters) : List Block :=
  [autoBlock p,
   ⟨.named "Constant", "xbsIndex_r4/Constant",
     [integerParam "const" 0, textParam "gui_display_data_type" "Fixed-point",
      textParam "arith_type" "Unsigned", integerParam "bin_pt" 0,
      textParam "explicit_period" "on", integerParam "period" 1,
      integerParam "n_bits" (8 * accumulatorWidth p)]⟩,
   holdBlock p "sample_and_hold1", holdBlock p "sample_and_hold2",
   holdBlock p "sample_and_hold3",
   ⟨.named "delay", "xbsIndex_r4/Delay",
     [textParam "reg_retiming" "on", integerParam "latency" 1]⟩,
   ⟨.named "Constant1", "xbsIndex_r4/Constant",
     [integerParam "const" 0, textParam "gui_display_data_type" "Boolean",
      textParam "arith_type" "Boolean", integerParam "bin_pt" 0,
      textParam "explicit_period" "on", integerParam "period" 1, integerParam "n_bits" 1]⟩,
   ⟨.named "window_delay", "casper_library_delays/window_delay",
     [integerParam "delay" (windowDelay p.rawAnts p.accLen p.addLatency p.multLatency)]⟩,
   ⟨.named "Term1", "built-in/Terminator", []⟩,
   ⟨.named "Term2", "built-in/Terminator", []⟩,
   ⟨.named "Term3", "built-in/Terminator", []⟩,
   ⟨.named "sync_out", "built-in/outport", []⟩,
   ⟨.named "acc", "built-in/outport", []⟩,
   ⟨.named "valid", "built-in/outport", []⟩,
   ⟨.named "mcnt_out", "built-in/outport", []⟩,
   ⟨.named "sync_in", "built-in/inport", []⟩,
   ⟨.named "ant", "built-in/inport", []⟩,
   ⟨.named "window_valid", "built-in/inport", []⟩,
   ⟨.named "mcnt_in", "built-in/inport", []⟩]

def generatedBlocks (p : Parameters) (kind : DescramblerKind) : List Block :=
  staticBlocks p ++ (List.range (taps p)).map (fun i => baselineBlock p (i + 1)) ++
    [descramblerBlock p kind]

def channels : List Nat := [1, 2, 3, 4, 5, 6, 7]

def previousTap (i : Nat) : BlockId :=
  if i = 0 then .named "auto_tap" else .baseline i

def stageEdges (i : Nat) : List Wire :=
  channels.map (fun channel => wire (previousTap i) channel (.baseline (i + 1)) channel)

/-- The 25 non-loop connections. The shared descrambler interface uses the
four-antenna branch's order; the general branch emits the same connections in
another order. `last` is the final one-based tap index. -/
def fixedEdges (last : Nat) (descrambler : String) : List Wire :=
  [wire (.baseline last) 4 (.named descrambler) 1,
   wire (.baseline last) 5 (.named descrambler) 2,
   wire (.baseline last) 7 (.named descrambler) 3,
   wire (.named "window_delay") 1 (.named descrambler) 4,
   wire (.named descrambler) 1 (.named "acc") 1,
   wire (.named descrambler) 2 (.named "valid") 1,
   wire (.named descrambler) 3 (.named "sync_out") 1,
   wire (.named descrambler) 3 (.named "sample_and_hold3") 1,
   wire (.named "ant") 1 (.named "auto_tap") 1,
   wire (.named "ant") 1 (.named "auto_tap") 2,
   wire (.named "Constant") 1 (.named "auto_tap") 4,
   wire (.named "Constant1") 1 (.named "auto_tap") 5,
   wire (.named "sync_in") 1 (.named "auto_tap") 6,
   wire (.named "window_valid") 1 (.named "window_delay") 1,
   wire (.named "sync_in") 1 (.named "sample_and_hold1") 1,
   wire (.named "mcnt_in") 1 (.named "sample_and_hold1") 2,
   wire (.named "sample_and_hold1") 1 (.named "sample_and_hold2") 2,
   wire (.named "sample_and_hold2") 1 (.named "sample_and_hold3") 2,
   wire (.named "sample_and_hold3") 1 (.named "delay") 1,
   wire (.named "delay") 1 (.named "mcnt_out") 1,
   wire (.baseline last) 1 (.named "auto_tap") 3,
   wire (.baseline last) 2 (.named "Term1") 1,
   wire (.baseline last) 3 (.named "Term2") 1,
   wire (.baseline last) 6 (.named "Term3") 1,
   wire (.baseline last) 7 (.named "sample_and_hold2") 1]

def generatedEdges (p : Parameters) (kind : DescramblerKind) : List Wire :=
  fixedEdges (taps p) (descramblerName kind) ++ (List.range (taps p)).flatMap stageEdges

structure SourceGraph where
  blocks : List Block
  edges : List Wire

def generatedGraph (p : Parameters) (kind : DescramblerKind) : SourceGraph :=
  ⟨generatedBlocks p kind, generatedEdges p kind⟩

/-- This stage follows successful numeric and multiplier-list validation.
The exact raw zero branch precedes the descrambler branch, as in the source. -/
def sourcePlan (p : Parameters) : Option SourceGraph :=
  if p.rawAnts = 0 then some ⟨[], []⟩
  else (descramblerFor p.ants).map (generatedGraph p)

theorem empty_source_plan (p : Parameters) (h : p.rawAnts = 0) :
    sourcePlan p = some ⟨[], []⟩ := by simp [sourcePlan, h]

theorem generated_block_count (p : Parameters) (kind : DescramblerKind) :
    (generatedBlocks p kind).length = 20 + taps p := by
  simp [generatedBlocks, staticBlocks]
  omega

theorem static_block_identity (p : Parameters) :
    (staticBlocks p).map Block.id = staticNames.map BlockId.named := by
  rfl

theorem stage_edge_count (i : Nat) : (stageEdges i).length = 7 := by
  simp [stageEdges, channels]

private theorem flat_stage_edge_count (indices : List Nat) :
    (indices.flatMap stageEdges).length = 7 * indices.length := by
  induction indices with
  | nil => simp
  | cons i rest ih => simp [List.flatMap_cons, ih, stage_edge_count, Nat.mul_add,
      Nat.add_comm]

theorem generated_edge_count (p : Parameters) (kind : DescramblerKind) :
    (generatedEdges p kind).length = 25 + 7 * taps p := by
  simp only [generatedEdges, List.length_append, flat_stage_edge_count, List.length_range]
  rfl

theorem all_seven_channels (i channel : Nat) (hc : channel ∈ channels) :
    wire (previousTap i) channel (.baseline (i + 1)) channel ∈ stageEdges i := by
  exact List.mem_map.mpr ⟨channel, hc, rfl⟩

theorem chain_wiring (p : Parameters) (kind : DescramblerKind) (i channel : Nat)
    (hi : i < taps p) (hc : channel ∈ channels) :
    wire (previousTap i) channel (.baseline (i + 1)) channel ∈ generatedEdges p kind := by
  simp only [generatedEdges, List.mem_append, List.mem_flatMap]
  exact Or.inr ⟨i, List.mem_range.mpr hi, all_seven_channels i channel hc⟩

theorem final_feedback_wiring (p : Parameters) (kind : DescramblerKind) :
    wire (.baseline (taps p)) 1 (.named "auto_tap") 3 ∈ generatedEdges p kind := by
  simp [generatedEdges, fixedEdges]

theorem descrambler_interface_wiring (p : Parameters) (kind : DescramblerKind) :
    wire (.baseline (taps p)) 4 (.named (descramblerName kind)) 1 ∈ generatedEdges p kind ∧
    wire (.baseline (taps p)) 5 (.named (descramblerName kind)) 2 ∈ generatedEdges p kind ∧
    wire (.baseline (taps p)) 7 (.named (descramblerName kind)) 3 ∈ generatedEdges p kind ∧
    wire (.named "window_delay") 1 (.named (descramblerName kind)) 4 ∈ generatedEdges p kind := by
  simp [generatedEdges, fixedEdges]

theorem metadata_wiring (p : Parameters) (kind : DescramblerKind) :
    wire (.named "sync_in") 1 (.named "sample_and_hold1") 1 ∈ generatedEdges p kind ∧
    wire (.baseline (taps p)) 7 (.named "sample_and_hold2") 1 ∈ generatedEdges p kind ∧
    wire (.named (descramblerName kind)) 3 (.named "sample_and_hold3") 1 ∈ generatedEdges p kind ∧
    wire (.named "delay") 1 (.named "mcnt_out") 1 ∈ generatedEdges p kind := by
  simp [generatedEdges, fixedEdges]

theorem hold_period (p : Parameters) (name : String) :
    (holdBlock p name).parameters =
      [integerParam "period" (p.ants * p.accLen), textParam "LinkStatus" "inactive"] := by
  rfl

theorem all_three_holds (p : Parameters) :
    holdBlock p "sample_and_hold1" ∈ staticBlocks p ∧
    holdBlock p "sample_and_hold2" ∈ staticBlocks p ∧
    holdBlock p "sample_and_hold3" ∈ staticBlocks p := by
  simp [staticBlocks]

theorem baseline_separation_parameter (p : Parameters) (i : Nat) :
    integerParam "ant_sep" i ∈ (baselineBlock p i).parameters := by
  simp [baselineBlock]

theorem scalar_multiplier_at_construction (p : Parameters) (x : Int) (i : Nat)
    (h : p.multTypes = [x]) :
    integerParam "mult_type" x ∈ (autoBlock p).parameters ∧
    integerParam "mult_type" x ∈ (baselineBlock p (i + 1)).parameters := by
  simp [autoBlock, baselineBlock, multiplierParameters, h, scalar_multiplier_broadcast]

def floorHalf (ants : Nat) : Nat := ants / 2
def ceilHalf (ants : Nat) : Nat := (ants + 1) / 2

def autoLoopDelay (ants accLen : Nat) : Nat :=
  (accLen - 1) * ceilHalf ants + (ceilHalf ants - floorHalf ants)

def tailDelay (ants accLen : Nat) : Nat := floorHalf ants * (accLen + 1)

theorem halves_partition (ants : Nat) :
    ceilHalf ants + floorHalf ants = ants ∧ floorHalf ants ≤ ceilHalf ants := by
  simp only [ceilHalf, floorHalf]
  omega

/-- The last tap's delayed antenna path and the auto-tap loop delay together
form exactly one full antenna/accumulation frame, for even and odd sizes. -/
theorem feedback_frame_delay (ants accLen : Nat) (hacc : 1 ≤ accLen) :
    autoLoopDelay ants accLen + tailDelay ants accLen = ants * accLen := by
  have hs := (halves_partition ants).1
  have hle := (halves_partition ants).2
  cases accLen with
  | zero => omega
  | succ k =>
    change k * ceilHalf ants + (ceilHalf ants - floorHalf ants) +
      floorHalf ants * (k + 1 + 1) = ants * (k + 1)
    calc
      k * ceilHalf ants + (ceilHalf ants - floorHalf ants) +
          floorHalf ants * (k + 1 + 1) =
          (ceilHalf ants + floorHalf ants) * (k + 1) := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one,
          Nat.mul_comm k (ceilHalf ants)]
        omega
      _ = ants * (k + 1) := by rw [hs]

theorem four_ant_shape (p : Parameters) (h : p.ants = 4) :
    (generatedBlocks p .fourAnt).length = 22 ∧
    (generatedEdges p .fourAnt).length = 39 := by
  rw [generated_block_count, generated_edge_count]
  simp [taps, h]

end Casper.Xeng.Source
