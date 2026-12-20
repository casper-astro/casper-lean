import CasperLean.Blocks.CmacComplete

/-!
Resolved configuration, packing, and mask-lifecycle model for the four-CMAC
polarization wrapper, `casper_library_correlator/dual_pol_cmac`, source SID 814
at `e34036bdf1b0abb6ae836053ebd91ffd550894d4`. Raw MATLAB expression evaluation
and vendor primitive execution remain external correspondence boundaries.
-/
namespace Casper.DualPolCmac

/-- Physical concat order, from most significant to least significant word. -/
inductive Lane where
  | hh | ll | hl | lh
  deriving DecidableEq, Repr

def lanes : List Lane := [.hh, .ll, .hl, .lh]

theorem lanes_exhaustive (lane : Lane) : lane ∈ lanes := by cases lane <;> decide
theorem lanes_unique : lanes.Nodup := by decide

def aHigh : Lane → Bool
  | .hh => true | .ll => false | .hl => true | .lh => false

def bHigh : Lane → Bool
  | .hh => true | .ll => false | .hl => false | .lh => true

def laneIndex : Lane → Nat
  | .hh => 0 | .ll => 1 | .hl => 2 | .lh => 3

theorem lane_index_injective (a b : Lane) : laneIndex a = laneIndex b ↔ a = b := by
  cases a <;> cases b <;> decide

theorem polarization_pairs_unique (a b : Lane) :
    (aHigh a = aHigh b ∧ bHigh a = bHigh b) ↔ a = b := by
  cases a <;> cases b <;> decide

/-- All six saved mask arguments. binPtIn remains an arbitrary integer even
though the source computes only an unused outer bin_pt_out from it. -/
structure RawConfig where
  accLen : Int
  width : Int
  binPtIn : Int
  mulLatency : Int
  addLatency : Int
  implementation : String
  deriving DecidableEq, Repr

structure Config where
  accLen : Nat
  width : Nat
  binPtIn : Int
  mulLatency : Nat
  addLatency : Nat
  implementation : Cmac.MultiplierImplementation
  deriving DecidableEq, Repr

def latency (c : Config) : Nat := c.mulLatency + c.addLatency

def Legal (c : Config) : Prop :=
  0 < c.accLen ∧ 0 < c.width ∧ 0 < latency c ∧ 0 ≤ c.binPtIn ∧ c.binPtIn ≤ (c.width : Int)

instance instDecidableLegal (c : Config) : Decidable (Legal c) := by
  unfold Legal; infer_instance

/-- This is an integral resolved-domain classifier, not an asserted global
MATLAB callback validation order. Width zero cleans the multiplier child but
does not establish a connected legal enclosing wrapper. -/
inductive Resolution where
  | nonpositiveLengthBoundary
  | emptyChildBoundary
  | negativeWidthBoundary
  | binPointBoundary
  | negativeLatencyBoundary
  | negativeSyncDelayBoundary
  | unknownImplementationBoundary
  | resolved (config : Config)
  deriving DecidableEq, Repr

def resolve (r : RawConfig) : Resolution :=
  if r.accLen ≤ 0 then .nonpositiveLengthBoundary
  else if r.width = 0 then .emptyChildBoundary
  else if r.width < 0 then .negativeWidthBoundary
  else if r.binPtIn < 0 ∨ r.width < r.binPtIn then .binPointBoundary
  else if r.mulLatency < 0 ∨ r.addLatency < 0 then .negativeLatencyBoundary
  else if r.mulLatency + r.addLatency = 0 then .negativeSyncDelayBoundary
  else match Cmac.parseImplementation r.implementation with
    | none => .unknownImplementationBoundary
    | some implementation => .resolved
      ⟨r.accLen.toNat, r.width.toNat, r.binPtIn,
        r.mulLatency.toNat, r.addLatency.toNat, implementation⟩

def maskDefault : RawConfig := ⟨128, 4, 3, 1, 1, "embedded multiplier core"⟩
def defaultConfig : Config := ⟨128, 4, 3, 1, 1, .embedded⟩

def rawOfConfig (c : Config) : RawConfig :=
  ⟨c.accLen, c.width, c.binPtIn, c.mulLatency, c.addLatency,
    Cmac.implementationName c.implementation⟩

theorem mask_default_resolves : resolve maskDefault = .resolved defaultConfig := by decide

theorem configurations_exhaustive (r : RawConfig) :
    resolve r = .nonpositiveLengthBoundary ∨ resolve r = .emptyChildBoundary ∨
    resolve r = .negativeWidthBoundary ∨ resolve r = .binPointBoundary ∨
    resolve r = .negativeLatencyBoundary ∨ resolve r = .negativeSyncDelayBoundary ∨
    resolve r = .unknownImplementationBoundary ∨ ∃ c, resolve r = .resolved c := by
  cases resolve r <;> simp

theorem legal_config_resolves (c : Config) (h : Legal c) :
    resolve (rawOfConfig c) = .resolved c := by
  obtain ⟨hn, hw, hl, hlo, hhi⟩ := h
  have hn' : ¬(c.accLen : Int) ≤ 0 := by omega
  have hw' : ¬(c.width : Int) = 0 := by omega
  have hnegw : ¬(c.width : Int) < 0 := by omega
  have hbp : ¬(c.binPtIn < 0 ∨ (c.width : Int) < c.binPtIn) := by omega
  have hnegl : ¬((c.mulLatency : Int) < 0 ∨ (c.addLatency : Int) < 0) := by omega
  have hl' : ¬(c.mulLatency : Int) + (c.addLatency : Int) = 0 := by
    unfold latency at hl; omega
  simp only [resolve, rawOfConfig, Int.toNat_natCast, hn', hw', hnegw, hbp, hnegl,
    hl', ite_false, Cmac.parse_implementation_name]

theorem resolved_config_legal (r : RawConfig) (c : Config)
    (h : resolve r = .resolved c) : Legal c := by
  unfold resolve at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  simp only [Legal, latency]
  omega

/-- Both child CMAC operand binary points receive the outer mask binPtIn. -/
def childConfig (c : Config) : Cmac.Config :=
  ⟨c.accLen, c.width, c.binPtIn,
    c.width, c.binPtIn,
    c.mulLatency, c.addLatency, c.implementation⟩

def childRaw (r : RawConfig) : Cmac.RawConfig :=
  ⟨r.accLen, r.width, r.binPtIn, r.width, r.binPtIn,
    r.mulLatency, r.addLatency, r.implementation, "Truncate", "Wrap", 0, 0⟩

theorem child_legal (c : Config) (h : Legal c) : Cmac.Legal (childConfig c) := by
  rcases h with ⟨hn, hw, hl, hlo, hhi⟩
  simp only [Cmac.Legal, childConfig, Cmac.productLatency, latency] at *
  omega

theorem resolved_child_consistency (c : Config) (h : Legal c) :
    Cmac.resolve (childRaw (rawOfConfig c)) = .resolved (childConfig c) := by
  exact Cmac.legal_config_resolves (childConfig c) (child_legal c h)

theorem generated_bin_point_propagated (c : Config) :
    (childConfig c).aPoint = c.binPtIn ∧ (childConfig c).bPoint = c.binPtIn ∧
    Cmac.productPoint (childConfig c) = 2 * c.binPtIn := by
  refine ⟨rfl, rfl, ?_⟩
  simp only [childConfig, Cmac.productPoint]
  omega

theorem resolution_bin_point_propagated (r : RawConfig) :
    (childRaw r).aPoint = r.binPtIn ∧ (childRaw r).bPoint = r.binPtIn := ⟨rfl, rfl⟩

theorem child_points_equal (c : Config) (hbp : c.binPtIn = (c.width : Int) - 1) :
    Cmac.productPoint (childConfig c) = Cmac.chainPoint (childConfig c) := by
  simp only [childConfig, Cmac.productPoint, Cmac.chainPoint, hbp]
  omega

theorem child_local_shift_exact (c : Config) :
    (Cmac.localShift (childConfig c) : Int) =
      Cmac.outputPoint (childConfig c) - 2 * c.binPtIn := by
  unfold Cmac.localShift Cmac.outputPoint
  simp only [childConfig, Cmac.productPoint]
  omega

theorem child_local_shift (c : Config) (hbp : c.binPtIn = (c.width : Int) - 1) :
    Cmac.localShift (childConfig c) = 0 := by
  simp [Cmac.localShift, Cmac.outputPoint, child_points_equal c hbp]

theorem child_chain_shift (c : Config) (hbp : c.binPtIn = (c.width : Int) - 1) :
    Cmac.chainShift (childConfig c) = 0 := by
  simp [Cmac.chainShift, Cmac.outputPoint, child_points_equal c hbp]

def componentWidth (c : Config) : Nat := c.width + c.width + 1 + Cmac.bitGrowth c.accLen
def chainWordWidth (c : Config) : Nat := componentWidth c + componentWidth c
def resultWordWidth (c : Config) : Nat :=
  Cmac.outputWidth (childConfig c) + Cmac.outputWidth (childConfig c)

theorem child_output_width (c : Config) (hbp : c.binPtIn = (c.width : Int) - 1) :
    Cmac.outputWidth (childConfig c) = componentWidth c := by
  exact (Cmac.equal_points_no_extension (childConfig c) (child_points_equal c hbp)).1

theorem result_word_width (c : Config) (hbp : c.binPtIn = (c.width : Int) - 1) :
    resultWordWidth c = chainWordWidth c := by
  simp [resultWordWidth, chainWordWidth, child_output_width c hbp]

theorem child_format (c : Config) (hbp : c.binPtIn = (c.width : Int) - 1) :
    Cmac.accumulatorWidth (childConfig c) = componentWidth c ∧
    Cmac.outputWidth (childConfig c) = componentWidth c ∧
    Cmac.outputPoint (childConfig c) = 2 * (c.width : Int) - 2 ∧
    Cmac.localShift (childConfig c) = 0 ∧ Cmac.chainShift (childConfig c) = 0 ∧
    Cmac.productLatency (childConfig c) = latency c := by
  refine ⟨rfl, child_output_width c hbp, ?_, child_local_shift c hbp, child_chain_shift c hbp, rfl⟩
  rw [Cmac.outputPoint, child_points_equal c hbp]
  simp only [Cmac.chainPoint, childConfig]
  omega

theorem bin_point_propagation_witness :
    Cmac.productPoint (childConfig {defaultConfig with binPtIn := 0}) = 0 ∧
    Cmac.productPoint (childConfig defaultConfig) = 6 ∧
    Cmac.outputPoint (childConfig {defaultConfig with binPtIn := 4}) = 8 ∧
    Cmac.localShift (childConfig {defaultConfig with binPtIn := 0}) = 6 := by decide

/-- Four equal-size unsigned packed words; concat order is HH,LL,HL,LH. -/
def quadWidth (w : Nat) : Nat := (w + w) + (w + w)

def pack4 {w : Nat} (words : Lane → BitVec w) : BitVec (quadWidth w) :=
  Cmac.pack (Cmac.pack (words .hh) (words .ll)) (Cmac.pack (words .hl) (words .lh))

def unpack4 (w : Nat) (word : BitVec (quadWidth w)) : Lane → BitVec w
  | .hh => (Cmac.Numerics.splitWord w (Cmac.Numerics.splitWord (w + w) word).1).1
  | .ll => (Cmac.Numerics.splitWord w (Cmac.Numerics.splitWord (w + w) word).1).2
  | .hl => (Cmac.Numerics.splitWord w (Cmac.Numerics.splitWord (w + w) word).2).1
  | .lh => (Cmac.Numerics.splitWord w (Cmac.Numerics.splitWord (w + w) word).2).2

theorem split_pack4 {w : Nat} (words : Lane → BitVec w) :
    unpack4 w (pack4 words) = words := by
  funext lane
  cases lane <;> simp [unpack4, pack4, Cmac.Numerics.split_pack]

theorem pack_split4 {w : Nat} (word : BitVec (quadWidth w)) :
    pack4 (unpack4 w word) = word := by
  simp only [pack4, unpack4]
  rw [Cmac.Numerics.pack_split, Cmac.Numerics.pack_split]
  exact Cmac.Numerics.pack_split (w := w + w) word

theorem packing_injective {w : Nat} (a b : Lane → BitVec w) :
    pack4 a = pack4 b ↔ a = b := by
  constructor
  · intro h
    have hs := congrArg (unpack4 w) h
    simpa only [split_pack4] using hs
  · intro h; rw [h]

theorem unpacking_injective {w : Nat} (a b : BitVec (quadWidth w)) :
    unpack4 w a = unpack4 w b ↔ a = b := by
  constructor
  · intro h
    have hs := congrArg pack4 h
    simpa only [pack_split4] using hs
  · intro h; rw [h]

def witnessConfig (n width m d : Nat) (point : Int) (i : Cmac.MultiplierImplementation) : Config :=
  ⟨n, width + 1, point, m, d, i⟩

theorem legal_witness (n width m d : Nat) (point : Int) (i : Cmac.MultiplierImplementation)
    (hn : 0 < n) (hl : 0 < m + d) (hlo : 0 ≤ point) (hhi : point ≤ (width + 1 : Int)) :
    Legal (witnessConfig n width m d point i) := by
  simp only [Legal, witnessConfig, latency]
  omega

/-- Active callers (`auto_tap_init.m`, `baseline_tap_init.m`, and nonempty `xeng_init.m`)
enforce this guard before cache reuse or redraw (CASPER-193). The standalone SLX mask has
no such guard. -/
def latencyGuard (add mult : Int) : Bool :=
  Cmac.latencyGuard add mult

def callerResolve (r : RawConfig) : Except String Resolution :=
  if latencyGuard r.addLatency r.mulLatency then .ok (resolve r)
  else .error "casper:cmacLatency"

theorem latency_guard_contract (a m : Int) :
    latencyGuard a m = true ↔ 0 ≤ a ∧ 0 ≤ m ∧ 0 ≤ a + m - 1 :=
  Cmac.latency_guard_contract a m

theorem caller_latency_error (r : RawConfig) :
    callerResolve r = .error "casper:cmacLatency" ↔
      r.addLatency < 0 ∨ r.mulLatency < 0 ∨ r.addLatency + r.mulLatency < 1 := by
  simp [callerResolve, latencyGuard, Cmac.latencyGuard]
  omega

theorem zero_sum_rejected (r : RawConfig) (h : r.addLatency + r.mulLatency = 0) :
    callerResolve r = .error "casper:cmacLatency" :=
  (caller_latency_error r).2 (Or.inr (Or.inr (by omega)))

theorem caller_legal (c : Config) (h : Legal c) :
    callerResolve (rawOfConfig c) = .ok (.resolved c) := by
  have hl : 0 < latency c := h.2.2.1
  unfold latency at hl
  have hguard : latencyGuard (rawOfConfig c).addLatency (rawOfConfig c).mulLatency = true :=
    (latency_guard_contract _ _).2 (by simp only [rawOfConfig]; omega)
  simp only [callerResolve, hguard, ite_true, legal_config_resolves c h]

theorem caller_sync_delay_nonneg (r : RawConfig) (c : Config)
    (h : callerResolve r = .ok (.resolved c)) :
    0 ≤ (c.addLatency : Int) + (c.mulLatency : Int) - 1 ∧
    ((c.addLatency : Int) + (c.mulLatency : Int) - 1) = (latency c - 1 : Nat) := by
  unfold callerResolve at h
  split at h
  · injection h with hres
    have hleg := resolved_config_legal r c hres
    have hl : 0 < latency c := hleg.2.2.1
    unfold latency at hl ⊢
    omega
  · contradiction

theorem boundary_witnesses :
    resolve ⟨1, 1, 0, 0, 1, "standard core"⟩ =
      .resolved ⟨1, 1, 0, 0, 1, .standard⟩ ∧
    resolve ⟨3, 1, 1, 1, 0, "behavioral HDL"⟩ =
      .resolved ⟨3, 1, 1, 1, 0, .behavioral⟩ ∧
    resolve ⟨1, 1, -1, 0, 1, "standard core"⟩ = .binPointBoundary ∧
    resolve ⟨1, 1, 2, 0, 1, "standard core"⟩ = .binPointBoundary ∧
    resolve ⟨0, 4, 3, 1, 1, "standard core"⟩ = .nonpositiveLengthBoundary ∧
    resolve ⟨1, 0, 50, 1, 1, "standard core"⟩ = .emptyChildBoundary ∧
    resolve ⟨1, -1, -30, 1, 1, "standard core"⟩ = .negativeWidthBoundary ∧
    resolve ⟨1, 1, 0, -1, 2, "standard core"⟩ = .negativeLatencyBoundary ∧
    resolve ⟨1, 1, 0, 0, 0, "standard core"⟩ = .negativeSyncDelayBoundary ∧
    resolve ⟨1, 1, 0, 1, 0, "unknown"⟩ = .unknownImplementationBoundary ∧
    callerResolve ⟨1, 1, 0, 0, 0, "standard core"⟩ = .error "casper:cmacLatency" ∧
    callerResolve ⟨1, 1, 0, -1, 2, "standard core"⟩ = .error "casper:cmacLatency" ∧
    callerResolve ⟨1, 1, 0, 0, 1, "standard core"⟩ =
      .ok (.resolved ⟨1, 1, 0, 0, 1, .standard⟩) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem nonpower_and_singleton_formats :
    Cmac.bitGrowth 1 = 0 ∧ Cmac.bitGrowth 3 = 2 ∧ Cmac.bitGrowth 5 = 3 ∧
    componentWidth ⟨1, 1, 0, 1, 0, .embedded⟩ = 3 := by decide

end Casper.DualPolCmac

namespace Casper.DualPolCmac.Mask

open Casper.Cmac.Mask

/-- Ordered child CMAC names matching the four lanes HH, LL, HL, LH. -/
def laneChildName : Lane → String
  | .hh => "cmac"
  | .ll => "cmac1"
  | .hl => "cmac2"
  | .lh => "cmac3"

/-- Exact nine ordered parameter pairs passed by `dual_pol_cmac`'s inline mask
`reuse_block(..., 'casper_library_correlator/cmac', ...)` call, propagating
`bin_pt_in` to both `bin_pt_a` and `bin_pt_b` on every child CMAC. -/
def wrapperWrites (c : Config) : List (String × Value) :=
  [("mult_latency", num c.mulLatency),
   ("add_latency", num c.addLatency),
   ("acc_len", num c.accLen),
   ("n_bits_a", num c.width),
   ("n_bits_b", num c.width),
   ("bin_pt_a", num c.binPtIn),
   ("bin_pt_b", num c.binPtIn),
   ("multiplier_implementation", .text (Cmac.implementationName c.implementation)),
   ("LinkStatus", .text "inactive")]

theorem wrapperWrites_propagates_binPtIn (c : Config) :
    ("bin_pt_a", num c.binPtIn) ∈ wrapperWrites c ∧
    ("bin_pt_b", num c.binPtIn) ∈ wrapperWrites c := by
  simp [wrapperWrites]

abbrev ParamMap := List (String × Value)

def lookupParam (name : String) : ParamMap → Option Value
  | [] => none
  | (k, v) :: rest => if k == name then some v else lookupParam name rest

def setParam (m : ParamMap) (kv : String × Value) : ParamMap :=
  kv :: m.filter (fun p => p.1 != kv.1)

def applyParamOverrides (base overrides : ParamMap) : ParamMap :=
  overrides.foldl setParam base

/-- Faithful `reuse_block` parameter preservation semantics:
matching or forced reuse calls `set_param(existing_blk, varargin{:})`, preserving
every omitted parameter on `existing`; fresh creation or replacement calls
`add_block(refblk, ..., varargin{:})`, starting from `template` defaults; duplicate
direct child handles raise `casper:MultipleBlocksForName`. -/
def reuseBlockParams (mode : Reuse) (existing template overrides : ParamMap) :
    Except String ParamMap :=
  match mode with
  | .multiple => .error "casper:MultipleBlocksForName"
  | .matching _ | .forced _ => .ok (applyParamOverrides existing overrides)
  | .fresh | .replace _ => .ok (applyParamOverrides template overrides)

private theorem lookupParam_filter_ne (m : ParamMap) (dropName query : String)
    (hne : dropName ≠ query) :
    lookupParam query (m.filter (fun p => p.1 != dropName)) = lookupParam query m := by
  induction m with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    by_cases hk : k = dropName
    · subst hk
      have hq : (k == query) = false := beq_false_of_ne hne
      simp [List.filter, lookupParam, hq, ih]
    · have hnd : (k != dropName) = true := by
        simp [bne, beq_false_of_ne hk]
      simp only [List.filter, hnd, lookupParam]
      split
      · rfl
      · exact ih

private theorem lookupParam_setParam_ne (m : ParamMap) (kv : String × Value) (query : String)
    (hne : kv.1 ≠ query) :
    lookupParam query (setParam m kv) = lookupParam query m := by
  have hq : (kv.1 == query) = false := beq_false_of_ne hne
  change (if kv.1 == query then some kv.2 else lookupParam query (m.filter (fun p => p.1 != kv.1))) =
    lookupParam query m
  rw [hq]
  exact lookupParam_filter_ne m kv.1 query hne

private theorem lookupParam_applyOverrides_omitted (base overrides : ParamMap) (query : String)
    (homit : query ∉ overrides.map (·.1)) :
    lookupParam query (applyParamOverrides base overrides) = lookupParam query base := by
  induction overrides generalizing base with
  | nil => rfl
  | cons kv rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at homit
    rcases homit with ⟨hne, hrest⟩
    have hne' : kv.1 ≠ query := fun h => hne h.symm
    unfold applyParamOverrides
    rw [List.foldl_cons]
    change lookupParam query (applyParamOverrides (setParam base kv) rest) = lookupParam query base
    rw [ih (setParam base kv) hrest, lookupParam_setParam_ne base kv query hne']

theorem reuse_block_preserves_omitted_params (existing template overrides : ParamMap)
    (query : String) (id : Nat) (homit : query ∉ overrides.map (·.1)) :
    (reuseBlockParams (.matching id) existing template overrides).map (lookupParam query) =
      .ok (lookupParam query existing) ∧
    (reuseBlockParams (.forced id) existing template overrides).map (lookupParam query) =
      .ok (lookupParam query existing) ∧
    (reuseBlockParams .fresh existing template overrides).map (lookupParam query) =
      .ok (lookupParam query template) ∧
    (reuseBlockParams (.replace id) existing template overrides).map (lookupParam query) =
      .ok (lookupParam query template) ∧
    reuseBlockParams .multiple existing template overrides =
      .error "casper:MultipleBlocksForName" := by
  simp only [reuseBlockParams, Except.map, lookupParam_applyOverrides_omitted _ _ query homit,
    and_self]

theorem wrapper_reuse_preserves_omitted_child_params (c : Config)
    (existing template : ParamMap) (id : Nat) :
    ∀ p ∈ ["quantization", "overflow", "in_latency", "conv_latency"],
      (reuseBlockParams (.matching id) existing template (wrapperWrites c)).map (lookupParam p) =
        .ok (lookupParam p existing) ∧
      (reuseBlockParams (.forced id) existing template (wrapperWrites c)).map (lookupParam p) =
        .ok (lookupParam p existing) := by
  intro p hp
  have homit : p ∉ (wrapperWrites c).map (·.1) := by
    simp only [wrapperWrites, List.map, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
    rcases hp with rfl | rfl | rfl | rfl <;> decide
  have h := reuse_block_preserves_omitted_params existing template (wrapperWrites c) p id homit
  exact ⟨h.1, h.2.1⟩

/-- Standalone `strcmp(s, v)` (row char or 1×1 scalar-cell of row char; rejects nested cells
and column char arrays). -/
def standaloneStrcmp (s : String) (v : Value) : Bool := strcmp s v

/-- Cell-element `strcmp(s, varargin(1:2:end))` inside `get_var.m` (char-only; NEVER unwraps
scalar cells `{'key'}` or nested cells `{{'key'}}`). -/
def cellElementStrcmp (s : String) (v : Value) : Bool := charMatch s v

theorem strcmp_standalone_vs_cell_element :
    -- Standalone strcmp: positive row char and 1x1 scalar-cell of row char
    standaloneStrcmp "on" (.text "on") = true ∧
    standaloneStrcmp "on" (.chars [1, 2] [111, 110]) = true ∧
    standaloneStrcmp "on" (.cell [1, 1] [.text "on"]) = true ∧
    standaloneStrcmp "on" (.cell [1, 1] [.chars [1, 2] [111, 110]]) = true ∧
    -- Standalone strcmp: rejects nested {{'on'}}, column char ['o';'n'], empty {}, 1x2 cell, numeric
    standaloneStrcmp "on" (.cell [1, 1] [.cell [1, 1] [.text "on"]]) = false ∧
    standaloneStrcmp "on" (.chars [2, 1] [111, 110]) = false ∧
    standaloneStrcmp "on" (.cell [0, 0] []) = false ∧
    standaloneStrcmp "on" (.cell [1, 2] [.text "on", .text "on"]) = false ∧
    standaloneStrcmp "on" (num 1) = false ∧
    -- Cell-element strcmp (get_var): positive row char, rejects scalar-cell {'on'}, nested {{'on'}}, column char
    cellElementStrcmp "on" (.text "on") = true ∧
    cellElementStrcmp "on" (.chars [1, 2] [111, 110]) = true ∧
    cellElementStrcmp "on" (.cell [1, 1] [.text "on"]) = false ∧
    cellElementStrcmp "on" (.cell [1, 1] [.cell [1, 1] [.text "on"]]) = false ∧
    cellElementStrcmp "on" (.chars [2, 1] [111, 110]) = false := by
  decide +kernel

theorem get_var_cell_element_and_defaults_order :
    -- Exact ('defaults', defaults, varargin{:}) order: explicit varargin overrides defaults
    getVar "acc_len" (withDefaults [.text "acc_len", num 128] [.text "acc_len", num 64]) = num 64 ∧
    -- Explicit varargin first-match-wins and odd-positions-only (even value 'acc_len' skipped)
    getVar "acc_len" (withDefaults [.text "acc_len", num 128]
      [.text "other", .text "acc_len", .text "acc_len", num 32, .text "acc_len", num 16]) = num 32 ∧
    -- Miss falls back to leading 'defaults'
    getVar "acc_len" (withDefaults [.text "acc_len", num 128] [.text "n_bits_in", num 8]) = num 128 ∧
    -- Leading 'defaults' in ('defaults', defaults, varargin{:}) shadows trailing 'defaults' in varargin
    getVar "acc_len" (withDefaults [.text "acc_len", num 128]
      [.text "defaults", cells [.text "acc_len", num 999]]) = num 128 ∧
    -- Recursive defaults chain succeeds
    getVar "acc_len" (withDefaults (withDefaults [.chars [1, 7] [97, 99, 99, 95, 108, 101, 110], num 7] []) []) = num 7 ∧
    -- Cell-element lookup NEVER unwraps {'acc_len'}, {{'acc_len'}}, or {'defaults'}
    getVar "acc_len" [.cell [1, 1] [.text "acc_len"], num 64] = scalar .nan ∧
    getVar "acc_len" [.cell [1, 1] [.cell [1, 1] [.text "acc_len"]], num 64] = scalar .nan ∧
    getVar "acc_len" [.cell [1, 1] [.text "defaults"], cells [.text "acc_len", num 64]] = scalar .nan ∧
    -- Column char key ['o';'n'] is rejected
    getVar "on" [.chars [2, 1] [111, 110], num 1] = scalar .nan ∧
    -- Total exhaustion returns NaN
    getVar "missing" (withDefaults [.text "acc_len", num 128] []) = scalar .nan := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- All eleven MATLAB numeric/logical storage classes modeled by `Cmac.Mask.NumericClass`. -/
def allNumericClasses : List NumericClass :=
  [.double, .single, .logical, .int8, .uint8, .int16, .uint16, .int32, .uint32, .int64, .uint64]

theorem all_numeric_classes_complete :
    allNumericClasses.length = 11 ∧ allNumericClasses.Nodup ∧
    ∀ k : NumericClass, k ∈ allNumericClasses := by
  refine ⟨rfl, by decide, ?_⟩
  intro k
  cases k <;> simp [allNumericClasses]

theorem matlab_11class_and_equality_contracts :
    -- All 11 classes compare equal by value in isequal, but strictly distinct by class in sameValues
    (∀ a b : NumericClass, isequal (num 1 a) (num 1 b) = true ∧
      sameValues (num 1 a) (num 1 b) = (a == b)) ∧
    -- UTF-16 surrogate pair handling (U+1F600 = [0xD83D, 0xDE00])
    isequal (.text "😀") (.number .uint16 [1, 2] [⟨.finite 55357, none⟩, ⟨.finite 56832, none⟩]) = true ∧
    sameValues (.text "😀") (.number .uint16 [1, 2] [⟨.finite 55357, none⟩, ⟨.finite 56832, none⟩]) = false ∧
    sameValues (.text "😀") (.chars [1, 2] [55357, 56832]) = true ∧
    isequal (.chars [1, 2] [55357, 56832]) (.chars [1, 2] [55357, 56833]) = false ∧
    -- +/- Infinity and real/imaginary NaN semantics
    isequaln (scalar .posInf) (scalar .posInf) = true ∧
    isequaln (scalar .negInf) (scalar .negInf) = true ∧
    isequaln (scalar .posInf) (scalar .negInf) = false ∧
    isequal (scalar .nan) (scalar .nan) = false ∧
    isequaln (scalar .nan) (scalar .nan) = true ∧
    isequal (scalar (.finite 1) .double (some .nan)) (scalar (.finite 1) .double (some .nan)) = false ∧
    isequaln (scalar (.finite 1) .double (some .nan)) (scalar (.finite 1) .single (some .nan)) = true ∧
    isequaln (scalar (.finite 1) .double (some .nan)) (scalar (.finite 2) .double (some .nan)) = false ∧
    isequaln (scalar .nan .double (some (.finite 1))) (scalar (.finite 1) .double (some .nan)) = false ∧
    -- Empty shapes are all empty and distinguished by exact dimensions
    empty (.number .double [0, 0] []) = true ∧
    empty (.number .double [0, 2] []) = true ∧
    empty (.number .double [2, 0] []) = true ∧
    empty (.number .int32 [3, 0, 2] []) = true ∧
    isequaln (.number .double [0, 0] []) (.number .double [0, 2] []) = false ∧
    isequaln (.number .double [0, 2] []) (.number .double [2, 0] []) = false ∧
    sameValues (.cell [0, 2] []) (.cell [2, 0] []) = false ∧
    sameValues (.chars [0, 0] []) (.chars [3, 0, 2] []) = false := by
  refine ⟨?_, ?_⟩
  · intro a b
    cases a <;> cases b <;> decide +kernel
  · decide +kernel

/-- Faithful `invalidate_state.m` transition: sets `ud.state = []` (`none`) while leaving
`state_snapshot_version`, `state_snapshot`, and `parameters` intact. -/
def invalidateState (old : Saved) : Saved := invalidated old

theorem invalidate_state_preserves_snapshot_and_params (old : Saved) :
    (invalidateState old).state = none ∧
    (invalidateState old).version = old.version ∧
    (invalidateState old).snapshot = old.snapshot ∧
    (invalidateState old).fields = old.fields := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem invalidate_state_forces_miss (old : Saved) (hash : Value → Int) (args : List Value) :
    sameState (invalidateState old) hash args = false ∧
    sameStateExact (invalidateState old) hash args = false := by
  have hs : sameState (invalidateState old) hash args = false := invalidation_misses old hash args
  exact ⟨hs, by simp [sameStateExact, hs]⟩

theorem populated_cache_hit_then_invalidate_misses (hash : Value → Int) (oldKey : List Value) :
    sameState (writeState false hash (cells oldKey) oldKey) hash oldKey = true ∧
    (∀ (h' : Value → Int) (k' : List Value),
      sameState (invalidateState (writeState false hash (cells oldKey) oldKey)) h' k' = false ∧
      sameStateExact (invalidateState (writeState false hash (cells oldKey) oldKey)) h' k' = false) := by
  refine ⟨saved_key_hits hash oldKey, ?_⟩
  intro h' k'
  exact invalidate_state_forces_miss (writeState false hash (cells oldKey) oldKey) h' k'

theorem save_state_separate_key_and_library_contracts (hash : Value → Int) (args : List Value) :
    -- Library blocks never store a reusable hash/version/snapshot
    (∀ (h' : Value → Int) (k' : List Value),
      sameState (writeState true hash (cells args) args) h' k' = false ∧
      sameStateExact (writeState true hash (cells args) args) h' k' = false) ∧
    -- Separate-key persistent non-library block skips write when version/hash/snapshot/param classes match
    (let key := [.text "draw_version", num 4]
     let paramsDouble := [.text "n_bits_in", num 4 .double]
     let paramsInt32 := [.text "n_bits_in", num 4 .int32]
     let prior := writeState false hash (cells key) paramsDouble
     (match saveState false true prior hash (fun _ => .literal) (cells key :: paramsDouble) with
      | .unchanged => true
      | _ => false) = true ∧
     -- Class-only parameter change (double 4 -> int32 4) still triggers a write despite isequaln
     (match saveState false true prior hash (fun _ => .literal) (cells key :: paramsInt32) with
      | .written _ => true
      | _ => false) = true) := by
  refine ⟨?_, ?_⟩
  · intro h' k'
    simp [writeState, sameState, sameStateExact]
  · dsimp only
    have hv : isequaln (num 3) (num 3) = true := by decide +kernel
    have hv3 : isequal (num 3) (num 3) = true := by decide +kernel
    have hkey : isequaln (Value.cell [1, 2] [.text "draw_version", num 4])
        (Value.cell [1, 2] [.text "draw_version", num 4]) = true := by decide +kernel
    have hkeys : sameValues (Value.cell [1, 2] [.text "draw_version", num 4])
        (Value.cell [1, 2] [.text "draw_version", num 4]) = true := by decide +kernel
    have hfd : fieldMatch false [(.text "n_bits_in", num 4 .double)]
        (.text "n_bits_in", num 4 .double) = true := by decide +kernel
    have hftd : fieldMatch true [(.text "n_bits_in", num 4 .double)]
        (.text "n_bits_in", num 4 .double) = true := by decide +kernel
    have hfi : fieldMatch false [(.text "n_bits_in", num 4 .double)]
        (.text "n_bits_in", num 4 .int32) = true := by decide +kernel
    have hfti : fieldMatch true [(.text "n_bits_in", num 4 .double)]
        (.text "n_bits_in", num 4 .int32) = false := by decide +kernel
    have hemp : emptyError (fun _ => .literal) [.text "draw_version", num 4] = none := rfl
    have hrow : row 2 = [1, 2] := rfl
    simp [saveState, writeState, sameState, cells, hrow, parameters, pairs, hemp,
      hv, hv3, hkey, hkeys, hfd, hftd, hfi, hfti]

/-- Per-lane wrapper site: the `reuse_block` outcome for the CMAC child plus the
`Cmac.Mask.Site` for its `cmult*` and bus-helper subtree. -/
abbrev WrapperSite := Lane → Reuse × Site

def runLane (c : Config) (wsite : WrapperSite) (lane : Lane) : Bool × List (String × Step) :=
  let name := laneChildName lane
  let (cmacReuse, childSite) := wsite lane
  match cmacReuse with
  | .multiple => (false, [(name, .stop)])
  | .fresh | .replace _ =>
    let resetSite : Site := fun p =>
      let (ctx, m) := childSite p
      ({ctx with old := blank}, m)
    let res := visit resetSite (callbacks (childConfig c))
    (res.1, res.2.map fun s => (name, s))
  | .matching _ | .forced _ =>
    let res := visit childSite (callbacks (childConfig c))
    (res.1, res.2.map fun s => (name, s))

/-- Wrapper loop `for i = 1:length(cmacs), reuse_block(...); end`: visits lanes in
order and short-circuits immediately on the first failing child. -/
def runAllLanes (c : Config) (wsite : WrapperSite) : List Lane → Bool × List (String × Step)
  | [] => (true, [])
  | l :: rest =>
    let r := runLane c wsite l
    if r.1 then
      let tail := runAllLanes c wsite rest
      (tail.1, r.2 ++ tail.2)
    else r

def construct (wsite : WrapperSite) (r : RawConfig) :
    Except String (Bool × List (String × Step)) :=
  match callerResolve r with
  | .error e => .error e
  | .ok (.resolved c) => .ok (runAllLanes c wsite lanes)
  | .ok _ => .ok (false, [("dual_pol_cmac", .stop)])

theorem zero_never_draws (wsite : WrapperSite) (r : RawConfig)
    (h : r.addLatency + r.mulLatency = 0) :
    construct wsite r = .error "casper:cmacLatency" := by
  simp [construct, zero_sum_rejected r h]

theorem legal_wrapper_callbacks (wsite : WrapperSite) (c : Config) (h : Legal c) :
    construct wsite (rawOfConfig c) = .ok (runAllLanes c wsite lanes) := by
  simp [construct, caller_legal c h]

/-- Non-vacuous cache-clearing contract on post-delete failure for arbitrary prior
cache state `old` (never hardcoded empty cache). -/
theorem child_error_invalidates_and_short_circuits (old : Saved) (hash : Value → Int)
    (observe : Value → Evaluation) (library clear : Bool) (key : List Value) :
    redraw (⟨old, hash, observe, library, true⟩ : Context) key clear = .failed (invalidateState old) ∧
    (invalidateState old).snapshot = old.snapshot ∧
    (invalidateState old).fields = old.fields ∧
    ∀ (h' : Value → Int) (k' : List Value),
      sameState (invalidateState old) h' k' = false ∧
      sameStateExact (invalidateState old) h' k' = false := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro h' k'
  exact invalidate_state_forces_miss old h' k'

theorem lane_failure_short_circuits_later_lanes (c : Config) (wsite : WrapperSite)
    (l : Lane) (rest : List Lane) (hfail : (runLane c wsite l).1 = false) :
    runAllLanes c wsite (l :: rest) = runLane c wsite l := by
  simp [runAllLanes, hfail]

theorem first_lane_error_skips_remaining_lanes (c : Config) (wsite : WrapperSite)
    (hfail : (runLane c wsite .hh).1 = false) :
    (runAllLanes c wsite lanes).1 = false ∧
    (runAllLanes c wsite lanes).2.all (fun e => e.1 == "cmac") = true := by
  have hrun : runAllLanes c wsite lanes = runLane c wsite .hh := by
    simp [lanes, runAllLanes, hfail]
  rw [hrun]
  refine ⟨hfail, ?_⟩
  unfold runLane
  dsimp [laneChildName]
  cases (wsite .hh).1 <;> simp

/-- When `cmult*` misses cache (with arbitrary prior `old : Saved`), begins redraw
(`expire` + `deleteLines`), and its first sub-callback `a_replicate` fails, the
enclosing `cmult*` returns `false`, never emits `Step.save`, and never enters
`b_replicate`, `a_expand`, or `b_expand`. -/
theorem cmult_subcallback_failure_omits_save_and_short_circuits (c : Config)
    (old : Saved) (site : Site) (ctx : Context) (mode : Reuse)
    (hsite : site "cmult*" = (ctx, mode))
    (hinv : invoke .cmult ctx (childArgs (childConfig c)) mode = .rebuilt false (writeState ctx.library ctx.hash (cells (withDefaults cmultDefaults (childArgs (childConfig c)))) (withDefaults cmultDefaults (childArgs (childConfig c)))))
    (hsub : (visit site ⟨"a_replicate", .replica, replicaArgs, [⟨"a_replicate/bussify", .create, createArgs, []⟩]⟩) =
      (false, [Step.enter "a_replicate", Step.stop])) :
    (visit site (callbacks (childConfig c))).1 = false ∧
    Step.expire ∈ (visit site (callbacks (childConfig c))).2 ∧
    Step.deleteLines ∈ (visit site (callbacks (childConfig c))).2 ∧
    Step.save ∉ (visit site (callbacks (childConfig c))).2 ∧
    Step.enter "b_replicate" ∉ (visit site (callbacks (childConfig c))).2 ∧
    Step.enter "a_expand" ∉ (visit site (callbacks (childConfig c))).2 ∧
    Step.enter "b_expand" ∉ (visit site (callbacks (childConfig c))).2 ∧
    ∀ (h' : Value → Int) (k' : List Value),
      sameState (invalidateState old) h' k' = false := by
  have hcb : visit site (callbacks (childConfig c)) =
      (false, ([Step.enter "cmult*"] ++ (if ctx.library then [] else [Step.detach]) ++
        [Step.expire, Step.deleteLines]) ++ [Step.draw] ++
        [Step.enter "a_replicate", Step.stop]) := by
    unfold callbacks
    rw [visit]
    simp only [hsite, hinv]
    have ha : ("a" ++ "_replicate") = "a_replicate" := rfl
    have hab : ("a" ++ "_replicate/bussify") = "a_replicate/bussify" := rfl
    rw [ha, hab]
    simp only [visitAll, hsub, Bool.false_eq_true, ↓reduceIte, List.append_nil]
  rw [hcb]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, fun h' k' => (invalidate_state_forces_miss old h' k').1⟩
  · cases ctx.library <;> simp
  · cases ctx.library <;> simp
  · cases ctx.library <;> simp
  · cases ctx.library <;> simp
  · cases ctx.library <;> simp
  · cases ctx.library <;> simp

end Casper.DualPolCmac.Mask
