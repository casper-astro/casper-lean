import Std

/-!
Pinned `casper_library_communications/spead_unpack` configuration and callback plan.
The source is mlib_devel 399af2dbf3766648359443b6389f79f72bb1368b,
`spead_unpack_init.m` and communications SLX SID 2827. Raw expression evaluation,
port-name parsing, and System Generator conversion/defaults are external to this
resolved integer adapter. Source errors and adapter-domain errors are distinct.
-/
namespace Casper.Blocks.SpeadUnpack

/-- Integer mask values retain negative/error cases. Lists preserve supplied order. -/
structure RawConfig where
  maxPktLenBits : Int
  msw : Int
  lsw : Int
  version : Int
  directIds : List Int
  indirectIds : List Int
  combineErrors : Bool
  deriving DecidableEq, Repr

/-- Exact library-mask defaults under the repaired unsigned decimal/hex parser. -/
def RawConfig.default : RawConfig :=
  ⟨10, 64, 40, 4, [5632, 4660], [6144], true⟩

/-- MATLAB strcmp against the literal `on`, not generic truthiness. -/
def combineFromString (s : String) : Bool := s == "on"

/-- Chosen unsigned wrap adapter. This models a resolved conversion, not a claim
that the upstream vendor accepts every out-of-range raw integer. -/
def encode (bits : Nat) (value : Int) : Nat :=
  (value % (Int.ofNat (2 ^ bits))).toNat % (2 ^ bits)

/-- Parameters supplied to the executable clock model. -/
structure Config where
  dataBits : Nat
  lowBits : Nat
  idBits : Nat
  expectedIds : List Nat
  versionByte : Nat
  combineErrors : Bool
  deriving DecidableEq, Repr

def Config.itemCount (c : Config) : Nat := c.expectedIds.length

def Config.headerLimit (c : Config) : Nat := c.itemCount + 1

/-- Physical input and output data words remain 64 bits even when MSW differs.
Byte-width expressions use the declared truncation adapter. -/
def Config.expectedHeader (c : Config) : Nat :=
  (83 * 2^56 + (c.versionByte % 256) * 2^48 +
    ((c.idBits / 8) % 256) * 2^40 + ((c.lowBits / 8) % 256) * 2^32 +
    c.itemCount % 65536) % 2^64

/-- The direct marker is added to each direct ID, including compulsory 1–4. -/
def directMask (r : RawConfig) : Int := Int.ofNat (2 ^ ((r.msw - r.lsw).toNat - 1))

def extraIds (r : RawConfig) : List Int :=
  r.directIds.map (fun i => directMask r + i) ++ r.indirectIds

def itemIds (r : RawConfig) : List Int :=
  ([1, 2, 3, 4] ++ r.directIds).map (fun id => directMask r + id) ++ r.indirectIds

def extraCount (r : RawConfig) : Nat := r.directIds.length + r.indirectIds.length

def resolvedConfig (r : RawConfig) : Config where
  dataBits := r.maxPktLenBits.toNat + 1
  lowBits := r.lsw.toNat
  idBits := (r.msw - r.lsw).toNat
  expectedIds := (itemIds r).map (encode (r.msw - r.lsw).toNat)
  versionByte := encode 8 r.version
  combineErrors := r.combineErrors

/-- Evaluated integer widths and exact unsigned ID range checked by the source. -/
def widthsValid (r : RawConfig) : Bool :=
  decide (0 < r.lsw ∧ r.lsw < r.msw ∧ r.msw ≤ 64)

def idsValid (r : RawConfig) : Bool :=
  (([1, 2, 3, 4] ++ r.directIds) ++ r.indirectIds).all
    (fun id => decide (0 ≤ id ∧ id < directMask r))

/-- MATLAB integer-expression evaluation precedes this resolved source domain. -/
structure SourceLegal (r : RawConfig) : Prop where
  widths : widthsValid r = true
  ids : idsValid r = true
  nonempty : extraCount r ≠ 0

inductive ResolveError where
  | widthError | idError | noExtraHeaders | adapterDataWidth
  deriving DecidableEq, Repr

/-- Source guard order is width, exact ID range, then extra-header count. The
final counter-width check is an explicit resolved-primitive adapter boundary. -/
def resolve (r : RawConfig) : Except ResolveError Config :=
  if !widthsValid r then .error .widthError
  else if !idsValid r then .error .idError
  else if extraCount r = 0 then .error .noExtraHeaders
  else if r.maxPktLenBits < 0 then .error .adapterDataWidth
  else .ok (resolvedConfig r)

def ResolvedDomain (r : RawConfig) : Prop :=
  0 < extraCount r ∧ 0 ≤ r.maxPktLenBits ∧
    widthsValid r = true ∧ idsValid r = true

instance resolvedDomainDecidable (r : RawConfig) : Decidable (ResolvedDomain r) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

theorem encoded_word_bound (bits : Nat) (value : Int) : encode bits value < 2 ^ bits := by
  exact Nat.mod_lt _ (Nat.pow_pos (by decide))

@[simp] theorem extraIds_length (r : RawConfig) : (extraIds r).length = extraCount r := by
  simp [extraIds, extraCount]

@[simp] theorem itemIds_length (r : RawConfig) : (itemIds r).length = 4 + extraCount r := by
  simp [itemIds, extraCount] <;> omega

@[simp] theorem resolved_item_count (r : RawConfig) :
    (resolvedConfig r).itemCount = 4 + extraCount r := by
  simp [resolvedConfig, Config.itemCount]

/-- Every resolved request is classified, including rejected signed values. -/
theorem configurations_exhaustive (r : RawConfig) :
    resolve r = .error .widthError ∨ resolve r = .error .idError ∨
    resolve r = .error .noExtraHeaders ∨ resolve r = .error .adapterDataWidth ∨
    resolve r = .ok (resolvedConfig r) := by
  unfold resolve
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inl rfl)
    · split
      · exact Or.inr (Or.inr (Or.inl rfl))
      · split
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

theorem resolve_of_domain (r : RawConfig) (h : ResolvedDomain r) :
    resolve r = .ok (resolvedConfig r) := by
  rcases h with ⟨he, hd, hw, hi⟩
  simp [resolve, hw, hi, show extraCount r ≠ 0 by omega,
    show ¬ r.maxPktLenBits < 0 by omega]

theorem success_shape (r : RawConfig) (c : Config) (h : resolve r = .ok c) :
    c = resolvedConfig r := by
  unfold resolve at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h
          rfl

theorem success_domain (r : RawConfig) (c : Config) (h : resolve r = .ok c) :
    ResolvedDomain r := by
  unfold resolve at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · unfold ResolvedDomain
          simp_all
          omega

theorem domain_source_legal (r : RawConfig) (h : ResolvedDomain r) : SourceLegal r :=
  ⟨h.2.2.1, h.2.2.2, by have := h.1; omega⟩

theorem successful_item_count (r : RawConfig) (c : Config) (h : resolve r = .ok c) :
    c.itemCount = 4 + r.directIds.length + r.indirectIds.length ∧ 5 ≤ c.itemCount := by
  have hc := success_shape r c h
  have he := (success_domain r c h).1
  subst c
  simp only [resolved_item_count, extraCount] at *
  omega

/-- Exact ordered mandatory/direct/indirect constant construction, before vendor encoding. -/
theorem expected_ids_order (r : RawConfig) :
    (resolvedConfig r).expectedIds =
      [encode (r.msw - r.lsw).toNat (directMask r + 1),
       encode (r.msw - r.lsw).toNat (directMask r + 2),
       encode (r.msw - r.lsw).toNat (directMask r + 3),
       encode (r.msw - r.lsw).toNat (directMask r + 4)] ++
      r.directIds.map (fun i => encode (r.msw - r.lsw).toNat (directMask r + i)) ++
      r.indirectIds.map (encode (r.msw - r.lsw).toNat) := by
  simp [resolvedConfig, itemIds, extraIds, List.map_append, List.map_map, Function.comp_def]

/-- Output numbers are one-based; item indices supplied here are zero-based. -/
def Config.valuePort (c : Config) (i : Nat) : Nat :=
  if c.combineErrors then 6 + i else 7 + 2 * i

def Config.itemErrorPort (c : Config) (i : Nat) : Option Nat :=
  if c.combineErrors then none else some (8 + 2 * i)

def Config.outputCount (c : Config) : Nat :=
  if c.combineErrors then 5 + c.itemCount else 6 + 2 * c.itemCount

inductive PublicPort where
  | packetStart | data | valid | eof | combinedError | firstError | lengthError
  | itemValue (index : Nat)
  | itemError (index : Nat)
  deriving DecidableEq, Repr

def splitItemPorts : List Nat → List PublicPort
  | [] => []
  | i :: is => .itemValue i :: .itemError i :: splitItemPorts is

def interfacePorts (c : Config) : List PublicPort :=
  [.packetStart, .data, .valid, .eof] ++
    if c.combineErrors then
      .combinedError :: (List.range c.itemCount).map PublicPort.itemValue
    else [.firstError, .lengthError] ++ splitItemPorts (List.range c.itemCount)

theorem splitItemPorts_length (is : List Nat) :
    (splitItemPorts is).length = 2 * is.length := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [splitItemPorts, ih, Nat.mul_add] <;> omega

theorem interface_shape (c : Config) : (interfacePorts c).length = c.outputCount := by
  cases h : c.combineErrors <;>
    simp [interfacePorts, Config.outputCount, h, splitItemPorts_length, Nat.add_assoc] <;> omega

theorem combined_port_mapping (c : Config) (h : c.combineErrors = true) (i : Nat) :
    c.valuePort i = 6 + i ∧ c.itemErrorPort i = none ∧
    c.outputCount = 5 + c.itemCount := by
  simp [Config.valuePort, Config.itemErrorPort, Config.outputCount, h]

theorem split_port_mapping (c : Config) (h : c.combineErrors = false) (i : Nat) :
    c.valuePort i = 7 + 2 * i ∧ c.itemErrorPort i = some (8 + 2 * i) ∧
    c.outputCount = 6 + 2 * c.itemCount := by
  simp [Config.valuePort, Config.itemErrorPort, Config.outputCount, h]

theorem value_ports_injective (c : Config) (i j : Nat) :
    c.valuePort i = c.valuePort j ↔ i = j := by
  cases h : c.combineErrors <;> simp [Config.valuePort, h] <;> omega

theorem item_ports_in_range (c : Config) (i : Nat) (h : i < c.itemCount) :
    1 ≤ c.valuePort i ∧ c.valuePort i ≤ c.outputCount := by
  cases hC : c.combineErrors <;> simp [Config.valuePort, Config.outputCount, hC] <;> omega

/-- A generated output after numeric sorting. The role and optional ID code are
decoded from its leaf Name; ancestors are deliberately absent from this projection.
Mandatory value names and error names have ID code zero. -/
structure CachePort where
  number : Int
  role : PublicPort
  idCode : Nat
  deriving DecidableEq, Repr

def portIdCode (c : Config) : PublicPort → Nat
  | .itemValue i => if 4 ≤ i then c.expectedIds[i]?.getD 0 else 0
  | _ => 0

def expectedGeneratedPorts (r : RawConfig) : List CachePort :=
  let c := resolvedConfig r
  ((interfacePorts c).drop 4).zipIdx.map
    (fun p => ⟨Int.ofNat (5 + p.2), p.1, portIdCode c p.1⟩)

/-- The cache guard observes only these fields. Boolean fields summarize the
individual has_params/connected checks, not complete graph integrity. canonicalLeafNames
means exact source spelling (including zero-padded hex), beyond decoded role/ID equality. retained
is the compatible resolved-graph interpretation used by reuseConfig. -/
structure CacheState where
  ports : List CachePort
  retained : Config
  value4Bits : Nat
  idLowWidth : Nat
  idHighWidth : Nat
  canonicalNumbers : Bool := true
  canonicalLeafNames : Bool := true
  idFormatsValid : Bool := true
  idRoutesIntact : Bool := true
  payloadBytePadValid : Bool := true
  payloadByteRoutes : Bool := true
  lengthCompareRoutes : Bool := true
  combinedLengthRoute : Bool := true
  splitLengthRoute : Bool := true
  lengthErrorLatency : Nat := 1
  deriving DecidableEq, Repr

def redrawCache (r : RawConfig) : CacheState :=
  { ports := expectedGeneratedPorts r
    retained := resolvedConfig r
    value4Bits := r.lsw.toNat
    idLowWidth := min (r.msw - r.lsw).toNat 32
    idHighWidth := (r.msw - r.lsw).toNat - 32 }

def cacheMatches (r : RawConfig) (old : CacheState) : Bool :=
  decide (old.ports = expectedGeneratedPorts r ∧
    old.retained.expectedIds = (resolvedConfig r).expectedIds ∧
    old.value4Bits = r.lsw.toNat ∧
    old.idLowWidth = min (r.msw - r.lsw).toNat 32 ∧
    old.idHighWidth = (r.msw - r.lsw).toNat - 32) &&
  old.canonicalNumbers && old.canonicalLeafNames && old.idFormatsValid && old.idRoutesIntact &&
  old.payloadBytePadValid && old.payloadByteRoutes && old.lengthCompareRoutes &&
  (if r.combineErrors then decide (old.lengthErrorLatency = 1) && old.combinedLengthRoute
   else old.splitLengthRoute)

inductive InitDecision where
  | widthError | idError | noExtraHeaders | redraw | reuse
  deriving DecidableEq, Repr

def cachePlan (r : RawConfig) (old : CacheState) : InitDecision :=
  if !widthsValid r then .widthError
  else if !idsValid r then .idError
  else if extraCount r = 0 then .noExtraHeaders
  else if cacheMatches r old then .reuse else .redraw

/-- Current expressions and checked constant IDs interpret a compatible retained
graph. The source's partial guard does not establish arbitrary cached-graph integrity. -/
def reuseConfig (r : RawConfig) (old : CacheState) : Config :=
  { resolvedConfig r with expectedIds := old.retained.expectedIds }

def selectedConfig (r : RawConfig) (old : CacheState) : Option Config :=
  match cachePlan r old with
  | .reuse => some (reuseConfig r old)
  | .redraw => some (resolvedConfig r)
  | _ => none

theorem cache_decisions_exhaustive (r : RawConfig) (old : CacheState) :
    cachePlan r old = .widthError ∨ cachePlan r old = .idError ∨
    cachePlan r old = .noExtraHeaders ∨ cachePlan r old = .redraw ∨
    cachePlan r old = .reuse := by
  cases h : cachePlan r old <;> simp [h]

theorem legal_cache_decision (r : RawConfig) (old : CacheState) (h : SourceLegal r) :
    cachePlan r old = if cacheMatches r old then .reuse else .redraw := by
  simp [cachePlan, h.widths, h.ids, h.nonempty]

theorem redraw_cache_matches (r : RawConfig) : cacheMatches r (redrawCache r) = true := by
  cases h : r.combineErrors <;> simp [cacheMatches, redrawCache, h]

theorem legal_redraw_reused (r : RawConfig) (h : SourceLegal r) :
    cachePlan r (redrawCache r) = .reuse := by
  rw [legal_cache_decision r _ h, redraw_cache_matches]
  rfl

theorem stale_constants_force_redraw (r : RawConfig) (old : CacheState)
    (h : SourceLegal r) (hid : old.retained.expectedIds ≠ (resolvedConfig r).expectedIds) :
    cachePlan r old = .redraw := by
  rw [legal_cache_decision r old h]
  simp [cacheMatches, hid]

theorem cache_count_mismatch_redraw (r : RawConfig) (old : CacheState)
    (h : SourceLegal r) (hc : old.ports.length ≠ (expectedGeneratedPorts r).length) :
    cachePlan r old = .redraw := by
  have hp : old.ports ≠ expectedGeneratedPorts r := fun h => hc (congrArg List.length h)
  rw [legal_cache_decision r old h]
  simp [cacheMatches, hp]

theorem reuse_requires_matching_cache (r : RawConfig) (old : CacheState)
    (h : cachePlan r old = .reuse) : cacheMatches r old = true := by
  by_cases hm : cacheMatches r old = true
  · exact hm
  · simp [cachePlan, hm] at h
    split at h <;> simp_all
    split at h <;> simp_all
    split at h <;> simp_all

theorem retained_ids_exact (r : RawConfig) (old : CacheState)
    (h : cachePlan r old = .reuse) :
    old.retained.expectedIds = (resolvedConfig r).expectedIds := by
  have hm := reuse_requires_matching_cache r old h
  simp only [cacheMatches, Bool.and_eq_true, decide_eq_true_eq] at hm
  exact hm.1.1.1.1.1.1.1.1.2.1

theorem reuse_config_current (r : RawConfig) (old : CacheState)
    (h : cachePlan r old = .reuse) : reuseConfig r old = resolvedConfig r := by
  simp [reuseConfig, retained_ids_exact r old h]

theorem cache_reuse_retains (r : RawConfig) (old : CacheState)
    (h : cachePlan r old = .reuse) : selectedConfig r old = some (reuseConfig r old) := by
  simp [selectedConfig, h]

theorem compatible_reuse_shape (r : RawConfig) (old : CacheState)
    (h : cachePlan r old = .reuse) :
    (reuseConfig r old).itemCount = 4 + extraCount r ∧
    (reuseConfig r old).combineErrors = r.combineErrors := by
  rw [reuse_config_current r old h]
  exact ⟨resolved_item_count r, rfl⟩

theorem cache_no_extra_priority (r : RawConfig) (old : CacheState)
    (hw : widthsValid r = true) (hi : idsValid r = true)
    (h : extraCount r = 0) : cachePlan r old = .noExtraHeaders := by
  simp [cachePlan, hw, hi, h]

/-- All list shapes and both modes are admitted when unsigned IDs fit below the
direct bit. The omitted case of negative/oversized raw IDs is explicitly rejected. -/
theorem integer_list_domain (ds inds : List Int) (h : 0 < ds.length + inds.length)
    (hids : ∀ id ∈ ds ++ inds, 0 ≤ id ∧ id < 8388608) (combined : Bool) :
    ResolvedDomain { RawConfig.default with directIds := ds, indirectIds := inds, combineErrors := combined } := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [extraCount, RawConfig.default] using h
  · change (0 : Int) ≤ 10
    decide
  · change widthsValid RawConfig.default = true
    decide
  · change (([1, 2, 3, 4] ++ ds) ++ inds).all
      (fun id : Int => decide (0 ≤ id ∧ id < 8388608)) = true
    apply List.all_eq_true.mpr
    intro id hi
    apply decide_eq_true
    rcases List.mem_append.mp hi with hd | hi
    · rcases List.mem_append.mp hd with hm | hd
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        omega
      · exact hids id (List.mem_append_left _ hd)
    · exact hids id (List.mem_append_right _ hi)

theorem default_resolves : resolve RawConfig.default = .ok (resolvedConfig RawConfig.default) := by
  rfl

theorem default_interface : (resolvedConfig RawConfig.default).itemCount = 7 ∧
    (resolvedConfig RawConfig.default).outputCount = 12 ∧
    (resolvedConfig RawConfig.default).dataBits = 11 ∧
    (resolvedConfig RawConfig.default).idBits = 24 ∧
    (resolvedConfig RawConfig.default).lowBits = 40 := by decide

theorem no_extra_rejected :
    resolve { RawConfig.default with directIds := [], indirectIds := [] } =
      .error .noExtraHeaders := by rfl

theorem no_extra_before_negative_width :
    resolve { RawConfig.default with directIds := [], indirectIds := [], maxPktLenBits := -3 } =
      .error .noExtraHeaders := by rfl

theorem negative_counter_width_rejected :
    resolve { RawConfig.default with maxPktLenBits := -1 } = .error .adapterDataWidth := by rfl

theorem zero_counter_mask_supported :
    resolve { RawConfig.default with maxPktLenBits := 0 } =
      .ok (resolvedConfig { RawConfig.default with maxPktLenBits := 0 }) := by rfl

theorem zero_low_width_rejected :
    resolve { RawConfig.default with lsw := 0 } = .error .widthError := by rfl

theorem zero_id_width_rejected :
    resolve { RawConfig.default with msw := 40 } = .error .widthError := by rfl

theorem negative_direct_rejected (id : Int) (h : id < 0) :
    resolve { RawConfig.default with directIds := [id], indirectIds := [] } =
      .error .idError := by
  simp [resolve, widthsValid, idsValid, RawConfig.default, directMask, show ¬ 0 ≤ id by omega]

theorem oversized_header_width_rejected :
    resolve { RawConfig.default with msw := 80, lsw := 48 } = .error .widthError := by rfl

theorem narrow_word_width_supported :
    resolve { RawConfig.default with msw := 48, lsw := 32 } =
      .ok (resolvedConfig { RawConfig.default with msw := 48, lsw := 32 }) := by rfl

def cacheOldRaw : RawConfig :=
  { RawConfig.default with directIds := [5], indirectIds := [] }

def cacheNewRaw : RawConfig := { cacheOldRaw with lsw := 32 }

/-- Even a redecoded correct leaf name does not hide stale actual constants. -/
def widthChangedCache : CacheState :=
  { redrawCache cacheNewRaw with retained := resolvedConfig cacheOldRaw }

theorem width_change_forces_redraw :
    cachePlan cacheNewRaw widthChangedCache = .redraw ∧
    selectedConfig cacheNewRaw widthChangedCache = some (resolvedConfig cacheNewRaw) := by decide

def splitModeRaw : RawConfig := { cacheOldRaw with combineErrors := false }
def splitModeCache : CacheState := redrawCache splitModeRaw

theorem split_reinitialization_reuses :
    cachePlan splitModeRaw splitModeCache = .reuse := by decide

theorem split_to_combined_redraw :
    cachePlan { splitModeRaw with combineErrors := true } splitModeCache = .redraw := by decide

theorem split_layout_length (r : RawConfig) (h : r.combineErrors = false) :
    (expectedGeneratedPorts r).length = 2 + 2 * (resolvedConfig r).itemCount := by
  simp [expectedGeneratedPorts, interfacePorts, resolvedConfig, h, splitItemPorts_length]
  omega

/-- The ordinal role distinguishes every split value port from every split error
port; no unanchored hdr regex participates in the repaired layout guard. -/
theorem split_value_error_roles_distinct (i j : Nat) :
    PublicPort.itemValue i ≠ PublicPort.itemError j := by intro h; cases h

/-- Unchanged saved-template facts remain historical observations. -/
structure SavedTemplate where
  headerConstants : List Int
  numItemPts : Nat
  numHeaders : Nat
  hdrCtrBits : Nat
  errorOrInputs : Nat
  deriving DecidableEq, Repr

def savedTemplate : SavedTemplate := ⟨[65535, 65535, 65535, 65535], 7, 8, 4, 9⟩

theorem default_id_width_exact :
    (resolvedConfig RawConfig.default).idBits = 24 ∧
    (redrawCache RawConfig.default).idLowWidth = 24 ∧
    (redrawCache RawConfig.default).idHighWidth = 0 := by decide

def idLow32 (id : Nat) : Nat := id % 2^32

def idHigh32 (id : Nat) : Nat := id / 2^32

theorem split_id_reconstruct (id : Nat) :
    idHigh32 id * 2^32 + idLow32 id = id := by
  simpa [idHigh32, idLow32, Nat.mul_comm] using Nat.div_add_mod id (2^32)

theorem split_id_low_bound (id : Nat) : idLow32 id < 2^32 := by
  exact Nat.mod_lt _ (by decide)

theorem split_id_high_bound (id : Nat) (h : id < 2^64) : idHigh32 id < 2^32 := by
  unfold idHigh32
  omega

/-- Width-bounded split: an ID below 2^w has a low Constant that fits min(w,32) bits and a
(possibly empty) high Constant that fits w-32 bits. -/
theorem split_id_fits (n w : Nat) (hn : n < 2 ^ w) :
    idLow32 n < 2 ^ (min w 32) ∧ idHigh32 n < 2 ^ (w - 32) := by
  unfold idLow32 idHigh32
  by_cases hw : w ≤ 32
  · have h32 : 2 ^ w ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hw
    have hn' : n < 2 ^ 32 := Nat.lt_of_lt_of_le hn h32
    have hmin : min w 32 = w := Nat.min_eq_left hw
    have hsub : w - 32 = 0 := by omega
    have hdiv : n / 2 ^ 32 = 0 := Nat.div_eq_of_lt hn'
    rw [hmin, hsub, Nat.mod_eq_of_lt hn', hdiv]
    exact ⟨hn, by decide⟩
  · have hmin : min w 32 = 32 := Nat.min_eq_right (by omega)
    rw [hmin]
    refine ⟨Nat.mod_lt _ (by decide), ?_⟩
    have hpow : 2 ^ w = 2 ^ (w - 32) * 2 ^ 32 := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hpow] at hn
    exact (Nat.div_lt_iff_lt_mul (by decide)).mpr hn

/-- Resolved unsigned parser values. MATLAB expression evaluation is outside this
function; the checked conversion preserves every admitted uint64 value exactly. -/
def normalizeIds (ids : List Int) : Option (List Nat) :=
  if ids.all (fun id => decide (0 ≤ id ∧ id < (2^64 : Nat))) then
    some (ids.map Int.toNat)
  else none

theorem normalized_ids_exact (ids : List Int)
    (h : ∀ id ∈ ids, 0 ≤ id ∧ id < (2^64 : Nat)) :
    normalizeIds ids = some (ids.map Int.toNat) ∧
    (ids.map Int.toNat).map Int.ofNat = ids := by
  constructor
  · have ha : ids.all (fun id => decide (0 ≤ id ∧ id < (2^64 : Nat))) = true :=
      List.all_eq_true.mpr (fun id hi => decide_eq_true (h id hi))
    simp only [normalizeIds, ha, ite_true]
  · rw [List.map_map]
    have hh : ids.map (fun id => Int.ofNat id.toNat) = ids.map (fun id => id) := by
      apply List.map_inj_left.mpr
      intro id hi
      exact Int.toNat_of_nonneg (h id hi).1
    exact hh.trans (List.map_id ids)

theorem fixed_default_ids_exact :
    (resolvedConfig RawConfig.default).expectedIds =
      [8388609, 8388610, 8388611, 8388612, 8394240, 8393268, 6144] ∧
    normalizeIds [5632, 4660, 6144] = some [5632, 4660, 6144] := by decide

/-- Positional unsigned literal semantics, valid for decimal and hexadecimal. -/
def literalValue (base : Nat) (digits : List Nat) : Nat :=
  digits.foldl (fun value digit => value * base + digit) 0

def parseLiteral (base : Nat) (digits : List Nat) : Option Nat :=
  if (base = 10 ∨ base = 16) ∧ digits.all (fun d => decide (d < base)) ∧
      literalValue base digits < 2^64 then some (literalValue base digits) else none

theorem literal_exact (base : Nat) (digits : List Nat)
    (hb : base = 10 ∨ base = 16) (hd : ∀ d ∈ digits, d < base)
    (hv : literalValue base digits < 2^64) :
    parseLiteral base digits = some (literalValue base digits) := by
  have ha : digits.all (fun d => decide (d < base)) = true :=
    List.all_eq_true.mpr (fun d h => decide_eq_true (hd d h))
  simp only [parseLiteral, hb, ha, hv, and_self, ite_true]

theorem hex_decimal_default_agree :
    parseLiteral 16 [1, 6, 0, 0] = parseLiteral 10 [5, 6, 3, 2] ∧
    parseLiteral 16 [1, 6, 0, 0] = some 5632 := by decide

theorem wide_id_low_bits_preserved :
    idHigh32 (2^54 + 1) * 2^32 + idLow32 (2^54 + 1) = 2^54 + 1 ∧
    idLow32 (2^54 + 1) = 1 := by decide


/-- Source bitor has the exact arithmetic interpretation used by encodedIds when
an unsigned ID fits below the direct bit. -/
theorem direct_flag_exact (bits id : Nat) (h : id < 2^bits) :
    id ||| 2^bits = id + 2^bits := Nat.or_two_pow_eq_add_of_lt h

theorem direct_flag_preserves_id (bits id : Nat) (h : id < 2^bits) :
    (id ||| 2^bits) % 2^bits = id ∧ (id ||| 2^bits) / 2^bits = 1 := by
  rw [direct_flag_exact bits id h]
  have hp : 0 < (2 : Nat)^bits := Nat.pow_pos (by decide)
  constructor
  · simp [Nat.add_mod, Nat.mod_eq_of_lt h]
  · simp [Nat.add_div hp, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h,
      Nat.ne_of_gt hp, Nat.not_le.mpr h]
    exact Nat.div_self hp


/-- The name returned by get_param(port, Name) is separate from its containing path. -/
structure ScopedPortName where
  parentPath : String
  leafName : String
  deriving DecidableEq, Repr

def leafLayoutMatches (expected : List String) (ports : List ScopedPortName) : Bool :=
  decide (ports.map ScopedPortName.leafName = expected)

def reparentPorts (parent : String) (ports : List ScopedPortName) : List ScopedPortName :=
  ports.map (fun p => { p with parentPath := parent })

theorem leaf_name_parent_invariant (expected : List String)
    (ports : List ScopedPortName) (parent : String) :
    leafLayoutMatches expected (reparentPorts parent ports) = leafLayoutMatches expected ports := by
  simp [leafLayoutMatches, reparentPorts, List.map_map, Function.comp_def]

/-- Resolved find_system result used by reuse_block's direct-child filter. -/
structure BlockCandidate where
  handle : Nat
  parentPath : String
  leafName : String
  deriving DecidableEq, Repr

def directChildren (parent name : String) (blocks : List BlockCandidate) : List BlockCandidate :=
  blocks.filter (fun b => decide (b.parentPath = parent ∧ b.leafName = name))

theorem direct_child_reuse_only (parent name : String) (blocks : List BlockCandidate)
    (b : BlockCandidate) (h : b ∈ directChildren parent name blocks) :
    b ∈ blocks ∧ b.parentPath = parent ∧ b.leafName = name := by
  simpa only [directChildren, List.mem_filter, decide_eq_true_eq] using h

theorem parent_block_excluded (parent name : String) (b : BlockCandidate)
    (h : b.parentPath ≠ parent) : directChildren parent name [b] = [] := by
  simp [directChildren, h]

/-- Counter branch semantics for the finite primitive and unbounded abstraction. -/
def finiteHeaderNext (modulus count : Nat) (reset capture : Bool) : Nat :=
  if reset then 0 else if capture then (count + 1) % modulus else count

def unboundedHeaderNext (count : Nat) (reset capture : Bool) : Nat :=
  if reset then 0 else if capture then count + 1 else count

/-- Header capture is gated by `count < headerLimit`, so wrapping cannot occur.
This discharges the finite-counter bridge for every modulus that contains the
configured threshold, including the source's 2^ceil(log2(H+2)). -/
theorem finite_header_counter_refinement (limit modulus count : Nat)
    (reset capture : Bool) (hCount : count ≤ limit) (hModulus : limit < modulus)
    (hCapture : capture = true → count < limit) :
    finiteHeaderNext modulus count reset capture = unboundedHeaderNext count reset capture ∧
    unboundedHeaderNext count reset capture ≤ limit := by
  cases reset with
  | true => simp [finiteHeaderNext, unboundedHeaderNext]
  | false =>
    cases capture with
    | false => simp [finiteHeaderNext, unboundedHeaderNext, hCount]
    | true =>
      have hNext : count + 1 ≤ limit := by
        have := hCapture rfl
        omega
      have hFits : count + 1 < modulus := by omega
      simp [finiteHeaderNext, unboundedHeaderNext, Nat.mod_eq_of_lt hFits, hNext]

theorem header_counter_reset_priority (modulus count : Nat) (capture : Bool) :
    finiteHeaderNext modulus count true capture = 0 ∧
    unboundedHeaderNext count true capture = 0 := by
  simp [finiteHeaderNext, unboundedHeaderNext]

theorem split_value_error_ports_disjoint (c : Config) (h : c.combineErrors = false)
    (i j : Nat) : c.itemErrorPort j ≠ some (c.valuePort i) := by
  simp [Config.valuePort, Config.itemErrorPort, h]
  omega

/-- Immutable structural constants from the saved source graph and initializer. -/
structure TimingPlan where
  inputDelay : Nat
  dataDelay : Nat
  validDelay : Nat
  eofDelay : Nat
  startDelay : Nat
  headerValueDelay : Nat
  itemCompareDelay : Nat
  firstRegisterDelay : Nat
  firstCompareDelay : Nat
  lengthGateDelay : Nat
  deriving DecidableEq, Repr

def sourceTiming : TimingPlan := ⟨1, 2, 2, 2, 1, 2, 1, 1, 1, 1⟩

theorem source_timing_partition :
    sourceTiming.inputDelay + sourceTiming.dataDelay = 3 ∧
    sourceTiming.inputDelay + sourceTiming.validDelay = 3 ∧
    sourceTiming.inputDelay + sourceTiming.eofDelay = 3 ∧
    sourceTiming.startDelay + 1 = sourceTiming.validDelay ∧
    sourceTiming.lengthGateDelay + 1 = sourceTiming.eofDelay ∧
    sourceTiming.firstRegisterDelay + sourceTiming.firstCompareDelay =
      sourceTiming.headerValueDelay := by
  decide

/-- For positive integer N=H+1, floor(log2 N)+1 is the least exponent whose
power of two is at least N+1. Hence this is exactly ceil(log2(H+2)) in the source. -/
def Config.headerCounterBits (c : Config) : Nat := Nat.log2 c.headerLimit + 1

theorem header_counter_power_contains_limit (c : Config) :
    c.headerLimit < 2 ^ c.headerCounterBits := Nat.lt_log2_self

theorem header_counter_bits_minimal (c : Config) (bits : Nat)
    (h : c.headerLimit < 2 ^ bits) : c.headerCounterBits ≤ bits := by
  have hn : c.headerLimit ≠ 0 := by simp [Config.headerLimit]
  have hl : Nat.log2 c.headerLimit < bits := (Nat.log2_lt hn).mpr h
  unfold Config.headerCounterBits
  omega

theorem source_header_counter_refinement (c : Config) (count : Nat)
    (reset capture : Bool) (hCount : count ≤ c.headerLimit)
    (hCapture : capture = true → count < c.headerLimit) :
    finiteHeaderNext (2 ^ c.headerCounterBits) count reset capture =
      unboundedHeaderNext count reset capture ∧
    unboundedHeaderNext count reset capture ≤ c.headerLimit :=
  finite_header_counter_refinement c.headerLimit (2 ^ c.headerCounterBits)
    count reset capture hCount (header_counter_power_contains_limit c) hCapture

/-- Unsigned wrapping is the identity throughout the admitted source range. -/
theorem encode_exact (bits : Nat) (value : Int)
    (h0 : 0 ≤ value) (hi : value < (2^bits : Nat)) :
    encode bits value = value.toNat := by
  have hn : value.toNat < 2^bits := by omega
  unfold encode
  change (value % ((2 ^ bits : Nat) : Int)).toNat % 2^bits = value.toNat
  rw [Int.emod_eq_of_lt h0 hi, Nat.mod_eq_of_lt hn]

theorem legal_item_bounds (r : RawConfig) (h : SourceLegal r)
    (id : Int) (hid : id ∈ itemIds r) :
    0 ≤ id ∧ id < (2 ^ (r.msw - r.lsw).toNat : Nat) := by
  have hw := h.widths
  simp only [widthsValid, decide_eq_true_eq] at hw
  have hwpos : 0 < (r.msw - r.lsw).toNat := by omega
  have powstep : (2 : Nat) ^ (r.msw - r.lsw).toNat =
      2 ^ ((r.msw - r.lsw).toNat - 1) * 2 := by
    calc
      (2 : Nat) ^ (r.msw - r.lsw).toNat =
          2 ^ (((r.msw - r.lsw).toNat - 1) + 1) :=
        congrArg (fun k => (2 : Nat) ^ k) (by omega)
      _ = _ := Nat.pow_succ _ _
  have hpow : ((2 ^ (r.msw - r.lsw).toNat : Nat) : Int) = 2 * directMask r := by
    rw [powstep]
    simp [directMask, Int.mul_comm]
  have hm : 0 < directMask r := by
    have hn : 0 < (2 : Nat) ^ ((r.msw - r.lsw).toNat - 1) := Nat.pow_pos (by decide)
    change (0 : Int) < ((2 ^ ((r.msw - r.lsw).toNat - 1) : Nat) : Int)
    omega
  have raw := List.all_eq_true.mp h.ids
  change id ∈ (([1, 2, 3, 4] ++ r.directIds).map (fun i => directMask r + i)) ++
    r.indirectIds at hid
  rcases List.mem_append.mp hid with hd | hi
  · rcases List.mem_map.mp hd with ⟨value, hv, rfl⟩
    have hr := raw value (List.mem_append_left _ hv)
    simp only [decide_eq_true_eq] at hr
    rw [hpow]
    omega
  · have hr := raw id (List.mem_append_right _ hi)
    simp only [decide_eq_true_eq] at hr
    rw [hpow]
    omega

/-- Every source-legal ordered ID is preserved exactly through the model adapter;
there is no saturation or wrap in a successfully admitted source configuration. -/
theorem legal_resolved_ids_exact (r : RawConfig) (h : SourceLegal r) :
    (resolvedConfig r).expectedIds = (itemIds r).map Int.toNat := by
  change (itemIds r).map (encode (r.msw - r.lsw).toNat) = _
  apply List.map_inj_left.mpr
  intro id hid
  have hb := legal_item_bounds r h id hid
  exact encode_exact _ _ hb.1 hb.2

/-- CASPER-371 width binding: each resolved expected ID is split into the low Constant of
`idLowWidth` bits and the high Constant of `idHighWidth` bits recorded by the redraw
cache; both halves fit those declared widths and reassemble the ID exactly. For
w <= 32 the high half is forced to zero and the low half is the whole ID. -/
theorem encoded_id_split_fits (r : RawConfig) (h : SourceLegal r) :
    ∀ n ∈ (resolvedConfig r).expectedIds,
      idLow32 n < 2 ^ (redrawCache r).idLowWidth ∧
      idHigh32 n < 2 ^ (redrawCache r).idHighWidth ∧
      idHigh32 n * 2 ^ 32 + idLow32 n = n := by
  intro n hn
  rw [legal_resolved_ids_exact r h] at hn
  rcases List.mem_map.mp hn with ⟨id, hid, rfl⟩
  obtain ⟨h0, h1⟩ := legal_item_bounds r h id hid
  have hlt : id.toNat < 2 ^ (r.msw - r.lsw).toNat := by omega
  obtain ⟨hl, hh⟩ := split_id_fits id.toNat _ hlt
  exact ⟨hl, hh, split_id_reconstruct _⟩

end Casper.Blocks.SpeadUnpack
