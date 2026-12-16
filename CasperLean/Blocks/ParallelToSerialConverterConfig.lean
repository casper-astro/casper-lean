import CasperLean.Blocks.ParallelToSerialConverter

/-! Resolved mask values, serializer_widths and the typed drawing cache.
Widths are checked before conversion to natural numbers. The drawing key keeps
the original classes and argument order, including the versioned defaults cell. -/

namespace Casper.ParallelToSerial

inductive NumericClass where
  | double | single | int8 | uint8 | int16 | uint16 | int32 | uint32 | int64 | uint64
  deriving DecidableEq

inductive InvalidValue where
  | nonScalar | nonReal | nonFinite | fractional | nonNumeric
  deriving DecidableEq

/-- Numeric payloads here are already evaluated, finite real scalar integers.
Other shapes and values retain a rejection category and opaque typed identity.
The defaults constructor represents the ordered chunk_order/draw_version cell. -/
inductive MaskValue where
  | number (kind : NumericClass) (value : Int)
  | logical (value : Bool)
  | chars (value : String)
  | invalid (reason : InvalidValue) (identity : String)
  | defaults (order : String) (version : Nat)
  deriving DecidableEq

abbrev Arguments := List (String × MaskValue)

def maskDefaults : Arguments :=
  [("pin_width", .number .double 128), ("sout_width", .number .double 16)]

def initializerDefaults : MaskValue := .defaults "MSB-first" 1

def drawingKey (args : Arguments) : Arguments := ("defaults", initializerDefaults) :: args

/-- The evaluated original key is retained even when a logical width is cast. -/
def integerValue : MaskValue → Option Int
  | .number _ z => some z
  | .logical b => some (if b then 1 else 0)
  | _ => none

def checkedWidth (v : MaskValue) : Option Nat :=
  (integerValue v).bind fun z =>
    if 0 < z ∧ z ≤ 4096 then some z.toNat else none

theorem checked_width_iff (v : MaskValue) (w : Nat) :
    checkedWidth v = some w ↔ integerValue v = some (w : Int) ∧ 0 < w ∧ w ≤ 4096 := by
  unfold checkedWidth
  cases integerValue v with
  | none => simp
  | some z =>
    simp only [Option.bind_some]
    split
    · simp only [Option.some.injEq]; omega
    · simp only [Option.some.injEq, reduceCtorEq, false_iff]; omega

theorem typed_widths (c : NumericClass) (z : Int) (bad : InvalidValue) (id : String)
    (version : Nat) :
    checkedWidth (.number c z) = (if 0 < z ∧ z ≤ 4096 then some z.toNat else none) ∧
    checkedWidth (.logical true) = some 1 ∧ checkedWidth (.logical false) = none ∧
    checkedWidth (.invalid bad id) = none ∧ checkedWidth (.chars id) = none ∧
    checkedWidth (.defaults id version) = none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def ChunkOrder.label : ChunkOrder → String
  | .msb => "MSB-first"
  | .lsb => "LSB-first"

def decodeOrder (v : MaskValue) : Option ChunkOrder :=
  if v = .chars "MSB-first" then some .msb
  else if v = .chars "LSB-first" then some .lsb else none

theorem decode_order_iff (v : MaskValue) (o : ChunkOrder) :
    decodeOrder v = some o ↔ v = .chars o.label := by
  cases o <;> unfold decodeOrder <;> split <;> simp_all [ChunkOrder.label]
  all_goals split <;> simp_all

/-- First matching name wins. Only order has a fallback in the initializer. -/
def requestedOrder (args : Arguments) : MaskValue :=
  (args.lookup "chunk_order").getD (match initializerDefaults with
    | .defaults name _ => .chars name
    | _ => .invalid .nonNumeric "missing")

def requestedWidth (args : Arguments) (name : String) : MaskValue :=
  (args.lookup name).getD (.invalid .nonFinite "NaN")

theorem initializer_defaults :
    initializerDefaults = .defaults "MSB-first" 1 ∧
    requestedOrder [] = .chars "MSB-first" ∧
    checkedWidth (requestedWidth [] "pin_width") = none ∧
    checkedWidth (requestedWidth [] "sout_width") = none := by decide

theorem first_named_order (v : MaskValue) (args : Arguments) :
    requestedOrder (("chunk_order", v) :: args) = v := by simp [requestedOrder, List.lookup]

/-- The prefix has no matching name. The suffix may contain any number of
duplicates. A fallback is used only when the entire list lacks the name. -/
def FirstOrDefault (args : Arguments) (name : String) (fallback value : MaskValue) : Prop :=
  (∃ before after, args = before ++ (name, value) :: after ∧
    ∀ pair ∈ before, name ≠ pair.1) ∨
  ((∀ pair ∈ args, name ≠ pair.1) ∧ value = fallback)

theorem lookup_first_iff (args : Arguments) (name : String) (fallback value : MaskValue) :
    (args.lookup name).getD fallback = value ↔ FirstOrDefault args name fallback value := by
  have found : args.lookup name = some value ↔
      ∃ before after, args = before ++ (name, value) :: after ∧
        ∀ pair ∈ before, name ≠ pair.1 := by
    simp only [List.lookup_eq_some_iff, bne_iff_ne]
  have absent : args.lookup name = none ↔ ∀ pair ∈ args, name ≠ pair.1 := by
    simp only [List.lookup_eq_none_iff, bne_iff_ne]
  rw [FirstOrDefault, ← found, ← absent]
  cases args.lookup name <;> simp [eq_comm]

theorem requested_order_iff (args : Arguments) (value : MaskValue) :
    requestedOrder args = value ↔ FirstOrDefault args "chunk_order" (.chars "MSB-first") value :=
  lookup_first_iff args "chunk_order" (.chars "MSB-first") value

theorem requested_width_iff (args : Arguments) (name : String) (value : MaskValue) :
    requestedWidth args name = value ↔ FirstOrDefault args name (.invalid .nonFinite "NaN") value :=
  lookup_first_iff args name (.invalid .nonFinite "NaN") value

/-- Three independent first occurrences, in any relative order. -/
def FirstArguments (args : Arguments) (p s order : MaskValue) : Prop :=
  FirstOrDefault args "pin_width" (.invalid .nonFinite "NaN") p ∧
  FirstOrDefault args "sout_width" (.invalid .nonFinite "NaN") s ∧
  FirstOrDefault args "chunk_order" (.chars "MSB-first") order

theorem first_arguments_iff (args : Arguments) (p s order : MaskValue) :
    FirstArguments args p s order ↔ requestedWidth args "pin_width" = p ∧
      requestedWidth args "sout_width" = s ∧ requestedOrder args = order := by
  rw [FirstArguments, requested_width_iff, requested_width_iff, requested_order_iff]

structure DrawingPlan where
  order : ChunkOrder
  count : Nat
  width : Nat
  deriving DecidableEq

def DrawingPlan.offsets (p : DrawingPlan) : List Nat :=
  (List.range p.count).map fun i => stageLane p.order p.count i * p.width

theorem plan_offsets_length (p : DrawingPlan) : p.offsets.length = p.count := by
  simp [DrawingPlan.offsets]

theorem plan_offset (p : DrawingPlan) (k : Nat) (hk : k < p.count) :
    p.offsets[k]'(by simpa [DrawingPlan.offsets] using hk) =
      stageLane p.order p.count k * p.width := by simp [DrawingPlan.offsets]

inductive InitError where
  | wrongMask | badPin | badSerial | nonMultiple | tooManyStages | badOrder
  deriving DecidableEq

def drawingPlan (p s order : MaskValue) : Except InitError DrawingPlan :=
  match checkedWidth p with
  | none => .error .badPin
  | some pin =>
    match checkedWidth s with
    | none => .error .badSerial
    | some w =>
      if pin % w ≠ 0 then .error .nonMultiple
      else if pin / w > 1023 then .error .tooManyStages
      else match decodeOrder order with
        | none => .error .badOrder
        | some o => .ok ⟨o, pin / w, w⟩

def validate (mask : Bool) (args : Arguments) : Except InitError DrawingPlan :=
  if mask then drawingPlan (requestedWidth args "pin_width") (requestedWidth args "sout_width")
    (requestedOrder args)
  else .error .wrongMask

theorem validate_first (mask : Bool) (args : Arguments) (p s order : MaskValue)
    (h : FirstArguments args p s order) :
    validate mask args = if mask then drawingPlan p s order else .error .wrongMask := by
  obtain ⟨hp, hs, ho⟩ := (first_arguments_iff _ _ _ _).mp h
  rw [validate, hp, hs, ho]

/-- Independent dimension and typed-input specification. -/
def Legal (n w : Nat) : Prop :=
  0 < n ∧ n ≤ 1023 ∧ 0 < w ∧ w ≤ 4096 ∧ n * w ≤ 4096

def Admits (p s order : MaskValue) (d : DrawingPlan) : Prop :=
  Legal d.count d.width ∧ integerValue p = some (↑(d.count * d.width) : Int) ∧
  integerValue s = some (d.width : Int) ∧ order = .chars d.order.label

theorem positive_plan (p s order : MaskValue) (d : DrawingPlan) (h : Admits p s order d) :
    drawingPlan p s order = .ok d := by
  obtain ⟨⟨hn, hmax, hw, hwmax, hpmax⟩, hp, hs, ho⟩ := h
  have a := (checked_width_iff p _).mpr ⟨hp, Nat.mul_pos hn hw, hpmax⟩
  have b := (checked_width_iff s _).mpr ⟨hs, hw, hwmax⟩
  simp [drawingPlan, a, b, Nat.mul_div_left _ hw, Nat.not_lt.mpr hmax,
    (decode_order_iff order _).mpr ho]

theorem runnable_dimensions (p s order : MaskValue) (d : DrawingPlan)
    (h : drawingPlan p s order = .ok d) : Admits p s order d := by
  unfold drawingPlan at h
  split at h
  · contradiction
  next pin hp =>
    split at h
    · contradiction
    next w hs =>
      split at h
      · contradiction
      next hm =>
        split at h
        · contradiction
        next hmax =>
          split at h
          · contradiction
          next o ho =>
            cases h
            obtain ⟨ep, pos, bound⟩ := (checked_width_iff _ _).mp hp
            obtain ⟨es, hw, hwmax⟩ := (checked_width_iff _ _).mp hs
            have eq : pin / w * w = pin :=
              Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (by omega))
            have hn : 0 < pin / w := by
              apply Nat.pos_of_ne_zero
              intro hz
              rw [hz, Nat.zero_mul] at eq
              omega
            exact ⟨⟨hn, Nat.le_of_not_gt hmax, hw, hwmax, by simpa only [eq] using bound⟩,
              by simpa only [eq] using ep, es, (decode_order_iff _ _).mp ho⟩

theorem runnable_iff (p s order : MaskValue) (d : DrawingPlan) :
    drawingPlan p s order = .ok d ↔ Admits p s order d :=
  ⟨runnable_dimensions p s order d, positive_plan p s order d⟩

theorem drawing_partition (mask : Bool) (args : Arguments) (d : DrawingPlan) :
    validate mask args = .ok d ↔ mask = true ∧
      Admits (requestedWidth args "pin_width") (requestedWidth args "sout_width")
        (requestedOrder args) d := by
  cases mask <;> simp [validate, runnable_iff]

def widthArgs (p s : MaskValue) : Arguments := [("pin_width", p), ("sout_width", s)]

theorem positive_runnable (o : ChunkOrder) (n w : Nat) (h : Legal n w)
    (a b : NumericClass) :
    validate true (("chunk_order", .chars o.label) ::
      widthArgs (.number a (n * w : Nat)) (.number b w)) = .ok ⟨o, n, w⟩ :=
  (drawing_partition _ _ _).mpr ⟨rfl, h, rfl, rfl, rfl⟩

theorem legacy_mask (p s : MaskValue) (n w : Nat) (h : Legal n w)
    (hp : integerValue p = some (↑(n * w) : Int)) (hs : integerValue s = some (w : Int)) :
    validate true (widthArgs p s) = .ok ⟨.msb, n, w⟩ :=
  (drawing_partition _ _ _).mpr ⟨rfl, h, hp, hs, rfl⟩

theorem one_stage_valid (o : ChunkOrder) (w : Nat) (hw : 0 < w) (hm : w ≤ 4096) :
    drawingPlan (.number .double w) (.number .double w) (.chars o.label) = .ok ⟨o, 1, w⟩ := by
  apply positive_plan
  simp [Admits, Legal, integerValue, hw, hm]

theorem mask_defaults : maskDefaults = widthArgs (.number .double 128) (.number .double 16) := rfl
theorem default_plan : validate true maskDefaults = .ok ⟨.msb, 8, 16⟩ := rfl

theorem boundary_witnesses :
    validate true [] = .error .badPin ∧
    drawingPlan (.number .int32 17) (.number .uint8 16) (.logical false) = .error .nonMultiple ∧
    drawingPlan (.number .double 4096) (.number .double 4) (.chars "MSB-first") =
      .error .tooManyStages ∧
    drawingPlan (.number .double 4092) (.number .double 4) (.chars "LSB-first") =
      .ok ⟨.lsb, 1023, 4⟩ ∧
    drawingPlan (.number .single 4096) (.number .uint16 4096) (.chars "MSB-first") =
      .ok ⟨.msb, 1, 4096⟩ := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- save_state writes one field per name. A later assignment replaces the
earlier field, while the snapshot still contains every argument in order. -/
def parameterFields : Arguments → Arguments
  | [] => []
  | x :: xs => if x.1 ∈ xs.map Prod.fst then parameterFields xs else x :: parameterFields xs

theorem unique_fields (args : Arguments) (h : (args.map Prod.fst).Nodup) :
    parameterFields args = args ∧ ∀ x ∈ args, args.lookup x.1 = some x.2 := by
  induction args with
  | nil => simp [parameterFields]
  | cons a xs ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    obtain ⟨hf, hl⟩ := ih h.2
    refine ⟨by simp [parameterFields, h.1, hf], ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [List.lookup]
    · have ne : x.1 ≠ a.1 := fun he =>
        h.1 (he ▸ List.mem_map_of_mem (f := Prod.fst) hx)
      simp [List.lookup, beq_eq_false_iff_ne.mpr ne, hl x hx]

/-- Missing/invalid fields cannot establish a hit. The legacy hash function
is arbitrary, so even a constant hash must be safe. -/
structure Cache where
  version : Option Nat
  state : Option Nat
  snapshot : Option Arguments
  parameters : Arguments

abbrev HashKey := Arguments → Nat

def sameStateExact (hash : HashKey) (c : Cache) (args : Arguments) : Bool :=
  let key := drawingKey args
  decide (c.version = some 3 ∧ c.state = some (hash key) ∧ c.snapshot = some key ∧
    c.parameters.length = key.length) &&
    key.all fun x => decide (c.parameters.lookup x.1 = some x.2)

def saveState (hash : HashKey) (library : Bool) (args : Arguments) : Cache :=
  let key := drawingKey args
  if library then ⟨none, none, none, parameterFields key⟩
  else ⟨some 3, some (hash key), some key, parameterFields key⟩

def invalidate (c : Cache) : Cache := { c with state := none }

theorem cache_hit_iff (hash : HashKey) (c : Cache) (args : Arguments) :
    sameStateExact hash c args = true ↔
      c.version = some 3 ∧ c.state = some (hash (drawingKey args)) ∧
      c.snapshot = some (drawingKey args) ∧ c.parameters.length = (drawingKey args).length ∧
      ∀ x ∈ drawingKey args, c.parameters.lookup x.1 = some x.2 := by
  simp [sameStateExact, List.all_eq_true, and_assoc]

theorem cache_typed_miss (hash : HashKey) (library : Bool) (old args : Arguments)
    (hne : old ≠ args) : sameStateExact hash (saveState hash library old) args = false := by
  cases library <;> simp [sameStateExact, saveState, drawingKey, hne]

theorem cache_round_trip (hash : HashKey) (args : Arguments)
    (h : ((drawingKey args).map Prod.fst).Nodup) :
    sameStateExact hash (saveState hash false args) args = true := by
  obtain ⟨hf, hl⟩ := unique_fields _ h
  rw [cache_hit_iff]
  simp only [saveState, Bool.false_eq_true, ↓reduceIte, hf]
  exact ⟨trivial, trivial, trivial, trivial, hl⟩

theorem library_miss (hash : HashKey) (old args : Arguments) :
    sameStateExact hash (saveState hash true old) args = false := by
  simp [sameStateExact, saveState]

theorem invalidate_contract (hash : HashKey) (c : Cache) (args : Arguments) :
    (invalidate c).parameters = c.parameters ∧ (invalidate c).state = none ∧
    sameStateExact hash (invalidate c) args = false := by
  simp [sameStateExact, invalidate]

inductive InitResult where
  | rejected (reason : InitError)
  | unchanged
  | rebuilt (plan : DrawingPlan)
  deriving DecidableEq

def initializeResolved (mask : Bool) (args : Arguments) (hash : HashKey) (c : Cache) : InitResult :=
  match validate mask args with
  | .error e => .rejected e
  | .ok d => if sameStateExact hash c args then .unchanged else .rebuilt d

/-- Validation uses the first values and the cache still sees the entire
ordered list, including shadowed arguments. -/
theorem initialize_first (mask : Bool) (args : Arguments) (hash : HashKey) (c : Cache)
    (p s order : MaskValue) (h : FirstArguments args p s order) :
    initializeResolved mask args hash c =
      if mask then
        match drawingPlan p s order with
        | .error e => .rejected e
        | .ok d => if sameStateExact hash c args then .unchanged else .rebuilt d
      else .rejected .wrongMask := by
  rw [initializeResolved, validate_first mask args p s order h]
  cases mask <;> rfl

def Accepted (mask : Bool) (args : Arguments) (d : DrawingPlan) : Prop :=
  mask = true ∧ Admits (requestedWidth args "pin_width") (requestedWidth args "sout_width")
    (requestedOrder args) d

theorem initialize_partition (mask : Bool) (args : Arguments) (hash : HashKey) (c : Cache) :
    (∀ e, initializeResolved mask args hash c = .rejected e ↔ validate mask args = .error e) ∧
    (initializeResolved mask args hash c = .unchanged ↔
      (∃ d, Accepted mask args d) ∧ sameStateExact hash c args = true) ∧
    (∀ d, initializeResolved mask args hash c = .rebuilt d ↔
      Accepted mask args d ∧ sameStateExact hash c args = false) := by
  have ha : ∀ d, Accepted mask args d ↔ validate mask args = .ok d :=
    fun d => (drawing_partition mask args d).symm
  cases hv : validate mask args <;> cases hc : sameStateExact hash c args <;>
    simp [initializeResolved, hv, hc, ha]

theorem initialize_wrong_mask (args : Arguments) (hash : HashKey) (c : Cache) :
    initializeResolved false args hash c = .rejected .wrongMask := rfl

theorem initialize_reuse (args : Arguments) (hash : HashKey) (d : DrawingPlan)
    (h : Accepted true args d) (hu : ((drawingKey args).map Prod.fst).Nodup) :
    initializeResolved true args hash (saveState hash false args) = .unchanged :=
  (initialize_partition _ _ _ _).2.1.mpr ⟨⟨d, h⟩, cache_round_trip _ _ hu⟩

end Casper.ParallelToSerial
