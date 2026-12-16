import CasperLean.Blocks.SyncGenConfig

namespace Casper.Blocks.SyncGen.Frontend

structure Constant where
  arith : String
  width : String
  bp : String
  text : String
  deriving DecidableEq, Repr

def programmed (n : Int) : Constant := ⟨"Unsigned", "32", "0", toString (constantArgument n)⟩

structure Context where
  saved : Cache
  current : Constant
  library : Bool
  correctMask : Bool
  emptyCheckFailed : Bool
  deriving DecidableEq, Repr

inductive InitializerResult
  | rejected (why : Failure)
  | cached (clocks : Int)
  | written (clocks : Int) (constant : Constant) (annotation : String) (saved : Saved)

def «initialize» (hash : Hash) (ctx : Context) (args : Pairs) : InitializerResult :=
  match resolveNumeric (resolveArguments args) with
  | .error e => .rejected e
  | .accepted n =>
    if ctx.emptyCheckFailed then .rejected .emptyMaskParam
    else if sameState hash ctx.saved (key args) && decide (ctx.current = programmed n)
      then .cached n
    else if ctx.correctMask then
      .written n (programmed n) ("sim_sync_period=" ++ toString n ++ " ")
        (saveState hash ctx.library (key args))
    else .rejected .maskTypeMismatch

/-- A specification of the complete saved key and all four Constant fields. -/
def Reusable (hash : Hash) (ctx : Context) (args : Pairs) (n : Int) : Prop :=
  let k := ("defaults", Value.cell [0,0] .nil) :: args
  ctx.saved = ⟨some 3, some (hash k), some k⟩ ∧
  ctx.current = ⟨"Unsigned", "32", "0", toString (n - 2)⟩

theorem cache_guard_iff (hash : Hash) (ctx : Context) (args : Pairs) (n : Int) :
    (sameState hash ctx.saved (key args) && decide (ctx.current = programmed n)) = true ↔
      Reusable hash ctx args n := by
  simp only [Bool.and_eq_true, same_state_iff, decide_eq_true_eq]
  rfl

theorem cached_iff (hash : Hash) (ctx : Context) (args : Pairs) (n : Int) :
    «initialize» hash ctx args = .cached n ↔
      resolveNumeric (resolveArguments args) = .accepted n ∧
      ctx.emptyCheckFailed = false ∧ Reusable hash ctx args n := by
  unfold «initialize»
  cases resolveNumeric (resolveArguments args) with
  | error => simp
  | accepted m =>
    by_cases e : m = n
    · subst m
      simp [ite_eq_iff, same_state_iff, Reusable, key, programmed, constantArgument]
    · simp [ite_eq_iff, e]

theorem write_iff (hash : Hash) (ctx : Context) (args : Pairs) (n : Int)
    (b : Constant) (label : String) (s : Saved) :
    «initialize» hash ctx args = .written n b label s ↔
      resolveNumeric (resolveArguments args) = .accepted n ∧
      ctx.emptyCheckFailed = false ∧ ¬Reusable hash ctx args n ∧ ctx.correctMask = true ∧
      b = ⟨"Unsigned", "32", "0", toString (n - 2)⟩ ∧
      label = "sim_sync_period=" ++ toString n ++ " " ∧ s = saveState hash ctx.library (key args) := by
  unfold «initialize»
  cases resolveNumeric (resolveArguments args) with
  | error => simp
  | accepted m =>
    by_cases e : m = n
    · subst m
      simp [ite_eq_iff, same_state_iff, Reusable, key, programmed, constantArgument]
      grind
    · simp [ite_eq_iff, e]

theorem validation_first (hash : Hash) (ctx : Context) (args : Pairs) (e : Failure)
    (bad : resolveNumeric (resolveArguments args) = .error e) :
    «initialize» hash ctx args = .rejected e := by
  simp [«initialize», bad]

theorem invalid_taps_rejected (hash : Hash) (ctx : Context) (args : Pairs)
    (bad : ¬ ∃ t : Int, scalar (getVar args "pfb_fir_taps") = some t ∧ 0 < t) :
    «initialize» hash ctx args = .rejected .invalidTaps := by
  apply validation_first
  have h : ¬ValidTaps (resolveArguments args) := bad
  simp [resolveNumeric, valid_taps_iff, h]

theorem missing_has_no_fallback (hash : Hash) (ctx : Context) (args : Pairs)
    (h : ∀ p ∈ args, "pfb_fir_taps" ≠ p.1) :
    «initialize» hash ctx args = .rejected .invalidTaps := by
  apply invalid_taps_rejected
  simp [(get_absent args _ (by decide)).mpr h, scalar]

theorem nonpositive_taps (hash : Hash) (ctx : Context) (args : Pairs) (t : ℚ)
    (got : scalar (getVar args "pfb_fir_taps") = some t) (bad : t ≤ 0) :
    «initialize» hash ctx args = .rejected .invalidTaps := by
  apply invalid_taps_rejected
  rintro ⟨z, h, pos⟩
  rw [Option.some.inj (got.symm.trans h)] at bad
  exact (not_lt.mpr bad) (by exact_mod_cast pos)

theorem stale_repaired (hash : Hash) (ctx : Context) (args : Pairs) (n : Int)
    (ok : resolveNumeric (resolveArguments args) = .accepted n)
    (empty : ctx.emptyCheckFailed = false) (correct : ctx.correctMask = true)
    (stale : ctx.current.arith ≠ "Unsigned" ∨ ctx.current.width ≠ "32" ∨
      ctx.current.bp ≠ "0" ∨ ctx.current.text ≠ toString (n - 2) ∨
      ctx.saved.snapshot ≠ some (("defaults", .cell [0,0] .nil) :: args)) :
    «initialize» hash ctx args =
      .written n ⟨"Unsigned","32","0",toString (n - 2)⟩ ("sim_sync_period=" ++ toString n ++ " ")
        (saveState hash ctx.library (key args)) := by
  refine (write_iff ..).mpr ⟨ok, empty, ?_, correct, rfl, rfl, rfl⟩
  rintro ⟨s,b⟩
  simp [s,b] at stale

theorem changed_wrong_mask (hash : Hash) (ctx : Context) (args : Pairs) (n : Int)
    (ok : resolveNumeric (resolveArguments args) = .accepted n)
    (empty : ctx.emptyCheckFailed = false) (miss : ¬Reusable hash ctx args n)
    (bad : ctx.correctMask = false) :
    «initialize» hash ctx args = .rejected .maskTypeMismatch := by
  have h := mt (cache_guard_iff hash ctx args n).mp miss
  simp only [«initialize», ok, empty, h, bad, Bool.false_eq_true, ite_false]

theorem initializer_cases_exhaustive (hash : Hash) (ctx : Context) (args : Pairs) :
    (∃ e, «initialize» hash ctx args = .rejected e) ∨
    (∃ n, «initialize» hash ctx args = .cached n) ∨
    ∃ n, «initialize» hash ctx args =
      .written n ⟨"Unsigned","32","0",toString (n - 2)⟩ ("sim_sync_period=" ++ toString n ++ " ")
        (saveState hash ctx.library (key args)) := by
  unfold «initialize»
  split
  · exact .inl ⟨_, rfl⟩
  split_ifs
  · exact .inl ⟨_, rfl⟩
  · exact .inr (.inl ⟨_, rfl⟩)
  · exact .inr (.inr ⟨_, rfl⟩)
  · exact .inl ⟨_, rfl⟩

/-- Installed configuration on either successful exit. -/
def installed : InitializerResult → Option CoreConfig
  | .cached n | .written n .. => some ⟨constantArgument n⟩
  | .rejected _ => none

theorem initializer_integer_contract (hash : Hash) (ctx : Context) (args : Pairs) (n : Int) :
    installed («initialize» hash ctx args) = some ⟨n - 2⟩ ↔
      resolveNumeric (resolveArguments args) = .accepted n ∧ ctx.emptyCheckFailed = false ∧
      (Reusable hash ctx args n ∨ ctx.correctMask = true) := by
  unfold «initialize»
  cases resolveNumeric (resolveArguments args) with
  | error => simp [installed]
  | accepted m =>
    by_cases e : m = n
    · subst m
      rw [← cache_guard_iff]
      cases ctx.emptyCheckFailed <;> cases ctx.correctMask <;>
        cases sameState hash ctx.saved (key args) <;> by_cases b : ctx.current = programmed n <;>
        simp [installed, constantArgument, b]
    · cases ctx.emptyCheckFailed <;> cases ctx.correctMask <;>
        cases sameState hash ctx.saved (key args) <;> by_cases b : ctx.current = programmed m <;>
        simp [installed, constantArgument, b, e]

def libraryParameters : Parameters := ⟨7, 256, 8, 4, [5, 2, 2, 2], 1⟩
def libraryConfig : CoreConfig := ⟨8958⟩

theorem library_lcm : reorderFactor libraryParameters.reorder = 10 := by decide

theorem library_period : periodExpression libraryParameters = 8960 := by
  unfold periodExpression
  rw [library_lcm]
  norm_num [libraryParameters]

theorem library_constant : constantArgument 8960 = 8958 := rfl

theorem library_resolution :
    resolveNumeric (resolveArguments (supplied libraryParameters)) = .accepted 8960 := by
  decide +kernel

def storedContext : Context :=
  ⟨⟨none, some 77739387, none⟩, ⟨"Signed (2's comp)", "32", "0", "8958"⟩, false, true, false⟩

theorem library_initializer (hash : Hash) :
    «initialize» hash storedContext (supplied libraryParameters) =
      .written 8960 ⟨"Unsigned","32","0","8958"⟩ "sim_sync_period=8960 "
        (saveState hash false (key (supplied libraryParameters))) :=
  stale_repaired hash storedContext _ 8960 library_resolution rfl rfl (.inl (by decide))

def integerParameters (z : Int) : Parameters := ⟨1, 1, 1, 1, [], (z : ℚ) + 2⟩

theorem integer_parameter_argument (z : Int) :
    periodExpression (integerParameters z) - 2 = (z : ℚ) := by
  simp [periodExpression, integerParameters]

theorem integer_parameter_resolution (z : Int) (lo : 0 ≤ z) (hi : z ≤ 4294967295) :
    resolveNumeric (resolveArguments (supplied (integerParameters z))) = .accepted (z+2) := by
  change finish (integerParameters z) 1 false = _
  have round := binary64_int (z+2) (by rw [abs_of_nonneg (by omega)]; omega)
  have cast : (↑z : ℚ) + 2 = ↑(z+2 : Int) := by push_cast; rfl
  have ev : evaluated (integerParameters z) 1 = (↑(z+2 : Int) : ℚ) := by
    have one : binary64 1 = 1 := by decide +kernel
    simp only [evaluated, integerParameters, cast, round, one, Nat.cast_one, mul_one, div_one]
  have pos : (0 : ℚ) < ↑(z+2 : Int) := by exact_mod_cast (by omega : 0 < z+2)
  have h : ordinary (↑(z+2 : Int)) = some (z+2) :=
    (ordinary_iff ..).mpr (by rw [sub_self, abs_zero]; constructor <;> [linarith; constructor <;> linarith])
  simp only [finish, selectClock, ev, pos, ite_true, Bool.false_eq_true, ite_false, h]
  rw [ite_eq_left (by omega)]

theorem every_config_reachable (hash : Hash) (c : CoreConfig)
    (lo : 0 ≤ c.rawConstant) (hi : c.rawConstant ≤ 4294967295) :
    installed («initialize» hash storedContext (supplied (integerParameters c.rawConstant))) =
      some c := by
  have h := (initializer_integer_contract hash storedContext _ (c.rawConstant+2)).mpr
    ⟨integer_parameter_resolution _ lo hi, rfl, .inr rfl⟩
  simpa using h

theorem constant_partition (c : CoreConfig) :
    c.rawConstant < 0 ∨ c.rawConstant = 0 ∨
    (0 < c.rawConstant ∧ c.rawConstant ≤ 2147483647) ∨
    (2147483648 ≤ c.rawConstant ∧ c.rawConstant ≤ 4294967295) ∨
    4294967295 < c.rawConstant := by omega

theorem constant_range (c : CoreConfig) :
    0 ≤ saturate32 c.rawConstant ∧ saturate32 c.rawConstant ≤ 4294967295 :=
  ⟨saturate32_lower _, saturate32_upper _⟩

theorem constant_below_range (c : CoreConfig) (h : c.rawConstant ≤ 0) :
    saturate32 c.rawConstant = 0 := saturate32_low _ h

theorem constant_in_range (c : CoreConfig) (hl : 0 ≤ c.rawConstant)
    (hu : c.rawConstant ≤ 4294967295) :
    saturate32 c.rawConstant = c.rawConstant := saturate32_exact _ hl hu

theorem upper_half_exact (z : Int) (lo : 2147483648 ≤ z) (hi : z ≤ 4294967295) :
    programmed (z+2) = ⟨"Unsigned","32","0",toString z⟩ ∧ saturate32 z = z :=
  ⟨by simp [programmed, constantArgument], saturate32_exact z (by change 0 ≤ z; omega) hi⟩

theorem constant_zero_iff (c : CoreConfig) :
    saturate32 c.rawConstant = 0 ↔ c.rawConstant ≤ 0 := by
  unfold saturate32 unsignedMin unsignedMax
  omega

theorem constant_positive_iff (c : CoreConfig) :
    0 < saturate32 c.rawConstant ↔ 0 < c.rawConstant := by
  unfold saturate32 unsignedMin unsignedMax
  omega

theorem drawing_nodes_independent (c d : CoreConfig) :
    (drawing c).blocks.map Prod.fst = (drawing d).blocks.map Prod.fst := rfl

theorem drawing_wires_independent (c d : CoreConfig) :
    (drawing c).wires = (drawing d).wires := rfl

theorem drawing_no_simulink_inputs (c : CoreConfig) :
    (drawing c).blocks.filter (fun b => match b.2 with
      | .inport _ => true | _ => false) = [] := rfl

theorem drawing_single_output (c : CoreConfig) :
    (drawing c).blocks.filter (fun b => match b.2 with
      | .outport _ => true | _ => false) = [(Node.out, Casper.HW.Prim.outport 1)] := rfl

theorem threshold_modes_exhaustive (c : CoreConfig) (x : Inputs) :
    threshold c.rawConstant x = saturate32 c.rawConstant ∨
      threshold c.rawConstant x = (x.syncPeriodVar.val : Int) := by
  cases h : lsb x.syncPeriodSel <;> simp [threshold, h]

end Casper.Blocks.SyncGen.Frontend

namespace Casper.Blocks.SyncGen.Frontend

theorem empty_param_failure (hash : Hash) (ctx : Context) (args : Pairs) (n : Int)
    (ok : resolveNumeric (resolveArguments args) = .accepted n)
    (bad : ctx.emptyCheckFailed = true) :
    «initialize» hash ctx args = .rejected .emptyMaskParam := by
  simp [«initialize», ok, bad]

theorem save_fields (hash : Hash) (lib : Bool) (xs : Pairs) :
    (saveState hash lib (key xs)).persistent = true ∧
    (saveState hash lib (key xs)).cache =
      if lib then ⟨none,none,none⟩ else
        ⟨some 3, some (hash (("defaults", .cell [0,0] .nil) :: xs)),
          some (("defaults", .cell [0,0] .nil) :: xs)⟩ := ⟨rfl, rfl⟩

theorem invalid_taps_examples (hash : Hash) (ctx : Context) (tail : Pairs) :
    «initialize» hash ctx (("pfb_fir_taps", number 0) :: tail) = .rejected .invalidTaps ∧
    «initialize» hash ctx (("pfb_fir_taps", number (-1)) :: tail) = .rejected .invalidTaps ∧
    «initialize» hash ctx (("pfb_fir_taps", number (3/2)) :: tail) = .rejected .invalidTaps ∧
    «initialize» hash ctx (("pfb_fir_taps", .logical [1,1] [false]) :: tail) =
      .rejected .invalidTaps := by
  refine ⟨rfl,rfl,?_,rfl⟩
  apply invalid_taps_rejected
  change ¬∃ t : Int, some (3/2 : ℚ) = some (t : ℚ) ∧ 0 < t
  rintro ⟨t,e,_⟩
  have h := congrArg Rat.den (Option.some.inj e)
  rw [show (3/2 : ℚ).den = 2 by decide +kernel] at h
  simp at h

theorem arithmetic_failures :
    resolveNumeric (resolveArguments (supplied {libraryParameters with reorder := [2, 0]})) =
      .error .invalidReorder ∧
    resolveNumeric (resolveArguments (supplied {libraryParameters with reorder := [2^64]})) =
      .error .reorderLCMOverflow ∧
    resolveNumeric (resolveArguments (supplied {libraryParameters with
      reorder := [18446744073709551615, 7]})) = .error .reorderLCMOverflow ∧
    resolveNumeric (resolveArguments (supplied {libraryParameters with simultaneousInputs := 0})) =
      .error .invalidSyncPeriod ∧
    resolveNumeric (resolveArguments (supplied (integerParameters (-1)))) =
      .error .invalidSyncPeriod ∧
    resolveNumeric (resolveArguments (supplied (integerParameters 4294967296))) =
      .error .invalidSyncPeriod := by
  decide +kernel

end Casper.Blocks.SyncGen.Frontend
