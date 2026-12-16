import CasperLean.Blocks.FineDelayFstopProgContract

/-! Contracts linking the actual callback, stored key, redraw requests and
counter interpretation. Hashes are observations of the same ordered cell.
The miss proofs hold even if those observations collide. -/
namespace Casper.Blocks.FineDelayFstopProg

theorem ordered_cell (args : Args) :
    argCell args = .cell [1,2 * args.length] (2 * args.length) ::
      (args.flatMap fun pair =>
        let units := utf16Units pair.1
        [[Token.array "char" (if units.isEmpty then [0,0] else [1,units.length])
          (units.map fun n => .integer (Int.ofNat n))], pair.2]).flatten := by
  have h : (args.flatMap fun p => [chars p.1,p.2]).length = 2 * args.length := by
    induction args with
    | nil => rfl
    | cons a xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
      omega
  unfold argCell cell
  rw [h]
  rfl

theorem empty_outcomes (probe : String → Recheck) (name : String) :
    badEmpty probe (name,number 1) = false ∧
    (badEmpty probe (name,[.array "double" [0,0] []]) = true ↔
      probe name = .evaluatesNonempty ∨ probe name = .evaluationError) ∧
    (badEmpty probe (name,cell [1,0] []) = true ↔
      probe name = .evaluatesNonempty ∨ probe name = .evaluationError) := by
  exact ⟨rfl,decide_eq_true_iff,decide_eq_true_iff⟩

theorem updated_key_hit (h : Nat) (args : Args) (cls : String) (hv : numericClass cls = true) :
    hit {save false h args with version := some (scalar cls 3)} (keyArgs args) (some h) = true := by
  rw [hit_iff]
  exact ⟨⟨_,rfl, by simp [scalar,untyped,hv]⟩,rfl,rfl,rfl⟩

theorem legacy_miss (old : Saved) (key : Args) (hash : Option Nat)
    (h : old.version = none ∨ old.state = none ∨ old.snapshot = none ∨ hash = none) :
    hit old key hash = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  obtain ⟨⟨v,hv,_⟩,hs,hk,hn⟩ := (hit_iff _ _ _).mp he
  rcases h with h | h | h | h
  · simp [h] at hv
  · simp [h] at hs
  · simp [h] at hn
  · simp [hk,h] at hs

def savedCallback : Args := callback (fieldsOf libraryDefaults)

/-- Representative equal-valued, differently typed calls at the saved mask.
Even the defaults are nested inside the versioned drawing key. -/
theorem typed_callback_collision (h : Nat) :
    let changed := callback {fieldsOf libraryDefaults with lanes := scalar "uint8" 2}
    rawFields (resolveFields changed) = libraryDefaults ∧
    equalN (argCell (keyArgs savedCallback)) (argCell (keyArgs changed)) = true ∧
    hit (save false h savedCallback) (keyArgs changed) (some h) = false := by
  dsimp only
  refine ⟨rfl,?_,?_⟩
  · decide +kernel
  · apply collision_miss
    change some (argCell (keyArgs savedCallback)) ≠ _
    decide +kernel

theorem typed_defaults_collision (h : Nat) :
    let changed := defaults.dropLast ++ [("block_version",scalar "single" 2)]
    let old := save false h savedCallback
    let altered := ("defaults",argCell changed)::savedCallback
    equalN (argCell defaults) (argCell changed) = true ∧
    hit old altered (some h) = false := by
  dsimp only
  constructor
  · decide +kernel
  · apply Bool.eq_false_iff.mpr
    intro he
    have hn := ((hit_iff _ _ _).mp he).2.2.2
    exact (show argCell (keyArgs savedCallback) ≠
        argCell (("defaults",argCell (defaults.dropLast ++ [("block_version",scalar "single" 2)]))::savedCallback)
        by decide +kernel) (Option.some.inj hn)

def ready (c : Context) (args : Args) : Prop :=
  validateGeometry (rawFields (resolveFields args)) = none ∧ c.correctMask = true ∧
  protectedTemplate c = false ∧ c.handle ∉ c.active ∧ args.any (badEmpty c.probe) = false

theorem ready_decision (c : Context) (args : Args) (hr : ready c args) :
    planDisposition c args =
      if hit c.saved (keyArgs args) (c.digest (argCell (keyArgs args))) then .cachedNoop
      else .redraw (resolution (rawFields (resolveFields args))) := by
  obtain ⟨hg,hm,ht,ha,he⟩ := hr
  rw [redraw_partition c args hg hm]
  simp [ht,ha,he]

theorem redraw_then_recheck (c : Context) (args : Args) (hash : Nat)
    (hr : ready c args) (hk : c.digest (argCell (keyArgs args)) = some hash)
    (miss : hit c.saved (keyArgs args) (some hash) = false)
    (pop : resolution (rawFields (resolveFields args)) = .populated) :
    (finish c args .success hash).2 = some (save c.library hash args) ∧
    planDisposition {c with saved := save c.library hash args} args =
      if c.library then .redraw .populated else .cachedNoop := by
  have hd : planDisposition c args = .redraw .populated := by
    rw [ready_decision _ _ hr,hk,miss,pop]
    rfl
  constructor
  · rw [successful_redraw _ _ _ _ hd (by decide)]
  · rw [ready_decision _ _ (show ready {c with saved := save c.library hash args} args from hr)]
    simp [hk,save_hit_iff,pop]
    cases c.library <;> rfl

theorem changed_snapshot_redraw (c : Context) (args : Args) (hr : ready c args)
    (changed : c.saved.snapshot ≠ some (argCell (keyArgs args))) :
    planDisposition c args = .redraw (resolution (rawFields (resolveFields args))) := by
  rw [ready_decision _ _ hr,collision_miss _ _ _ changed]
  rfl

theorem redraw_graph_contract (c : Context) (args : Args) (hr : ready c args)
    (changed : c.saved.snapshot ≠ some (argCell (keyArgs args)))
    (pop : resolution (rawFields (resolveFields args)) = .populated)
    (frac rate : Int) (p : PeriodInfo) :
    let cfg := sourceConfig (rawFields (resolveFields args)) frac rate
    redrawDrawing c args frac rate p =
      some ((drawingNodes cfg.lanes).map (request cfg p),drawingEdges cfg.lanes) ∧
    0 < cfg.lanes ∧ modulus (channelBits cfg) = cfg.fftLength ∧
    cfg.terminal + 1 = modulus (frameBits cfg) := by
  have hg := source_counter_geometry _ frac rate hr.1
  refine ⟨?_,hg.1,hg.2.2.1,hg.2.2.2.2⟩
  rw [redrawDrawing,changed_snapshot_redraw _ _ hr changed,pop]
  rfl

theorem generated_checkbox (c : Config) (p : PeriodInfo) (i : Nat)
    (h : supportsExplicit p = false) (hd : p.defaultValue = "on" ∨ p.defaultValue = "off") :
    request c p (.lane i .fringeCount) =
      ⟨"Fringe_Theta_Cnt" ++ toString (i+1), "xbsIndex_r4/Counter",
       [("cnt_type","Free Running"),("n_bits",toString c.thetaBits),("bin_pt","0"),
        ("arith_type","Unsigned"),("cnt_by_val","1"),("operation","Up"),
        ("explicit_period","on"),("period","1"),("load_pin","on"),("en","on")]⟩ := by
  simp only [request,(fringe_counter_alignment c i p).1,checkbox_period p h hd]
  rfl


theorem accepted_counter_run (r : RawConfig) (frac rate : Int) (lane : Nat)
    (hg : validateGeometry r = none) (u : Nat → Control.Input) (clock : Nat) :
    let c := sourceConfig r frac rate
    let t := Control.age (Control.syncHistory u) clock
    let state := Control.run (controlConfig c lane) u clock
    state.channel = (lane + t * c.lanes) % c.fftLength ∧
    state.frame = t % (c.fftLength / c.lanes) ∧
    (controlConfig c lane).terminal + 1 = c.fftLength / c.lanes := by
  have hw := (source_counter_geometry r frac rate hg).2.2
  simp only [Control.run_channel, Control.run_frame, Control.channelSpec, Control.frameSpec,
    controlConfig, Control.modulus, ← show ∀ w, modulus w = 2 ^ w from fun _ => rfl,
    hw.1, hw.2.2, hw.2.1]
  trivial

theorem latency_alignment :
    fractionMultLatency = 3 ∧ fringeDelay = 2 ∧ phaseAddLatency = 2 ∧
    lookupLatency = 2 ∧ inputDelay = 7 ∧ complexMultLatency = 2 ∧
    fractionMultLatency = 1 + fringeDelay ∧
    fractionMultLatency + phaseAddLatency + lookupLatency = inputDelay ∧
    inputDelay + complexMultLatency = dataLatency ∧ dataLatency = 9 ∧
    Control.pulseSpan = 2^27 := by decide

/-- invalidate_state acts on a scalar struct containing both fields. A
caller that has already cleared UserData has no saved struct to invalidate. -/
def invalidate (old : Option Saved) : Option Saved :=
  old.map fun s => if s.parameters.isSome && s.state.isSome then {s with state := none} else s

theorem invalidate_contract (s : Saved) (params : String → Option Value) (h : Nat) :
    invalidate none = none ∧
    invalidate (some {s with parameters := none}) = some {s with parameters := none} ∧
    invalidate (some {s with state := none}) = some {s with state := none} ∧
    invalidate (some {s with parameters := some params, state := some h}) =
      some {s with parameters := some params, state := none} := by
  simp [invalidate]

/-- Consume complete preorder values, including every child of a nested cell.
The remainder starts at the next sibling, never at a key inside a value. -/
def splitValues : Nat → Value → Value × Value
  | 0, xs => ([],xs)
  | _+1, [] => ([],[])
  | n+1, tok :: xs =>
    let children := match tok with
      | .array .. => 0
      | .cell _ arity => arity
    let (front,rest) := splitValues (children + n) xs
    (tok :: front, rest)

/-- Read the alternating keys and values in MATLAB linear order. -/
def encodedPairs : Nat → Value → List (Value × Value)
  | 0, _ => []
  | n+1, xs =>
    let (name,ys) := splitValues 1 xs
    let (val,zs) := splitValues 1 ys
    (name,val) :: encodedPairs n zs

def cellField (key : String) (pairs : List (Value × Value)) : Option Value :=
  (pairs.find? fun p => p.1 == chars key).map Prod.snd

/-- Each descent through defaults consumes at least the enclosing cell
token. The token count bounds recursion for every well-formed argument. -/
def lookupDefaults (key : String) : Nat → Value → Option Value
  | depth+1, .cell _ arity :: xs =>
    let pairs := encodedPairs (arity / 2) xs
    match cellField key pairs with
    | some v => some v
    | none => (cellField "defaults" pairs).bind (lookupDefaults key depth)
  | _, _ => none

/-- get_var on the unprefixed varargin passed to munge_block. Absence
represents the NaN sentinel, which matches neither switch label. -/
def getVarRecursive (key : String) (args : Args) : Option Value :=
  match lookupField key args with
  | some v => some v
  | none => (lookupField "defaults" args).bind fun v => lookupDefaults key v.length v

theorem direct_lookup_precedence (key : String) (before after : Args) (v : Value)
    (h : ∀ p ∈ before, p.1 ≠ key) :
    getVarRecursive key (before ++ (key,v) :: after) = some v := by
  have hit : lookupField key (before ++ (key,v) :: after) = some v := by
    induction before with
    | nil => simp [lookupField]
    | cons p ps ih =>
      simp only [List.forall_mem_cons] at h
      simp [lookupField, h.1, ih h.2]
  simp [getVarRecursive, hit]

inductive MaskChange where
  | unlink | clearInitialization | disable | freeze | makeLiteral | removeMask
  deriving DecidableEq

def munge (library : Bool) (args : Args) : List MaskChange :=
  if library then [] else
    let mode := getVarRecursive "munge" args
    if mode = some (chars "dumbdown") then
      [.unlink,.clearInitialization,.disable,.freeze,.makeLiteral]
    else if mode = some (chars "unmask") then [.unlink,.removeMask]
    else [.unlink]

theorem munge_paths (args : Args) :
    munge true args = [] ∧
    munge false (("munge",chars "dumbdown")::args) =
      [.unlink,.clearInitialization,.disable,.freeze,.makeLiteral] ∧
    munge false (("munge",chars "unmask")::args) = [.unlink,.removeMask] ∧
    munge false savedCallback = [.unlink] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem munge_direct_override (before after : Args)
    (h : ∀ p ∈ before, p.1 ≠ "munge") :
    munge false (before ++ ("munge",chars "unmask") :: after) = [.unlink,.removeMask] ∧
    munge false (before ++ ("munge",chars "dumbdown") :: after) =
      [.unlink,.clearInitialization,.disable,.freeze,.makeLiteral] := by
  unfold munge
  rw [direct_lookup_precedence _ _ _ _ h, direct_lookup_precedence _ _ _ _ h]
  exact ⟨rfl,rfl⟩

theorem munge_nested_defaults :
    let fallback := argCell [("munge",chars "unmask")]
    let nested := argCell [("ignored",cell [1,2] [number 2,fallback]),
      ("defaults",fallback), ("other",chars "munge")]
    munge false [("defaults",fallback)] = [.unlink,.removeMask] ∧
    munge false [("other",chars "munge"),("defaults",nested)] = [.unlink,.removeMask] ∧
    munge false [("defaults",argCell [("x",number 0),("y",nested),
      ("munge",chars "unmask"),("munge",chars "dumbdown")])] = [.unlink,.removeMask] ∧
    munge false [("defaults",argCell [("ignored",fallback)])] = [.unlink] ∧
    munge false [("defaults",argCell [("x",number 0)]),("defaults",fallback)] = [.unlink] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem munge_outer_override :
    let fallback := argCell [("munge",chars "unmask")]
    let overrideMode := [("defaults",fallback),("other",number 3),
      ("munge",chars "dumbdown"),("munge",chars "unmask")]
    munge false overrideMode = [.unlink,.clearInitialization,.disable,.freeze,.makeLiteral] ∧
    munge false [("defaults",argCell overrideMode)] =
      [.unlink,.clearInitialization,.disable,.freeze,.makeLiteral] ∧
    munge false [("defaults",fallback),("munge",chars "unknown")] = [.unlink] ∧
    munge true [("defaults",fallback)] = [] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- The decoder partitions the input even when a value contains more cells. -/
theorem splitValues_length (n : Nat) (xs : Value) :
    (splitValues n xs).1.length + (splitValues n xs).2.length = xs.length := by
  induction xs generalizing n with
  | nil => cases n <;> rfl
  | cons tok xs ih =>
    cases n with
    | zero => simp [splitValues]
    | succ n =>
      simp only [splitValues, List.length_cons, Nat.succ_add, ih]

theorem encoded_value_length (n : Nat) (xs : Value) (p : Value × Value)
    (h : p ∈ encodedPairs n xs) : p.2.length ≤ xs.length := by
  induction n generalizing xs with
  | zero => simp [encodedPairs] at h
  | succ n ih =>
    have h₁ := splitValues_length 1 xs
    have h₂ := splitValues_length 1 (splitValues 1 xs).2
    simp only [encodedPairs, List.mem_cons] at h
    rcases h with rfl | h
    · simp only
      omega
    · have := ih _ h
      omega

/-- Extra recursion depth cannot change lookup. Each selected value is a
subsequence of the payload below the current cell header. -/
theorem defaults_depth_sufficient (key : String) (v : Value) (d e : Nat)
    (hd : v.length ≤ d) (he : v.length ≤ e) :
    lookupDefaults key d v = lookupDefaults key e v := by
  induction d generalizing e v with
  | zero =>
    have hv : v = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hd)
    subst v
    cases e <;> rfl
  | succ d ih =>
    cases v with
    | nil => cases e <;> rfl
    | cons tok xs =>
      cases e with
      | zero => simp at he
      | succ e =>
        cases tok with
        | array => rfl
        | cell shape arity =>
          rw [lookupDefaults, lookupDefaults]
          cases cellField key (encodedPairs (arity / 2) xs) with
          | some => rfl
          | none =>
            cases hf : cellField "defaults" (encodedPairs (arity / 2) xs) with
            | none => rfl
            | some child =>
              obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hf
              have small := encoded_value_length _ _ p (List.mem_of_find?_eq_some hp)
              exact ih p.2 e (Nat.le_trans small (Nat.le_of_succ_le_succ hd))
                (Nat.le_trans small (Nat.le_of_succ_le_succ he))

/-- A missing direct key descends into the first defaults pair, regardless of
the number of earlier unrelated pairs or later duplicate defaults. -/
theorem nested_defaults_first (shape : List Nat) (arity : Nat) (xs v : Value)
    (before after : List (Value × Value))
    (pairs : encodedPairs (arity / 2) xs = before ++ (chars "defaults",v) :: after)
    (missing : ∀ p ∈ before ++ (chars "defaults",v) :: after, p.1 ≠ chars "munge")
    (first : ∀ p ∈ before, p.1 ≠ chars "defaults") :
    getVarRecursive "munge" [("defaults",.cell shape arity :: xs)] =
      getVarRecursive "munge" [("defaults",v)] := by
  have small : v.length ≤ xs.length :=
    encoded_value_length (arity / 2) xs (chars "defaults",v) (by rw [pairs]; simp)
  have miss : cellField "munge" (encodedPairs (arity / 2) xs) = none := by
    rw [pairs, cellField, List.find?_eq_none.mpr (by simpa using missing)]
    rfl
  have hit : cellField "defaults" (encodedPairs (arity / 2) xs) = some v := by
    rw [pairs, cellField, List.find?_append, List.find?_eq_none.mpr (by simpa using first)]
    rfl
  change lookupDefaults "munge" (xs.length + 1) (.cell shape arity :: xs) =
    lookupDefaults "munge" v.length v
  rw [lookupDefaults, miss, hit]
  exact defaults_depth_sufficient "munge" v xs.length v.length small (Nat.le_refl _)

/-- One outer argument suffices for any number of nested defaults cells. -/
theorem munge_defaults_depth (n : Nat) :
    munge false [("defaults", Nat.repeat (fun v => argCell [("defaults",v)]) n
      (argCell [("munge",chars "unmask")]))] = [.unlink,.removeMask] := by
  let chain := fun k => Nat.repeat (fun v => argCell [("defaults",v)]) k
    (argCell [("munge",chars "unmask")])
  have wrap (k : Nat) : chain (k+1) = .cell [1,2] 2 :: (chars "defaults" ++ chain k) := by
    simp only [chain, Nat.repeat.eq_2]
    simp [argCell, cell]
  have whole (k : Nat) : splitValues 1 (chain k) = (chain k,[]) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [wrap]
      change (Token.cell [1,2] 2 :: (chars "defaults" ++ (splitValues 1 (chain k)).1),
        (splitValues 1 (chain k)).2) = _
      rw [ih]
  have hit (k : Nat) : getVarRecursive "munge" [("defaults",chain k)] = some (chars "unmask") := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [wrap]
      refine (nested_defaults_first _ _ _ (chain k) [] [] ?_ ?_ ?_).trans ih
      · have key : splitValues 1 (chars "defaults" ++ chain k) =
            (chars "defaults",chain k) := by simp [chars, splitValues]
        change encodedPairs 1 (chars "defaults" ++ chain k) = _
        simp only [encodedPairs, key, whole, List.nil_append]
      · simp only [List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
          forall_const, and_true]
        decide
      · simp
  unfold munge
  rw [hit n]
  rfl

theorem munge_defaults_order :
    let good := argCell [("munge",chars "unmask")]
    let ignored := argCell [("munge",chars "ignore")]
    munge false [("defaults",argCell [("defaults",good),("defaults",ignored)])] =
      [.unlink,.removeMask] ∧
    munge false [("defaults",argCell [("defaults",argCell []),("defaults",good)])] = [.unlink] ∧
    munge false [("defaults",argCell []),("defaults",good)] = [.unlink] ∧
    munge false [("defaults",argCell [("other",ignored),("defaults",good)])] =
      [.unlink,.removeMask] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- The requested sincos child has no hit gate. Its callback saves even
when zero depth caused all ports to be cleaned out. -/
def sincosSave (c : Config) (lib : Bool) (h : Nat) : Saved :=
  ⟨if lib then none else some (number 3), if lib then none else some h,
   if lib then none else some (argCell (sincosKey c)),
   some (fun n => lookupField n (sincosKey c).reverse), true⟩

def runSincos (c : Config) (lib correctMask : Bool) (h : Nat) (old : Saved) :
    List Action × Saved :=
  if !correctMask then ([],old) else
    ([.munge,.invalidate,.deleteLines] ++
     (if c.thetaBits = 0 then [] else [.reuseChildren,.connect]) ++ [.clean,.saveState],
     sincosSave c lib h)

theorem sincos_lifecycle (c : Config) (lib : Bool) (h : Nat) (old : Saved) :
    runSincos c lib false h old = ([],old) ∧
    runSincos c lib true h old =
      (if c.thetaBits = 0 then [.munge,.invalidate,.deleteLines,.clean,.saveState]
       else [.munge,.invalidate,.deleteLines,.reuseChildren,.connect,.clean,.saveState],
       ⟨if lib then none else some (number 3), if lib then none else some h,
        if lib then none else some (argCell (sincosKey c)),
        some (fun n => lookupField n (sincosKey c).reverse), true⟩) := by
  by_cases ht : c.thetaBits = 0 <;> simp [runSincos,ht,sincosSave]


/-- A complete ordered decision table. In particular, the hash comparison
uses exactly the same row of evaluated name/value cells as the snapshot. -/
theorem complete_initializer (c : Context) (args : Args) :
    let key := argCell (("defaults",argCell defaults)::args)
    let r := rawFields (resolveFields args)
    planDisposition c args =
      match validateGeometry r with
      | some e => .invalid e
      | none =>
        if c.correctMask = false then .maskMismatch
        else if c.library = true ∧ (c.path = "casper_library_delays/finedelay_fstop_prog" ∨
            c.path = "casper_library/Delays/finedelay_fstop_prog") then .template
        else if c.handle ∈ c.active then .reentrant
        else if args.any (badEmpty c.probe) then .emptyError
        else if c.saved.version.any (fun v =>
                  decide (v.map untyped = [.array "double" [1,1] [.integer 3]])) ∧
                c.saved.state.isSome ∧ c.saved.state = c.digest key ∧
                c.saved.snapshot = some key then .cachedNoop
        else .redraw (resolution r) := by
  dsimp only
  cases hg : validateGeometry (rawFields (resolveFields args)) with
  | some e => exact validation_first _ _ _ hg
  | none =>
    cases hm : c.correctMask with
    | false => exact mask_precedes_redraw _ _ hg hm
    | true =>
      rw [redraw_partition _ _ hg hm]
      simp only [template_iff, hit_iff, Option.any_eq_true, decide_eq_true_eq, keyArgs]
      rfl

end Casper.Blocks.FineDelayFstopProg
