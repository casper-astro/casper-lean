import CasperLean.Blocks.VaccAsyncDrawing
import CasperLean.Blocks.VaccAsyncCache
import CasperLean.Blocks.VaccAsyncContract

namespace Casper.VaccAsync

/-- Results of Simulink port lookups and edit operations at an edge.
A failed first add is retried only for an entirely dangling output. -/
structure PortEdit where
  portsExist : Bool
  stub : Bool
  firstAdd : Bool
  danglingOutput : Bool
  retryAdd : Bool

inductive Action where
  | detach
  | dumbdown
  | unmask
  | uncomment (name : String)
  | restore (name field : String) (mode : Repair) (expr : String)
  | set (update : Update)
  | dropInput (edge : Edge)
  | add (edge : Edge)
  | dropOutput (edge : Edge)
  deriving DecidableEq

def munge (lib : Bool) (args : Args) : List Action :=
  if lib then [] else
  match getVar args "munge" with
  | some (.text "dumbdown") => [.detach,.dumbdown]
  | some (.text "unmask") => [.detach,.unmask]
  | _ => [.detach]

theorem munge_cases (args : Args) :
    munge true args = [] ∧
    munge false args = .detach :: (match getVar args "munge" with
      | some (.text "dumbdown") => [.dumbdown]
      | some (.text "unmask") => [.unmask]
      | _ => []) := by
  simp only [munge, Bool.false_eq_true, ite_false, ite_true]
  split <;> exact ⟨trivial,rfl⟩

def connect (e : Edge) (already : Bool) (obs : PortEdit) : List Action × Bool :=
  if already then ([], true)
  else if !obs.portsExist then ([], false)
  else
    let first := (if obs.stub then [Action.dropInput e] else []) ++ [.add e]
    if obs.firstAdd then (first, true)
    else if obs.danglingOutput then (first ++ [.dropOutput e, .add e], obs.retryAdd)
    else (first, false)

theorem connect_cases (e : Edge) (ok : Bool) (o : PortEdit) :
    connect e ok o =
      let start := if o.stub then [Action.dropInput e, .add e] else [.add e]
      if ok then ([], true)
      else if o.portsExist then
        if o.firstAdd then (start,true)
        else if o.danglingOutput then (start ++ [.dropOutput e,.add e], o.retryAdd)
        else (start,false)
      else ([],false) := by
  cases ok <;> cases h : o.portsExist <;> cases g : o.stub <;> simp [connect, h, g]

def connectAll (d : Driver) (ops : Edge → PortEdit) : List Edge → List Action × Bool
  | [] => ([], true)
  | e :: es =>
    let a := connect e (connected d e) (ops e)
    if a.2 then
      let tail := connectAll d ops es
      (a.1 ++ tail.1, tail.2)
    else (a.1, false)

theorem connect_in_order (d : Driver) (ops : Edge → PortEdit) (e : Edge) (es : List Edge) :
    connectAll d ops [] = ([],true) ∧
    connectAll d ops (e :: es) =
      let a := connect e (connected d e) (ops e)
      if a.2 then (a.1 ++ (connectAll d ops es).1, (connectAll d ops es).2)
      else (a.1,false) := ⟨rfl,rfl⟩

structure Context where
  mask : String
  names : List String
  ws : Args
  edits : String → Edit
  hash : HashCell
  cache : Option Cache
  library : Bool
  before : Drawing
  linked : String → Bool
  ports : Edge → PortEdit
  after : Drawing

def restore (ctx : Context) (u : Update) : List Action :=
  match u.2 with
  | [(key,.numeric n expr)] =>
    match ctx.before.field u.1 key with
    | none => []
    | some f =>
      let mode := bindingRepair (some f) (ctx.linked u.1) n expr
      if mode = .skip then [] else [.restore u.1 key mode (refreshExpression f expr)]
  | _ => []

theorem restore_singleton (ctx : Context) (child field : String) (n : Int) (expr : String) :
    restore ctx (child, [(field,.numeric n expr)]) =
    match ctx.before.field child field with
    | none => []
    | some f =>
      let mode := bindingRepair (some f) (ctx.linked child) n expr
      if mode = .skip then [] else [.restore child field mode (refreshExpression f expr)] := by
  simp [restore]

def adjustments (ctx : Context) (args : Args) (p : Plan) : List Action :=
  munge ctx.library args ++
  ((managed p.variant).filter (fun k => !ctx.before.active k)).map .uncomment ++
  (if p.variant = .asyncRam then [] else (p.lengths.take 2).flatMap (restore ctx)) ++
  p.lengths.map .set ++ p.formats.map .set

theorem adjustment_order (ctx : Context) (args : Args) (p : Plan) :
    adjustments ctx args p =
      munge ctx.library args ++
      ((managed p.variant).filter (fun k => !ctx.before.active k)).map Action.uncomment ++
      (if p.variant = .asyncRam then [] else (p.lengths.take 2).flatMap (restore ctx)) ++
      (p.lengths ++ p.formats).map .set := by simp [adjustments, List.append_assoc]

inductive Outcome where
  | failure (err : Failure) (effects : List Action)
  | reused (v : Variant)
  | written (v : Variant) (effects : List Action) (data : Saved)

def redraw (ctx : Context) (args : Args) (p : Plan) : Outcome :=
  if ctx.library = false ∧ getVar args "munge" = none then .failure .invalidDefaults [.detach]
  else
  let wiring := connectAll ctx.before.driver ctx.ports (adderEdges p.variant)
  let effects := adjustments ctx args p ++ wiring.1
  if !wiring.2 || !intact ctx.after.driver p.variant then .failure .graph effects
  else if p.variant != .asyncRam && !(p.lengths.take 2).all (blockMatches ctx.after) then
    .failure .numericBinding effects
  else .written p.variant effects (saveState ctx.hash ctx.library p.key)

theorem redraw_postconditions (ctx : Context) (args : Args) (p : Plan) :
    redraw ctx args p =
      if ctx.library = false ∧ getVar args "munge" = none then .failure .invalidDefaults [.detach]
      else
      let w := connectAll ctx.before.driver ctx.ports (adderEdges p.variant)
      let trace := adjustments ctx args p ++ w.1
      if w.2 = true ∧ intact ctx.after.driver p.variant = true then
        if p.variant = .asyncRam ∨ (∀ u ∈ p.lengths.take 2, blockMatches ctx.after u = true) then
          .written p.variant trace (saveState ctx.hash ctx.library p.key)
        else .failure .numericBinding trace
      else .failure .graph trace := by
  simp only [redraw, List.all_eq_true.symm]
  generalize connectAll _ _ _ = w
  cases h : w.2 <;> cases g : intact ctx.after.driver p.variant <;>
    cases k : (p.lengths.take 2).all (blockMatches ctx.after) <;>
    by_cases v : p.variant = .asyncRam <;> simp_all

def runPlan (ctx : Context) (args : Args) (p : Plan) : Outcome :=
  match checkEmpty ctx.edits p.key with
  | some err => .failure err []
  | none =>
    if sameState ctx.hash ctx.cache p.key && drawingMatches ctx.before p then .reused p.variant
    else redraw ctx args p

def initializationPlan (ctx : Context) (args : Args) : Outcome :=
  match preflight ctx.mask ctx.names (raw (readMask args)) with
  | .error err => .failure err []
  | .ok v => runPlan ctx args (plan v args ctx.ws)

theorem validation_before_cache (ctx : Context) (a : Args) (err : Failure)
    (h : preflight ctx.mask ctx.names (raw (readMask a)) = .error err) :
    initializationPlan ctx a = .failure err [] := by simp [initializationPlan, h]

theorem mask_mismatch_stops (ctx : Context) (a : Args) (h : ctx.mask ≠ "simple_bram_vacc") :
    initializationPlan ctx a = .failure .maskType [] := by simp [initializationPlan, preflight, h]

theorem invalid_mask_aborts (ctx : Context) (a : Args) (e : ResolutionError)
    (mask : ctx.mask = "simple_bram_vacc") (bad : numericFault (raw (readMask a)) = some e) :
    initializationPlan ctx a = .failure (.validation e) [] := by
  simp [initializationPlan, preflight, mask, bad]

theorem invalid_depth_aborts (ctx : Context) (a : Args) (e : ResolutionError)
    (mask : ctx.mask = "simple_bram_vacc") (names : detect ctx.names = some .asyncRam)
    (children : (required .asyncRam).all ctx.names.contains = true)
    (ok : numericFault (raw (readMask a)) = none)
    (bad : depthFault (raw (readMask a)).vecLen = some e) :
    initializationPlan ctx a = .failure (.validation e) [] := by
  simp [initializationPlan, preflight, mask, ok, names, children, graphGuard, bad]

theorem accepted_plan (ctx : Context) (a : Args) (v : Variant)
    (h : preflight ctx.mask ctx.names (raw (readMask a)) = .ok v) :
    initializationPlan ctx a = runPlan ctx a (plan v a ctx.ws) := by
  simp [initializationPlan, h]

theorem cache_decision (ctx : Context) (a : Args) (p : Plan) :
    runPlan ctx a p =
    match checkEmpty ctx.edits p.key with
    | some err => .failure err []
    | none =>
      if sameState ctx.hash ctx.cache p.key = true ∧ intact ctx.before.driver p.variant = true ∧
        (∀ u ∈ p.formats, blockMatches ctx.before u = true) ∧
        (∀ u ∈ p.lengths, blockMatches ctx.before u = true) then .reused p.variant
      else redraw ctx a p := by
  cases h : checkEmpty ctx.edits p.key <;> simp only [runPlan, h, Bool.and_eq_true, drawing_matches_iff]

theorem reuse_iff (ctx : Context) (a : Args) (p : Plan) :
    runPlan ctx a p = .reused p.variant ↔
      checkEmpty ctx.edits p.key = none ∧ sameState ctx.hash ctx.cache p.key = true ∧
      drawingMatches ctx.before p = true := by
  have red : redraw ctx a p ≠ .reused p.variant := by
    unfold redraw
    dsimp only
    repeat' first | split | exact fun h => by cases h
  cases h : checkEmpty ctx.edits p.key <;> cases hs : sameState ctx.hash ctx.cache p.key <;>
    cases hd : drawingMatches ctx.before p <;> simp [runPlan, h, hs, hd, red]

/-- The asynchronous graph accepts exactly the resolved image before any
cache or drawing operation. The same successful configuration drives the
public circuit contract for every stream. -/
theorem async_contract (r : RawConfig) (i : Nat → Input) :
    preflight "simple_bram_vacc" libraryNames r = .ok .asyncRam ↔
      ∃ c, resolve r = .ok c ∧ 8 ≤ depth c ∧ FullContract c i := by
  rw [async_preflight_iff, ← resolvable_iff]
  constructor
  · rintro ⟨c, h⟩
    exact ⟨c,h,(legal_depth_bounds r c h).1,complete_contract c i⟩
  · rintro ⟨c,h,_⟩
    exact ⟨c,h⟩

theorem epoch_growth_bound (input : Nat → ControlInput) (s t : Nat) (h : s ≤ t) :
    epochCount input t + s ≤ epochCount input s + t := by
  induction t with
  | zero => have hz : s = 0 := by omega
            subst s; omega
  | succ t ih =>
    by_cases hit : s = t+1
    · subst s; omega
    have prev := ih (by omega)
    rw [epoch_count_succ]
    repeat' first | omega | split

/-- Equal counter readings with a strictly advancing epoch count are a
natural revisit. Even allowing stalls the second read follows the first
commit. A qualified restart need not advance the epoch count. -/
theorem natural_wrap_after_commit (r : RawConfig) (c : Config) (h : resolve r = .ok c)
    (input : Nat → ControlInput) (e f : Nat) (order : e < f)
    (advance : epochCount input (e+1) < epochCount input (f+1))
    (same : (controlRun c input (e+1)).counter = (controlRun c input (f+1)).counter) :
    e + depth c ≤ f ∧ e + 6 < f + 1 := by
  rw [counter_event_specification, counter_event_specification] at same
  have d1 := Nat.dvd_sub_mod (n := depth c) (epochCount input (e+1))
  have d2 := Nat.dvd_sub_mod (n := depth c) (epochCount input (f+1))
  rw [← same] at d2
  have bound := Nat.mod_le (epochCount input (e+1)) (depth c)
  have diff := Nat.dvd_sub d2 d1
  have gap := Nat.le_of_dvd (by omega) diff
  have large := (legal_depth_bounds r c h).1
  have rate := epoch_growth_bound input (e+1) (f+1) (by omega)
  omega

theorem callback_parameters (e w b : Int) (a : ArithmeticMode) :
    raw (readMask (callback (dbl e) (if a = .signed then .text "Signed" else .text "Unsigned")
      (dbl w) (dbl b))) = ⟨e,w,b,a⟩ := by cases a <;> rfl

theorem legal_callback_runs (ctx : Context) (a : Args)
    (mask : ctx.mask = "simple_bram_vacc") (names : ctx.names = libraryNames)
    (valid : ∃ c, resolve (raw (readMask a)) = .ok c) :
    initializationPlan ctx a = runPlan ctx a (plan .asyncRam a ctx.ws) := by
  apply accepted_plan
  rw [mask, names, async_preflight_iff, ← resolvable_iff]
  exact valid

theorem short_callback_aborts (ctx : Context) (a : Args)
    (mask : ctx.mask = "simple_bram_vacc") (names : ctx.names = libraryNames)
    (valid : numericFault (raw (readMask a)) = none)
    (short : (raw (readMask a)).vecLen ≤ 2) :
    initializationPlan ctx a = .failure (.validation .depthRange) [] := by
  apply invalid_depth_aborts ctx a _ mask
  · rw [names]; exact library_graph.1
  · rw [names]; exact library_graph.2
  · exact valid
  · simp [depthFault, short]

theorem resolved_drawing (a ws : Args) (c : Config) (h : resolve (raw (readMask a)) = .ok c) :
    let p := plan .asyncRam a ws
    let b := bindings ws (raw (readMask a))
    p.lengths =
     [("Dual Port RAM",[("depth",numberExpr b.vec (depth c) "2^double(vec_len)"),
                        ("write_mode_A", .popup (.text "Read Before Write")),
                        ("write_mode_B", .popup (.text "Read Before Write"))]),
      ("Constant1",[("const",numberExpr b.vec ((depth c : Int)-1) "2^double(vec_len) - 1"),
        ("n_bits",numberExpr b.vec c.exponent "double(vec_len)")]),
      ("spect_cnt2",[("n_bits",numberExpr b.vec c.exponent "double(vec_len)")])] ∧
    p.formats = formatUpdates ⟨c.exponent,c.width,c.binaryPoint,c.arithmetic⟩
      (lookupArg a "arith_type") b := by
  obtain ⟨_,_,_,_,_,_,he,hw,hp,_⟩ := resolved_parameters _ _ h
  simp only [mask_lookup_order] at he hw hp
  dsimp only [plan, lengthUpdates, depth, formatUpdates]
  simp only [mask_lookup_order]
  simp only [← he, ← hw, ← hp, Int.toNat_natCast, Int.natCast_pow, ite_true]
  exact ⟨rfl,trivial⟩

theorem resolution_depth_error (r : RawConfig) (err : ResolutionError)
    (numeric : numericFault r = none) (bad : depthFault r.vecLen = some err) :
    resolve r = .error err := by simp [resolve, numeric, bad]

theorem managed_order :
    managed .asyncRam = ["Constant","Adder","Dual Port RAM","Constant1","spect_cnt2"] ∧
    managed .addr = ["Constant","Adder","delay_bram","pulse_ext","Counter"] ∧
    managed .simple = ["Constant","Adder","delay_bram","pulse_ext"] := ⟨rfl,rfl,rfl⟩

/-- An independent observation of a conforming default drawing. -/
def defaultDrawing : Drawing where
  active := fun _ => true
  field := fun child field =>
    let value := match child, field with
      | "Constant","arith_type" => Value.text "Signed (2's comp)"
      | "Adder","arith_type" => Value.text "Signed  (2's comp)"
      | "Constant","n_bits" | "Adder","n_bits" => dbl 64
      | "Constant","bin_pt" | "Adder","bin_pt" => dbl 32
      | "Dual Port RAM","depth" => dbl 256
      | "Dual Port RAM","write_mode_A" | "Dual Port RAM","write_mode_B" => .text "Read Before Write"
      | "Constant1","const" => dbl 255
      | "Constant1","n_bits" | "spect_cnt2","n_bits" => dbl 8
      | _,_ => .nan
    some ⟨value, some value, false, false, none⟩
  driver := fun child port => match child, port with
    | "Adder",1 => some ("Delay",0)
    | "Adder",2 => some ("Mux",0)
    | "Dual Port RAM",2 => some ("Adder",0)
    | _,_ => none

def defaultContext (cache : Option Cache) : Context where
  mask := "simple_bram_vacc"
  names := libraryNames
  ws := defaultCallback
  edits := fun _ => ⟨"",false,false,none⟩
  hash := fun _ => 17
  cache := cache
  library := false
  before := defaultDrawing
  linked := fun _ => true
  ports := fun _ => ⟨true,false,true,false,false⟩
  after := defaultDrawing

def defaultKey := stateKey .asyncRam defaultCallback defaultCallback

/-- Observable prefix of a redraw, including rethrown failures. -/
def effectsOf : Outcome → List Action
  | .written _ trace _ | .failure _ trace => trace
  | .reused _ => []

theorem nested_munge_regression :
    let a := defaultCallback ++ [("defaults", defaultsCell [("munge", .text "unmask")])]
    raw (readMask a) = libraryDefaults ∧
    preflight "simple_bram_vacc" libraryNames (raw (readMask a)) = .ok .asyncRam ∧
    munge false a = [.detach, .unmask] ∧
    (effectsOf (initializationPlan (defaultContext none) a)).take 2 = [.detach, .unmask] ∧
    (effectsOf (initializationPlan (defaultContext none)
      (a ++ [("munge", .text "dumbdown")]))).take 2 = [.detach, .dumbdown] ∧
    munge false (("munge", .nan) :: a) = [.detach] := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem recursive_defaults_regression :
    let d := defaultsCell [("munge", .text "unmask"), ("vec_len", dbl 4)]
    let a := [("defaults", defaultsCell [("defaults", d)]), ("defaults", defaultsCell [])]
    getVar a "vec_len" = some (dbl 4) ∧ (readMask a).vec = .nan ∧
    munge false a = [.detach, .unmask] ∧
    munge false (("defaults", defaultsCell []) :: a) = [.detach] ∧
    munge false (("munge", .text "dumbdown") :: ("munge", .text "unmask") :: a) =
      [.detach, .dumbdown] := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem invalid_defaults_regression :
    let a := defaultCallback ++ [("defaults", dbl 1)]
    initializationPlan (defaultContext none) a = .failure .invalidDefaults [.detach] ∧
    munge true a = [] ∧
    munge false (a ++ [("munge", .text "unmask")]) = [.detach, .unmask] := ⟨rfl,rfl,rfl⟩

theorem default_first_draw :
    initializationPlan (defaultContext none) defaultCallback =
      .written .asyncRam
        [.detach,
         .set ("Dual Port RAM",[("depth",.numeric 256 "2^double(vec_len)"),
            ("write_mode_A", .popup (.text "Read Before Write")),
            ("write_mode_B", .popup (.text "Read Before Write"))]),
         .set ("Constant1",[("const",.numeric 255 "2^double(vec_len) - 1"),
           ("n_bits",.numeric 8 "double(vec_len)")]),
         .set ("spect_cnt2",[("n_bits",.numeric 8 "double(vec_len)")]),
         .set ("Constant",[("arith_type",.popup (.text "Signed (2's comp)")),
           ("n_bits",.numeric 64 "double(n_bits)"),("bin_pt",.numeric 32 "double(bin_pt)")]),
         .set ("Adder",[("arith_type",.popup (.text "Signed  (2's comp)")),
           ("n_bits",.numeric 64 "double(n_bits)"),("bin_pt",.numeric 32 "double(bin_pt)")])]
        (saveState (fun _ => 17) false defaultKey) := rfl

theorem default_reuse :
    initializationPlan (defaultContext (some ⟨.number "uint8" 3, some 17, some defaultKey⟩))
      defaultCallback = .reused .asyncRam := rfl

/-- A matching version-3 snapshot cannot hide a stale or absent mode on either port. -/
theorem async_reuse_requires_rbw (ctx : Context) (a : Args)
    (hit : runPlan ctx a (plan .asyncRam a ctx.ws) = .reused .asyncRam)
    (key : String) (hk : key = "write_mode_A" ∨ key = "write_mode_B") :
    ∃ f, ctx.before.field "Dual Port RAM" key = some f ∧ f.literal = .text "Read Before Write" := by
  have hd := ((reuse_iff ctx a _).mp hit).2.2
  have hl := ((drawing_matches_iff _ _).mp hd).2.2
  simp only [plan, async_expressions, List.forall_mem_cons] at hl
  have hm := ((block_matches_iff _ _).mp hl.1).2
  obtain ⟨f, hf, hv⟩ := hm (key, .popup (.text "Read Before Write")) (by
    rcases hk with rfl | rfl <;> simp)
  exact ⟨f, hf, (child_popup_iff _ _).mp hv⟩

theorem class_change_rebuilds :
    let args := callback (.number "uint8" 8) (.text "Signed") (dbl 64) (dbl 32)
    let ctx := defaultContext (some ⟨dbl 3, some 17, some defaultKey⟩)
    initializationPlan ctx args = redraw ctx args (plan .asyncRam args defaultCallback) := rfl

theorem async_repair_failure :
    let d := { defaultDrawing with driver := fun _ _ => none }
    let ctx := { defaultContext (some ⟨dbl 3, some 17, some defaultKey⟩) with
      before := d, ports := fun _ => ⟨true,true,false,false,false⟩ }
    initializationPlan ctx defaultCallback = .failure .graph
      (adjustments ctx defaultCallback (plan .asyncRam defaultCallback defaultCallback) ++
        [.dropInput ("Delay",1,"Adder",1),.add ("Delay",1,"Adder",1)]) := rfl

end Casper.VaccAsync
