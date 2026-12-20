import CasperLean.Blocks.AddrBramVaccConfig
import CasperLean.Blocks.AddrBramVaccStructure
import CasperLean.Blocks.AddrBramVaccWidths

/-! The shared initializer up to graph dispatch, then the address graph only.
Inputs are evaluated name/value pairs. Simulink reads are observations, including
fresh reads after the requested writes. Numeric arithmetic uses exact integers. -/

namespace Casper.AddrBramVacc

/-- The numeric constructor denotes a real finite integral scalar with its
original class. Opaque tokens distinguish other typed values (including shape
and nested values) up to same_values. A missing lookup yields NaN. -/
inductive Value where
  | number (cls : String) (value : Int)
  | logical (value : Bool)
  | text (value : String)
  | opaque (token : String)
  | empty (token : String)
  | nan
  deriving DecidableEq

abbrev Args := List (String × Value)

def doubleVal := Value.number "double"

def scalar : Value → Option Int
  | .number _ i => some i
  | .logical b => some (if b then 1 else 0)
  | _ => none

/-- -1 fails all three scalar checks, including the nonnegative binary point. -/
def integerField (v : Value) : Int := (scalar v).getD (-1)

def callback (p : Parameters) : Args :=
  [("vec_len", doubleVal p.vectorLength),
   ("arith_type", .text (if p.arithmetic == .signed then "Signed" else "Unsigned")),
   ("n_bits", doubleVal p.bitWidth), ("bin_pt", doubleVal p.binaryPoint)]

def getVar (args : Args) (name : String) : Value :=
  (args.lookup name).getD .nan

structure Fields where
  len : Value
  arith : Value
  bits : Value
  point : Value
  extras : Args

def readFields (args : Args) : Fields :=
  ⟨getVar args "vec_len", getVar args "arith_type", getVar args "n_bits", getVar args "bin_pt",
    args.filter fun pair => !["vec_len", "n_bits", "bin_pt", "arith_type"].contains pair.1⟩

inductive Graph where
  | address | simple | asyncGraph
  deriving DecidableEq

def identify (names : List String) : Option Graph :=
  if ["delay_bram", "addr", "we"].all names.contains then some .address
  else if ["delay_bram", "valid"].all names.contains then some .simple
  else if ["Dual Port RAM", "valid_in", "sync_out"].all names.contains then some .asyncGraph
  else none

def managed (g : Graph) : List String :=
  ["Constant", "Adder"] ++ match g with
    | .address => ["delay_bram", "pulse_ext", "Counter"]
    | .simple => ["delay_bram", "pulse_ext"]
    | .asyncGraph => ["Dual Port RAM", "Constant1", "spect_cnt2"]

def required (g : Graph) : List String :=
  managed g ++ [match g with
    | .address => "Delay8"
    | .simple => "din"
    | .asyncGraph => "Delay", "Mux"]

inductive Failure where
  | mask | vectorLength | bitWidth | binaryPoint | graph | shortVector
  | depth | terminal | emptyParameter | connect | wiring | numericBinding
  deriving DecidableEq

/-- For binary64, 2^n is finite through n=1023. Its predecessor at unit
distance is representable through n=53. Only the sibling uses an exponent. -/
def lengthGuard (n : Int) (g : Graph) : Option Failure :=
  match g with
  | .asyncGraph =>
    if n ≥ 1024 ∨ n ≤ 2 then some .depth
    else if n > 53 then some .terminal else none
  | other =>
    let overhead : Int := if other = .address then 4 else 2
    if n < overhead + 4 then some .shortVector else none

def preflight (mask : String) (children : List String) (f : Fields) : Except Failure Graph :=
  let n := integerField f.len
  let w := integerField f.bits
  let b := integerField f.point
  if mask ≠ "simple_bram_vacc" then .error .mask
  else if n ≤ 0 then .error .vectorLength
  else if w ≤ 0 ∨ w > 4096 then .error .bitWidth
  else if b < 0 ∨ b > w then .error .binaryPoint
  else match identify children with
    | none => .error .graph
    | some g =>
      if !(required g).all children.contains then .error .graph
      else match lengthGuard n g with
        | some problem => .error problem
        | none => .ok g

def catalogChildren : List String :=
  (sourceNodes.filter (·.system == "system_1")).map (·.name)

def popupTypes (a : Value) : Value × Value :=
  if [.text "Signed", .text "Signed (2's comp)", .text "Signed  (2's comp)"].contains a then
    (.text "Signed (2's comp)", .text "Signed  (2's comp)")
  else (a, a)

structure Bindings where
  len : Bool
  bits : Bool
  point : Bool

def bindings (ws : Args) (f : Fields) : Bindings :=
  let matchesField := fun name val => scalar (getVar ws name) == some (integerField val)
  ⟨matchesField "vec_len" f.len, matchesField "n_bits" f.bits, matchesField "bin_pt" f.point⟩

def stateKey (f : Fields) (m : Bindings) : Args :=
  [("block_version", doubleVal 3), ("vacc_expr_version", doubleVal 4),
   ("vacc_variant", .text "addr_bram_vacc"), ("vec_len", f.len),
   ("n_bits", f.bits), ("bin_pt", f.point), ("arith_type", f.arith),
   ("vec_len_mask_bound", .logical m.len), ("n_bits_mask_bound", .logical m.bits),
   ("bin_pt_mask_bound", .logical m.point)] ++ f.extras

/-- Ordered setfield assignments. Later duplicates overwrite earlier fields.
An absent snapshot includes missing/old/unreadable cache data. -/
structure Saved where
  snapshot : Option (Nat × Nat × Args)
  parameters : Args
  persistent : Bool

def saveState (library : Bool) (hash : Args → Nat) (key : Args) : Saved :=
  ⟨if library then none else some (3, hash key, key), key, true⟩

def sameState (saved : Saved) (hash : Args → Nat) (key : Args) : Bool :=
  decide (saved.snapshot = some (3, hash key, key))

/-- A missing or commented field, or an unresolved expression, reads as none.
Only the masked delay and pulse subsystems also check Evaluate and workspace. -/
structure NumericRead where
  evaluated : Bool
  resolved : Option Value
  workspace : Option Value

def agrees {α : Type} [DecidableEq α] (actual : Option α) (expected : α) : Bool :=
  decide (actual = some expected)

theorem agrees_exact {α : Type} [DecidableEq α] (x : Option α) (v : α) :
    agrees x v = true ↔ x = some v := by unfold agrees; exact decide_eq_true_iff

def bindingOK (r : NumericRead) (i : Int) : Bool :=
  r.evaluated && agrees r.resolved (doubleVal i) &&
    agrees r.workspace (doubleVal i)

abbrev FormatRead := Option (Value × Value × Value)

structure Drawing where
  inputOne : Bool
  inputTwo : Bool
  feedback : Bool
  constant : FormatRead
  adder : FormatRead
  delay : NumericRead
  pulse : NumericRead
  counter : FormatRead

def wired (d : Drawing) := d.inputOne && d.inputTwo && d.feedback

def lengthsOK (d : Drawing) (n : Int) :=
  bindingOK d.delay (n - 4) && bindingOK d.pulse n

def reusable (d : Drawing) (f : Fields) : Bool :=
  let n := integerField f.len
  let w := doubleVal (integerField f.bits)
  let b := doubleVal (integerField f.point)
  let types := popupTypes f.arith
  wired d && agrees d.constant (types.1, w, b) &&
    agrees d.adder (types.2, w, b) && lengthsOK d n &&
    agrees d.counter (.text "Count Limited", doubleVal (n - 1), doubleVal (nextPowerWidth n.toNat))

inductive Command where
  | munge (args : Args)
  | ensureActive (child : String)
  | restore (child field expr : String) (expected : Int)
  | write (child : String) (parameters : Args)
  | connectMissing (src : String) (outPort : Nat) (dst : String) (inPort : Nat)

def redraw (args : Args) (f : Fields) (m : Bindings) : List Command :=
  let n := integerField f.len
  let delay := if m.len then "double(vec_len) - 4" else toString (n - 4)
  let pulse := if m.len then "double(vec_len)" else toString n
  let counterTo := if m.len then "double(vec_len) - 1" else toString (n - 1)
  let counterBits := if m.len then "nextpow2(double(vec_len))" else toString (nextPowerWidth n.toNat)
  let width := if m.bits then "double(n_bits)" else toString (integerField f.bits)
  let point := if m.point then "double(bin_pt)" else toString (integerField f.point)
  let format := fun a => [("arith_type", a), ("n_bits", Value.text width), ("bin_pt", .text point)]
  [.munge args] ++ (managed .address).map Command.ensureActive ++
    [.restore "delay_bram" "DelayLen" delay (n - 4), .restore "pulse_ext" "pulse_len" pulse n,
     .write "delay_bram" [("DelayLen", .text delay)], .write "pulse_ext" [("pulse_len", .text pulse)],
     .write "Counter" [("cnt_type", .text "Count Limited"), ("cnt_to", .text counterTo), ("n_bits", .text counterBits)],
     .write "Constant" (format (popupTypes f.arith).1), .write "Adder" (format (popupTypes f.arith).2),
     .connectMissing "Delay8" 1 "Adder" 1, .connectMissing "Mux" 1 "Adder" 2,
     .connectMissing "Adder" 1 "delay_bram" 1]

/-- For an empty key value, same_state rechecks evaluated, nonempty
dialog text. A resolution error propagates, as does a nonempty result. -/
structure EditRead where
  evaluated : Bool
  nonempty : Bool
  edit : Bool
  resolvedEmpty : Option Bool

def emptyError (r : EditRead) : Bool :=
  r.evaluated && r.nonempty && (!r.edit || !(r.resolvedEmpty == some true))

def emptyFault (observe : String → EditRead) (key : Args) :=
  key.any fun (name, v) => match v with
    | .empty _ => emptyError (observe name)
    | _ => false

/-- The before/after readbacks and the first failing connect_missing call are
external observations. The error exit never records a successful save. -/
structure Context where
  mask : String
  children : List String
  ws : Args
  old : Saved
  hash : Args → Nat
  observe : String → EditRead
  initial : Drawing
  failedEdge : Option (Fin 3)
  final : Drawing
  library : Bool

inductive InitializerOutcome where
  | rejected (reason : Failure)
  | sibling (g : Graph)
  | unchanged
  | failed (attempted : List Command) (reason : Failure)
  | configured (commands : List Command) (saved : Saved)

def repair (c : Context) (args : Args) (f : Fields) (m : Bindings) : InitializerOutcome :=
  let plan := redraw args f m
  match c.failedEdge with
  | some i => .failed (plan.take (14 + i.val)) .connect
  | none =>
    if !wired c.final then .failed plan .wiring
    else if !lengthsOK c.final (integerField f.len) then .failed plan .numericBinding
    else .configured plan (saveState c.library c.hash (stateKey f m))

def addressInit (c : Context) (args : Args) (f : Fields) : InitializerOutcome :=
  let m := bindings c.ws f
  if emptyFault c.observe (stateKey f m) then .rejected .emptyParameter
  else if sameState c.old c.hash (stateKey f m) && reusable c.initial f then .unchanged
  else repair c args f m

def initializeModel (c : Context) (args : Args) : InitializerOutcome :=
  let f := readFields args
  match preflight c.mask c.children f with
  | .error reason => .rejected reason
  | .ok .address => addressInit c args f
  | .ok g => .sibling g

/-! Public contracts. These give the literal argument and write sequences,
a partition by the first failing guard, and necessary and sufficient readbacks. -/

theorem callback_exact (n w b : Int) (a : Arithmetic) :
    callback ⟨n, w, b, a⟩ =
      [("vec_len", .number "double" n),
       ("arith_type", .text (match a with | .signed => "Signed" | .unsigned => "Unsigned")),
       ("n_bits", .number "double" w), ("bin_pt", .number "double" b)] := by cases a <;> rfl

theorem lookup_first (name : String) (v : Value) (xs ys : Args)
    (missing : xs.lookup name = none) :
    getVar (xs ++ (name, v) :: ys) name = v ∧ getVar xs name = .nan := by
  simp [getVar, List.lookup_append, missing]

theorem fields_exact (xs : Args) :
    readFields xs = ⟨(xs.lookup "vec_len").getD .nan, (xs.lookup "arith_type").getD .nan,
      (xs.lookup "n_bits").getD .nan, (xs.lookup "bin_pt").getD .nan,
      xs.filter (fun p => decide (p.1 ≠ "vec_len" ∧ p.1 ≠ "n_bits" ∧
        p.1 ≠ "bin_pt" ∧ p.1 ≠ "arith_type"))⟩ := by
  unfold readFields getVar
  congr 2
  funext p
  simp

theorem scalar_cases (cls s : String) (i : Int) :
    scalar (.logical true) = some 1 ∧ scalar (.logical false) = some 0 ∧
    scalar (.number cls i) = some i ∧ scalar (.text s) = none ∧
    scalar (.opaque s) = none ∧ scalar (.empty s) = none ∧ scalar .nan = none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem empty_error_exact (r : EditRead) :
    emptyError r = true ↔ r.evaluated ∧ r.nonempty ∧
      (r.edit = false ∨ r.resolvedEmpty ≠ some true) := by
  simp [emptyError, and_assoc]

theorem empty_check_exact (observe : String → EditRead) (key : Args) :
    emptyFault observe key = true ↔
      ∃ name token, (name, Value.empty token) ∈ key ∧ emptyError (observe name) = true := by
  rw [emptyFault, List.any_eq_true]
  constructor
  · rintro ⟨⟨name,v⟩, h, he⟩
    cases v <;> simp at he
    exact ⟨_, _, h, he⟩
  · rintro ⟨name, token, h, he⟩
    exact ⟨(name, .empty token), h, he⟩

theorem graph_priority (names : List String) :
    identify names =
      if "delay_bram" ∈ names ∧ "addr" ∈ names ∧ "we" ∈ names then some .address
      else if "delay_bram" ∈ names ∧ "valid" ∈ names then some .simple
      else if "Dual Port RAM" ∈ names ∧ "valid_in" ∈ names ∧ "sync_out" ∈ names then
        some .asyncGraph else none := by
  simp [identify]

theorem required_children :
    required .address = ["Constant", "Adder", "delay_bram", "pulse_ext", "Counter", "Delay8", "Mux"] ∧
    required .simple = ["Constant", "Adder", "delay_bram", "pulse_ext", "din", "Mux"] ∧
    required .asyncGraph =
      ["Constant", "Adder", "Dual Port RAM", "Constant1", "spect_cnt2", "Delay", "Mux"] ∧
    identify catalogChildren = some .address ∧
    (required .address).all catalogChildren.contains = true := by decide

theorem graph_lengths (n : Int) :
    lengthGuard n .address = (if 8 ≤ n then none else some .shortVector) ∧
    lengthGuard n .simple = (if 6 ≤ n then none else some .shortVector) ∧
    lengthGuard n .asyncGraph =
      (if n < 3 ∨ 1023 < n then some .depth else if n ≤ 53 then none else some .terminal) := by
  simp only [lengthGuard]
  refine ⟨?_, ?_, ?_⟩ <;> repeat' first | rfl | contradiction | omega | split

theorem preflight_order (mask : String) (children : List String) (f : Fields) :
    let n := (scalar f.len).getD (-1)
    let w := (scalar f.bits).getD (-1)
    let b := (scalar f.point).getD (-1)
    preflight mask children f =
      if mask = "simple_bram_vacc" then
        if n < 1 then .error .vectorLength
        else if w < 1 ∨ 4096 < w then .error .bitWidth
        else if b < 0 ∨ w < b then .error .binaryPoint
        else match identify children with
          | none => .error .graph
          | some g =>
            if (required g).all children.contains then
              match lengthGuard n g with
              | none => .ok g
              | some e => .error e
            else .error .graph
      else .error .mask := by
  simp only [preflight, integerField, ne_eq,
    show ∀ n : Int, n < 1 ↔ n ≤ 0 by intro n; omega]
  by_cases hm : mask = "simple_bram_vacc"
  · simp only [hm, not_true_eq_false, ↓reduceIte]
    cases identify children with
    | none => rfl
    | some g =>
      dsimp only
      cases (required g).all children.contains <;>
        cases lengthGuard ((scalar f.len).getD (-1)) g <;> rfl
  · simp [hm]

theorem catalog_validation (p : Parameters) :
    preflight "simple_bram_vacc" catalogChildren (readFields (callback p)) =
      if p.vectorLength < 1 then .error .vectorLength
      else if p.bitWidth < 1 ∨ 4096 < p.bitWidth then .error .bitWidth
      else if p.binaryPoint < 0 ∨ p.bitWidth < p.binaryPoint then .error .binaryPoint
      else if p.vectorLength < 8 then .error .shortVector else .ok .address := by
  rw [preflight_order]
  have hn : scalar (readFields (callback p)).len = some p.vectorLength := rfl
  have hw : scalar (readFields (callback p)).bits = some p.bitWidth := rfl
  have hb : scalar (readFields (callback p)).point = some p.binaryPoint := rfl
  simp only [hn, hw, hb, Option.getD_some, ↓reduceIte, required_children.2.2.2.1,
    required_children.2.2.2.2, (graph_lengths _).1]
  by_cases h : 8 ≤ p.vectorLength
  · simp [h, Int.not_lt.mpr h]
  · simp [h, Int.lt_of_not_ge h]

theorem validation_iff_resolved (p : Parameters) :
    preflight "simple_bram_vacc" catalogChildren (readFields (callback p)) = .ok .address ↔
      ∃ c, resolve p = some c := by
  rw [resolve_success_iff, catalog_validation]
  unfold Supported
  repeat' split
  all_goals simp <;> omega

theorem initializer_mask_priority (c : Context) (args : Args)
    (bad : c.mask ≠ "simple_bram_vacc") :
    initializeModel c args = .rejected .mask := by
  simp [initializeModel, preflight, bad]

theorem initializer_dispatch (c : Context) (args : Args) :
    initializeModel c args =
      match preflight c.mask c.children (readFields args) with
      | .error e => .rejected e
      | .ok .simple => .sibling .simple
      | .ok .asyncGraph => .sibling .asyncGraph
      | .ok .address => addressInit c args (readFields args) := by
  simp only [initializeModel]
  cases preflight c.mask c.children (readFields args) with
  | error => rfl
  | ok g => cases g <;> rfl

/-- CASPER-206. Every failed guard aborts before even a perfect cache hit. -/
theorem initializer_rejects_invalid (c : Context) (p : Parameters)
    (hm : c.mask = "simple_bram_vacc") (hc : c.children = catalogChildren) (bad : ¬Supported p) :
    initializeModel c (callback p) = .rejected
      (if p.vectorLength ≤ 0 then .vectorLength
       else if p.bitWidth ≤ 0 ∨ 4096 < p.bitWidth then .bitWidth
       else if p.binaryPoint < 0 ∨ p.binaryPoint > p.bitWidth then .binaryPoint
       else .shortVector) := by
  rw [initializer_dispatch, hm, hc, catalog_validation]
  unfold Supported at bad
  simp only [show ∀ n : Int, n < 1 ↔ n ≤ 0 by intro n; omega]
  by_cases hn : p.vectorLength ≤ 0
  · simp [hn]
  by_cases hw : p.bitWidth ≤ 0 ∨ 4096 < p.bitWidth
  · simp only [hn, hw, ↓reduceIte]
  by_cases hb : p.binaryPoint < 0 ∨ p.bitWidth < p.binaryPoint
  · simp only [hn, hw, hb, ↓reduceIte, gt_iff_lt]
  simp only [hn, hw, hb, ↓reduceIte, gt_iff_lt, show p.vectorLength < 8 by omega]

theorem six_and_seven_rejected (c : Context) (a : Arithmetic)
    (hm : c.mask = "simple_bram_vacc") (hc : c.children = catalogChildren) :
    initializeModel c (callback ⟨6, 32, 0, a⟩) = .rejected .shortVector ∧
    initializeModel c (callback ⟨7, 32, 0, a⟩) = .rejected .shortVector ∧
    ¬ childRejects ⟨7, 32, 0, a⟩ := by
  simp [initializeModel, hm, hc, catalog_validation, childRejects]

theorem initializer_legal (c : Context) (p : Parameters)
    (hm : c.mask = "simple_bram_vacc") (hc : c.children = catalogChildren) (ok : Supported p) :
    initializeModel c (callback p) = addressInit c (callback p) (readFields (callback p)) := by
  rw [initializer_dispatch, hm, hc, (validation_iff_resolved p).mpr ((resolve_success_iff p).mpr ok)]

theorem popup_exact (a : Value) :
    popupTypes a =
      if a = .text "Signed" ∨ a = .text "Signed (2's comp)" ∨ a = .text "Signed  (2's comp)"
      then (.text "Signed (2's comp)", .text "Signed  (2's comp)") else (a, a) := by
  simp [popupTypes]

theorem bindings_exact (ws : Args) (f : Fields) :
    bindings ws f =
      ⟨decide ((ws.lookup "vec_len").bind scalar = some (integerField f.len)),
       decide ((ws.lookup "n_bits").bind scalar = some (integerField f.bits)),
       decide ((ws.lookup "bin_pt").bind scalar = some (integerField f.point))⟩ := by
  unfold bindings getVar
  dsimp only
  have eq (v : Option Value) (i : Int) :
      (scalar (v.getD .nan) == some i) = decide (v.bind scalar = some i) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, beq_iff_eq]
    cases v <;> simp [scalar]
  rw [eq, eq, eq]

theorem key_exact (f : Fields) (m : Bindings) :
    stateKey f m =
     ("block_version", .number "double" 3) :: ("vacc_expr_version", .number "double" 4) ::
     ("vacc_variant", .text "addr_bram_vacc") :: ("vec_len", f.len) ::
     ("n_bits", f.bits) :: ("bin_pt", f.point) :: ("arith_type", f.arith) ::
     ("vec_len_mask_bound", .logical m.len) :: ("n_bits_mask_bound", .logical m.bits) ::
     ("bin_pt_mask_bound", .logical m.point) :: f.extras := rfl

theorem cache_exact (s : Saved) (h : Args → Nat) (key : Args) :
    sameState s h key = true ↔ s.snapshot = some (3, h key, key) := by simp [sameState]

theorem cache_collision_misses (h : Args → Nat) (a b : Args) (diff : a ≠ b) :
    sameState (saveState false h a) h b = false := by simp [sameState, saveState, diff]

theorem save_exact (h : Args → Nat) (key : Args) :
    saveState true h key = ⟨none, key, true⟩ ∧
    saveState false h key = ⟨some (3, h key, key), key, true⟩ ∧
    sameState (saveState false h key) h key = true ∧
    sameState (saveState true h key) h key = false := by simp [saveState, sameState]

/-- All three edges and all five managed parameter checks are mandatory.
Bindings on the two masked children must actually evaluate to doubles. -/
theorem drawing_exact (d : Drawing) (f : Fields) :
    let n := integerField f.len
    let w := Value.number "double" (integerField f.bits)
    let b := Value.number "double" (integerField f.point)
    reusable d f = true ↔
      d.inputOne ∧ d.inputTwo ∧ d.feedback ∧
      d.constant = some ((popupTypes f.arith).1, w, b) ∧
      d.adder = some ((popupTypes f.arith).2, w, b) ∧
      d.delay.evaluated ∧ d.delay.resolved = some (.number "double" (n - 4)) ∧
      d.delay.workspace = some (.number "double" (n - 4)) ∧
      d.pulse.evaluated ∧ d.pulse.resolved = some (.number "double" n) ∧
      d.pulse.workspace = some (.number "double" n) ∧
      d.counter = some (.text "Count Limited", .number "double" (n - 1), .number "double" (sourceCeilLog2 n.toNat)) := by
  simp only [reusable, wired, lengthsOK, bindingOK, doubleVal, nextPowerWidth,
    sourceCeilLog2, Bool.and_eq_true, agrees_exact, and_assoc]

theorem redraw_exact (args : Args) (f : Fields) (m : Bindings) :
    let n := integerField f.len
    let d := if m.len then "double(vec_len) - 4" else toString (n - 4)
    let p := if m.len then "double(vec_len)" else toString n
    let kt := if m.len then "double(vec_len) - 1" else toString (n - 1)
    let kb := if m.len then "nextpow2(double(vec_len))" else toString (sourceCeilLog2 n.toNat)
    let w := if m.bits then "double(n_bits)" else toString (integerField f.bits)
    let b := if m.point then "double(bin_pt)" else toString (integerField f.point)
    redraw args f m =
      [.munge args, .ensureActive "Constant", .ensureActive "Adder", .ensureActive "delay_bram",
       .ensureActive "pulse_ext", .ensureActive "Counter",
       .restore "delay_bram" "DelayLen" d (n - 4), .restore "pulse_ext" "pulse_len" p n,
       .write "delay_bram" [("DelayLen", .text d)], .write "pulse_ext" [("pulse_len", .text p)],
       .write "Counter" [("cnt_type", .text "Count Limited"), ("cnt_to", .text kt), ("n_bits", .text kb)],
       .write "Constant" [("arith_type", (popupTypes f.arith).1), ("n_bits", .text w), ("bin_pt", .text b)],
       .write "Adder" [("arith_type", (popupTypes f.arith).2), ("n_bits", .text w), ("bin_pt", .text b)],
       .connectMissing "Delay8" 1 "Adder" 1, .connectMissing "Mux" 1 "Adder" 2,
       .connectMissing "Adder" 1 "delay_bram" 1] := rfl

theorem repair_exact (c : Context) (args : Args) (f : Fields) (m : Bindings) :
    let plan := redraw args f m
    let key := stateKey f m
    let n := integerField f.len
    let d := c.final
    repair c args f m =
      match c.failedEdge with
      | some i => .failed (plan.take (13 + (i.val + 1))) .connect
      | none =>
        if d.inputOne ∧ d.inputTwo ∧ d.feedback then
          if d.delay.evaluated ∧ d.delay.resolved = some (doubleVal (n - 4)) ∧
              d.delay.workspace = some (doubleVal (n - 4)) ∧ d.pulse.evaluated ∧
              d.pulse.resolved = some (doubleVal n) ∧ d.pulse.workspace = some (doubleVal n)
          then .configured plan ⟨if c.library then none else some (3, c.hash key, key), key, true⟩
          else .failed plan .numericBinding
        else .failed plan .wiring := by
  simp only [repair]
  cases c.failedEdge with
  | some i => dsimp only; rw [show 14 + i.val = 13 + (i.val + 1) by omega]
  | none =>
    simp only [wired, lengthsOK, bindingOK, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Bool.and_eq_true,
      agrees_exact, and_assoc, saveState, ite_not]

theorem address_paths (c : Context) (args : Args) (f : Fields) :
    let m := bindings c.ws f
    let k := stateKey f m
    addressInit c args f =
      if emptyFault c.observe k then .rejected .emptyParameter
      else if c.old.snapshot = some (3, c.hash k, k) ∧ reusable c.initial f then .unchanged
      else repair c args f m := by
  simp [addressInit, cache_exact]

theorem initializer_reuse_iff (c : Context) (args : Args) :
    let f := readFields args
    let key := stateKey f (bindings c.ws f)
    initializeModel c args = .unchanged ↔
      preflight c.mask c.children f = .ok .address ∧ emptyFault c.observe key = false ∧
      c.old.snapshot = some (3, c.hash key, key) ∧ reusable c.initial f := by
  dsimp only
  rw [initializer_dispatch, address_paths]
  cases preflight c.mask c.children (readFields args) with
  | error => simp
  | ok g =>
    cases g with
    | simple | asyncGraph => simp
    | address =>
      have never (f : Fields) (m : Bindings) : repair c args f m ≠ .unchanged := by
        simp only [repair]
        repeat' split
        all_goals simp
      dsimp only
      cases emptyFault c.observe (stateKey (readFields args) (bindings c.ws (readFields args))) with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, true_and]
        split
        · rename_i h; exact iff_of_true rfl h
        · rename_i h; exact iff_of_false (never _ _) h

/-- The ordinary legal mask callback has no empty fields. Every miss,
including a stale drawing with a matching key, reaches the repair sequence. -/
theorem catalog_paths (c : Context) (p : Parameters)
    (hm : c.mask = "simple_bram_vacc") (hc : c.children = catalogChildren) (ok : Supported p) :
    let f := readFields (callback p)
    let m := bindings c.ws f
    let key := stateKey f m
    initializeModel c (callback p) =
      if c.old.snapshot = some (3, c.hash key, key) ∧ reusable c.initial f then .unchanged
      else repair c (callback p) f m := by
  dsimp only
  rw [initializer_legal c p hm hc ok, address_paths]
  have he : emptyFault c.observe (stateKey (readFields (callback p))
      (bindings c.ws (readFields (callback p)))) = false := rfl
  simp only [he, Bool.false_eq_true, ↓reduceIte]

/-- An intact address graph, expressed in terms of the library parameter
values, with child workspaces already refreshed. -/
def catalogDrawing (p : Parameters) : Drawing :=
  let triple := fun name => some (Value.text name, doubleVal p.bitWidth, doubleVal p.binaryPoint)
  let numeric := fun i => NumericRead.mk true (some (doubleVal i)) (some (doubleVal i))
  ⟨true, true, true,
   triple (if p.arithmetic == .signed then "Signed (2's comp)" else "Unsigned"),
   triple (if p.arithmetic == .signed then "Signed  (2's comp)" else "Unsigned"),
   numeric (p.vectorLength - 4), numeric p.vectorLength,
   some (.text "Count Limited", doubleVal (p.vectorLength - 1), doubleVal (sourceCeilLog2 p.vectorLength.toNat))⟩

theorem catalog_drawing_matches (p : Parameters) :
    reusable (catalogDrawing p) (readFields (callback p)) = true := by
  apply (drawing_exact _ _).mpr
  rcases p with ⟨n,w,b,a⟩
  cases a <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- For each supported triple, arbitrary prior drawing and arbitrary parent
workspace, an empty cache leads to a save on successful readback. Installing
that cache with the refreshed drawing suffices for reuse, even with a
noninjective hash function. -/
theorem catalog_redraw_then_hit (c : Context) (p : Parameters) (ok : Supported p) :
    let args := callback p
    let f := readFields args
    let m := bindings c.ws f
    let key := stateKey f m
    let saved : Saved := ⟨some (3, c.hash key, key), key, true⟩
    let cold := { c with
      mask := "simple_bram_vacc", children := catalogChildren,
      old := ⟨none, [], false⟩, failedEdge := none, final := catalogDrawing p, library := false }
    initializeModel cold args = .configured (redraw args f m) saved ∧
    initializeModel { cold with old := saved, initial := catalogDrawing p } args = .unchanged := by
  have hd := catalog_drawing_matches p
  have hlength : lengthsOK (catalogDrawing p) (integerField (readFields (callback p)).len) = true := by
    simp only [reusable, Bool.and_eq_true] at hd
    exact hd.1.2
  intro args f m key saved cold
  constructor
  · have h := catalog_paths cold p rfl rfl ok
    dsimp only [cold] at h
    unfold args cold
    rw [h]
    simp only [reduceCtorEq, false_and, ↓reduceIte, repair, hlength, saveState]
    rfl
  · have h := catalog_paths {cold with old := saved, initial := catalogDrawing p} p rfl rfl ok
    dsimp only [cold, saved, key, m, f, args] at h
    unfold cold saved key m f args
    rw [h]
    simp [hd]

end Casper.AddrBramVacc
