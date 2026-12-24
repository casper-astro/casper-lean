import CasperLean.Blocks.VaccAsyncInitializer

namespace Casper.VaccAsync

def popupTypes (a : Value) : Value × Value :=
  if [.text "Signed", .text "Signed (2's comp)", .text "Signed  (2's comp)"].contains a then
    (.text "Signed (2's comp)", .text "Signed  (2's comp)")
  else (a,a)

theorem popup_spellings (a : Value) :
    popupTypes a = if a = .text "Signed" ∨ a = .text "Signed (2's comp)" ∨
      a = .text "Signed  (2's comp)" then
      (.text "Signed (2's comp)", .text "Signed  (2's comp)") else (a,a) := by
  simp [popupTypes]

abbrev Edge := String × Nat × String × Nat

def adderEdges (v : Variant) : List Edge :=
  [(dataChild v,1,"Adder",1), ("Mux",1,"Adder",2),
   if v = .asyncRam then ("Adder",1,"Dual Port RAM",2) else ("Adder",1,"delay_bram",1)]

theorem adder_routes :
    adderEdges .asyncRam = [("Delay",1,"Adder",1), ("Mux",1,"Adder",2),
      ("Adder",1,"Dual Port RAM",2)] ∧
    adderEdges .simple = [("din",1,"Adder",1), ("Mux",1,"Adder",2),
      ("Adder",1,"delay_bram",1)] ∧
    adderEdges .addr = [("Delay8",1,"Adder",1), ("Mux",1,"Adder",2),
      ("Adder",1,"delay_bram",1)] := ⟨rfl,rfl,rfl⟩

/-- PortConnectivity stores zero-based output indices. Missing Inport or
connectivity entries have no driver. -/
abbrev Driver := String → Nat → Option (String × Nat)

def connected (driver : Driver) (e : Edge) : Bool :=
  driver e.2.2.1 e.2.2.2 == some (e.1, e.2.1 - 1)

def intact (d : Driver) (v : Variant) := (adderEdges v).all (connected d)

theorem wiring_iff (d : Driver) (v : Variant) :
    intact d v = true ↔ d "Adder" 1 = some (dataChild v,0) ∧
      d "Adder" 2 = some ("Mux",0) ∧
      (if v = .asyncRam then d "Dual Port RAM" 2 else d "delay_bram" 1) = some ("Adder",0) := by
  cases v <;> simp [intact, adderEdges, connected]

/-- Each numeric setting records the desired double and the actual dialog
expression. A popup retains the original value unless normalized above. -/
inductive Setting where
  | numeric (value : Int) (expression : String)
  | popup (value : Value)
  deriving DecidableEq

abbrev Update := String × List (String × Setting)

def numberExpr (bound : Bool) (n : Int) (expr : String) : Setting :=
  .numeric n (if bound then expr else toString n)

def formatUpdates (r : RawConfig) (a : Value) (b : Binding) : List Update :=
  let fields := [("n_bits", numberExpr b.bits r.width "double(n_bits)"),
                 ("bin_pt", numberExpr b.point r.binaryPoint "double(bin_pt)")]
  [("Constant", ("arith_type", .popup (popupTypes a).1) :: fields),
   ("Adder", ("arith_type", .popup (popupTypes a).2) :: fields)]

def lengthUpdates (v : Variant) (e : Int) (bound : Bool) : List Update :=
  let width := numberExpr bound e "double(vec_len)"
  if v = .asyncRam then
    let d : Int := 2 ^ e.toNat
    [("Dual Port RAM", [("depth", numberExpr bound d "2^double(vec_len)"),
                        ("write_mode_A", .popup (.text "Read Before Write")),
                        ("write_mode_B", .popup (.text "Read Before Write"))]),
     ("Constant1", [("const", numberExpr bound (d - 1) "2^double(vec_len) - 1"),
                     ("n_bits", width)]),
     ("spect_cnt2", [("n_bits", width)])]
  else
    let overhead : Int := if v = .addr then 4 else 2
    let ring := numberExpr bound (e - overhead) ("double(vec_len) - " ++ toString overhead)
    [("delay_bram", [("DelayLen", ring)]), ("pulse_ext", [("pulse_len", width)])] ++
      if v = .addr then [("Counter", [("n_bits",
        numberExpr bound ((e.toNat - 1).log2 + 1 : Nat) "nextpow2(double(vec_len))")])]
      else []

theorem format_expressions (r : RawConfig) (a : Value) (b : Binding) :
    formatUpdates r a b =
    let w := Setting.numeric r.width (if b.bits then "double(n_bits)" else toString r.width)
    let p := Setting.numeric r.binaryPoint (if b.point then "double(bin_pt)" else toString r.binaryPoint)
    [("Constant",[("arith_type",.popup (popupTypes a).1),("n_bits",w),("bin_pt",p)]),
     ("Adder",[("arith_type",.popup (popupTypes a).2),("n_bits",w),("bin_pt",p)])] := rfl

theorem async_expressions (e : Int) (b : Bool) :
    lengthUpdates .asyncRam e b =
      let d : Int := 2 ^ e.toNat
      let width := Setting.numeric e (if b then "double(vec_len)" else toString e)
      [("Dual Port RAM", [("depth", .numeric d (if b then "2^double(vec_len)" else toString d)),
                          ("write_mode_A", .popup (.text "Read Before Write")),
                          ("write_mode_B", .popup (.text "Read Before Write"))]),
       ("Constant1", [("const", .numeric (d-1)
           (if b then "2^double(vec_len) - 1" else toString (d-1))), ("n_bits",width)]),
       ("spect_cnt2", [("n_bits",width)])] := rfl

theorem ring_expressions (e : Int) (b : Bool) :
    let w := Setting.numeric e (if b then "double(vec_len)" else toString e)
    let n := (e.toNat-1).log2 + 1
    lengthUpdates .simple e b =
      [("delay_bram",[("DelayLen",.numeric (e-2) (if b then "double(vec_len) - 2" else toString (e-2)))]),
       ("pulse_ext",[("pulse_len",w)])] ∧
    lengthUpdates .addr e b =
      [("delay_bram",[("DelayLen",.numeric (e-4) (if b then "double(vec_len) - 4" else toString (e-4)))]),
       ("pulse_ext",[("pulse_len",w)]),
       ("Counter",[("n_bits",.numeric n (if b then "nextpow2(double(vec_len))" else toString (n : Int)))])] :=
  ⟨rfl,rfl⟩

/-- Resolved child observations. A missing field is none. A masked subsystem
field must be evaluated and agree in its own workspace as a double. -/
structure Dialog where
  literal : Value
  resolved : Option Value
  subsystemMaskField : Bool
  evaluated : Bool
  workspace : Option Value

structure Drawing where
  active : String → Bool
  field : String → String → Option Dialog
  driver : Driver

def fieldMatches (f : Dialog) : Setting → Bool
  | .popup s => f.literal == s
  | .numeric n _ =>
    (!f.subsystemMaskField || (f.evaluated && f.workspace == some (dbl n))) &&
      f.resolved == some (dbl n)

theorem child_numeric_iff (f : Dialog) (n : Int) (expr : String) :
    fieldMatches f (.numeric n expr) = true ↔
      (f.subsystemMaskField = false ∨
       (f.evaluated = true ∧ f.workspace = some (.number "double" n))) ∧
      f.resolved = some (.number "double" n) := by
  simp [fieldMatches, dbl]

theorem child_popup_iff (f : Dialog) (s : Value) :
    fieldMatches f (.popup s) = true ↔ f.literal = s := by simp [fieldMatches]

def blockMatches (d : Drawing) (u : Update) : Bool :=
  d.active u.1 && u.2.all (fun p => (d.field u.1 p.1).any (fun f => fieldMatches f p.2))

theorem block_matches_iff (d : Drawing) (u : Update) :
    blockMatches d u = true ↔ d.active u.1 = true ∧
      ∀ p ∈ u.2, ∃ f, d.field u.1 p.1 = some f ∧ fieldMatches f p.2 = true := by
  simp [blockMatches, Option.any_eq_true]

/-- Both collections are ordered. The callback checks format first on a hit,
but writes lengths before format on a miss. -/
structure Plan where
  variant : Variant
  key : Args
  formats : List Update
  lengths : List Update

def plan (v : Variant) (args ws : Args) : Plan :=
  let m := readMask args
  let r := raw m
  let b := bindings ws r
  ⟨v, stateKey v args ws, formatUpdates r m.arith b, lengthUpdates v r.vecLen b.vec⟩

theorem plan_exact (v : Variant) (args ws : Args) :
    let r := raw (readMask args)
    plan v args ws = ⟨v, stateKey v args ws, formatUpdates r (lookupArg args "arith_type")
      (bindings ws r), lengthUpdates v r.vecLen (bindings ws r).vec⟩ := by
  simp only [plan, mask_lookup_order]

def drawingMatches (d : Drawing) (p : Plan) :=
  intact d.driver p.variant && p.formats.all (blockMatches d) && p.lengths.all (blockMatches d)

theorem drawing_matches_iff (d : Drawing) (p : Plan) :
    drawingMatches d p = true ↔ intact d.driver p.variant = true ∧
    (∀ u ∈ p.formats, blockMatches d u = true) ∧ (∀ u ∈ p.lengths, blockMatches d u = true) := by
  simp [drawingMatches, and_assoc]

inductive Repair where
  | enable
  | enableAndDetach
  | refresh
  | skip
  deriving DecidableEq

/-- Each ring helper invocation has exactly one field. -/
def bindingRepair (f : Option Dialog) (linked : Bool) (n : Int) (expr : String) : Repair :=
  match f with
  | none => .skip
  | some field =>
    if !field.subsystemMaskField then .skip
    else if !field.evaluated then if linked then .enableAndDetach else .enable
    else if field.literal == .text expr && field.workspace != some (dbl n) then .refresh
    else .skip

theorem binding_repair_cases (f : Dialog) (linked : Bool) (n : Int) (expr : String) :
    bindingRepair none linked n expr = .skip ∧
    bindingRepair (some f) linked n expr =
      if f.subsystemMaskField then
        if f.evaluated then
          if f.literal = .text expr ∧ f.workspace ≠ some (.number "double" n) then .refresh else .skip
        else if linked then .enableAndDetach else .enable
      else .skip := by
  cases h : f.subsystemMaskField <;> cases g : f.evaluated <;>
    simp [bindingRepair, h, g, dbl]

def refreshExpression (f : Dialog) (expr : String) :=
  if f.literal == .text expr then "(" ++ expr ++ ")" else expr

theorem parenthesized_refresh (f : Dialog) (s : String) :
    refreshExpression f s = (if f.literal = .text s then "(" ++ s ++ ")" else s) := by
  simp [refreshExpression]

end Casper.VaccAsync
