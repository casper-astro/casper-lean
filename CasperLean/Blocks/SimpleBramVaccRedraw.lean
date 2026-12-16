import CasperLean.Blocks.SimpleBramVaccInitializer

/-! Guarded reuse and ordered redraw for the simple variant. The environment
provides the results of Simulink reads and relinking attempts. -/
namespace Casper.SimpleBramVacc

structure Field where
  present : Bool
  resolved : Option Value
  -- none for an unmasked field, some for a numeric subsystem mask field
  mask : Option (Bool × Value)

def fieldMatches (f : Field) (n : Int) : Bool :=
  f.present && decide (f.resolved = some (doubleValue n)) &&
  match f.mask with
  | none => true
  | some (evaluated, ws) => evaluated && decide (ws = doubleValue n)

theorem field_contract (f : Field) (n : Int) :
    fieldMatches f n = true ↔ f.present = true ∧ f.resolved = some (.number .double n) ∧
      (f.mask = none ∨ f.mask = some (true, .number .double n)) := by
  cases hm : f.mask with
  | none => simp [fieldMatches, hm]; intro _; rfl
  | some p => cases p; simp [fieldMatches, hm, and_assoc]; intro _; rfl

structure Diagram where
  active : String → Bool
  popup : String → Option Value
  field : String → String → Field
  -- None for absent ports or connectivity. SrcPort is zero-based.
  source : String → Nat → Option (String × Int)

abbrev Wire := String × String × Nat

def edges : List Wire :=
  [("din","Adder",1), ("Mux","Adder",2), ("Adder","delay_bram",1)]

def intact (g : Diagram) : Bool :=
  edges.all fun e => decide (g.source e.2.1 e.2.2 = some (e.1,0))

theorem wiring_contract (g : Diagram) :
    edges = [("din","Adder",1), ("Mux","Adder",2), ("Adder","delay_bram",1)] ∧
    (intact g = true ↔ g.source "Adder" 1 = some ("din",0) ∧
      g.source "Adder" 2 = some ("Mux",0) ∧ g.source "delay_bram" 1 = some ("Adder",0)) := by
  simp [edges, intact]

def formatMatches (g : Diagram) (block : String) (a : Value) (d : Dimensions) : Bool :=
  g.active block && decide (g.popup block = some a) &&
    fieldMatches (g.field block "n_bits") d.width && fieldMatches (g.field block "bin_pt") d.point

def lengthsMatch (g : Diagram) (d : Dimensions) : Bool :=
  g.active "delay_bram" && fieldMatches (g.field "delay_bram" "DelayLen") (d.length - 2) &&
  g.active "pulse_ext" && fieldMatches (g.field "pulse_ext" "pulse_len") d.length

def reusable (g : Diagram) (d : Dimensions) (a : Value) (hit : Bool) : Bool :=
  hit && intact g && formatMatches g "Constant" (typePair a).1 d &&
    formatMatches g "Adder" (typePair a).2 d && lengthsMatch g d

theorem format_contract (g : Diagram) (block : String) (a : Value) (d : Dimensions) :
    formatMatches g block a d = true ↔ g.active block ∧ g.popup block = some a ∧
      fieldMatches (g.field block "n_bits") d.width ∧ fieldMatches (g.field block "bin_pt") d.point := by
  simp [formatMatches, and_assoc]

theorem reuse_contract (g : Diagram) (d : Dimensions) (a : Value) (hit : Bool) :
    reusable g d a hit = true ↔ hit ∧ intact g ∧
      formatMatches g "Constant" (typePair a).1 d ∧ formatMatches g "Adder" (typePair a).2 d ∧
      g.active "delay_bram" ∧ fieldMatches (g.field "delay_bram" "DelayLen") (d.length - 2) ∧
      g.active "pulse_ext" ∧ fieldMatches (g.field "pulse_ext" "pulse_len") d.length := by
  simp [reusable, lengthsMatch, and_assoc]

structure BindingStatus where
  present : Bool
  evaluated : Bool
  linked : Bool
  dialog : String
  workspace : Value

inductive Action where
  | deactivate | dumbdown | unmask
  | uncomment (child : String)
  | unlink (child : String)
  | evaluate (block field : String)
  | write (block field expr : String)
  | format (block : String) (a : Value) (width point : String)
  | connect (edge : Wire)
  | save (key : Args)
  | persist
  deriving DecidableEq

/-- Each restore call in this initializer addresses one mask parameter. -/
def restore (s : BindingStatus) (block field expr : String) (n : Int) : List Action :=
  if !s.present then [] else
  let enable := if s.evaluated then [] else
    (if s.linked then [Action.unlink block] else []) ++ [.evaluate block field]
  let same := s.dialog == expr
  let refresh := !s.evaluated || (same && decide (s.workspace ≠ doubleValue n))
  enable ++ (if refresh then [.write block field (if same then "(" ++ expr ++ ")" else expr)] else [])

theorem restore_contract (s : BindingStatus) (block field expr : String) (n : Int) :
    restore s block field expr n =
      if s.present then
        if s.evaluated then
          if s.dialog = expr ∧ s.workspace ≠ .number .double n
          then [.write block field ("(" ++ expr ++ ")")] else []
        else (if s.linked then [Action.unlink block] else []) ++
          [.evaluate block field, .write block field
            (if s.dialog = expr then "(" ++ expr ++ ")" else expr)]
      else [] := by
  cases s with
  | mk p e l x w =>
    cases p <;> cases e <;> by_cases h : x = expr <;>
      simp [restore, h, List.append_assoc] <;> rfl

def munge (lib : Bool) (v : Value) : List Action :=
  if lib then [] else [.deactivate] ++
    if v = .text "dumbdown" then [.dumbdown] else if v = .text "unmask" then [.unmask] else []

theorem munge_contract (v : Value) :
    munge true v = [] ∧ munge false v =
      if v = .text "unmask" then [.deactivate, .unmask]
      else if v = .text "dumbdown" then [.deactivate, .dumbdown] else [.deactivate] := by
  by_cases h : v = .text "unmask" <;> by_cases k : v = .text "dumbdown" <;> simp_all [munge]

structure Site where
  library : Bool
  before : Diagram
  delay : BindingStatus
  pulse : BindingStatus
  after : Diagram
  old : Cache
  hashcell : Args → Nat
  edit : String → Edit
  workspace : Args

def rewriteActions (site : Site) (xs : Args) (d : Dimensions) (p : Bindings) : List Action :=
  let delay := if p.length then "double(vec_len) - 2" else toString (d.length - 2)
  let pulse := if p.length then "double(vec_len)" else toString d.length
  let width := if p.width then "double(n_bits)" else toString d.width
  let point := if p.point then "double(bin_pt)" else toString d.point
  let a := typePair (getValue "arith_type" xs)
  munge site.library (getValue "munge" xs) ++
    ((managed .simple).filter (fun b => !site.before.active b)).map Action.uncomment ++
    restore site.delay "delay_bram" "DelayLen" delay (d.length - 2) ++
    restore site.pulse "pulse_ext" "pulse_len" pulse d.length ++
    [.write "delay_bram" "DelayLen" delay, .write "pulse_ext" "pulse_len" pulse,
     .format "Constant" a.1 width point, .format "Adder" a.2 width point]

theorem rewrite_contract (site : Site) (xs : Args) (d : Dimensions) (p : Bindings) :
    let dl := if p.length then "double(vec_len) - 2" else toString (d.length - 2)
    let pl := if p.length then "double(vec_len)" else toString d.length
    let w := if p.width then "double(n_bits)" else toString d.width
    let b := if p.point then "double(bin_pt)" else toString d.point
    let a := typePair (getValue "arith_type" xs)
    rewriteActions site xs d p =
      munge site.library (getValue "munge" xs) ++
      (["Constant","Adder","delay_bram","pulse_ext"].filter
        (fun n => !site.before.active n)).map Action.uncomment ++
      restore site.delay "delay_bram" "DelayLen" dl (d.length - 2) ++
      restore site.pulse "pulse_ext" "pulse_len" pl d.length ++
      [.write "delay_bram" "DelayLen" dl, .write "pulse_ext" "pulse_len" pl,
       .format "Constant" a.1 w b, .format "Adder" a.2 w b] := rfl

/-- Observations of connect_missing, including recovery of a dangling
output stub. A failure with existing fanout is never retried. -/
inductive LinkResult where
  | added | noLine | fanout | dangling (retryOK : Bool)

structure Connection where
  inputStub : Bool
  attempt : LinkResult

inductive Repair where
  | removeInput | add | removeOutput
  deriving DecidableEq

def connect (matchesPort : Bool) (c : Connection) : List Repair × Bool :=
  if matchesPort then ([],true) else
  let steps := (if c.inputStub then [Repair.removeInput] else []) ++ [.add]
  match c.attempt with
  | .added => (steps,true)
  | .dangling ok => (steps ++ [.removeOutput, .add],ok)
  | _ => (steps,false)

theorem connection_contract (b : Bool) (a : LinkResult) :
    let steps := if b then [Repair.removeInput, .add] else [.add]
    connect true ⟨b,a⟩ = ([],true) ∧
    connect false ⟨b,a⟩ = match a with
      | .added => (steps,true)
      | .noLine | .fanout => (steps,false)
      | .dangling ok => (steps ++ [.removeOutput,.add],ok) := by
  cases b <;> cases a <;> exact ⟨rfl,rfl⟩

abbrev Attempts := Wire → Bool × Connection

def connections (attempt : Attempts) : List Wire → List Action × Bool
  | [] => ([],true)
  | e :: es =>
    let c := attempt e
    if (connect c.1 c.2).2 then
      let tail := connections attempt es
      (.connect e :: tail.1, tail.2)
    else ([.connect e], false)

theorem connections_contract (a : Attempts) (e : Wire) (es : List Wire) :
    connections a [] = ([],true) ∧
    connections a (e::es) =
      if (connect (a e).1 (a e).2).2 = false then ([.connect e],false)
      else (.connect e :: (connections a es).1, (connections a es).2) := by
  refine ⟨rfl, ?_⟩
  rw [connections]
  cases (connect (a e).1 (a e).2).2 <;> rfl

inductive Outcome where
  | failed (why : Failure)
  | delegated (v : Variant)
  | reused
  | rebuilt (data : Cache) (params : String → Option Value)

abbrev Trace := List Action × Outcome

def finish (site : Site) (key : Args) (d : Dimensions) (ok : Bool) : Trace :=
  if !ok || !intact site.after then ([], .failed .graph)
  else if !lengthsMatch site.after d then ([], .failed .numericBinding)
  else ([.save key,.persist], .rebuilt (savedCache site.library key site.hashcell) (parameters key))

theorem finish_contract (site : Site) (key : Args) (d : Dimensions) (ok : Bool) :
    finish site key d ok =
      if ok ∧ intact site.after then
        if site.after.active "delay_bram" ∧
           fieldMatches (site.after.field "delay_bram" "DelayLen") (d.length - 2) ∧
           site.after.active "pulse_ext" ∧ fieldMatches (site.after.field "pulse_ext" "pulse_len") d.length
        then ([.save key,.persist], .rebuilt (savedCache site.library key site.hashcell) (parameters key))
        else ([], .failed .numericBinding)
      else ([], .failed .graph) := by
  simp only [← Bool.and_eq_true, ← Bool.and_assoc]
  change finish site key d ok = if ok && intact site.after then
    (if lengthsMatch site.after d then _ else _) else _
  unfold finish
  rw [← Bool.not_and]
  cases ok && intact site.after <;> cases lengthsMatch site.after d <;> rfl

def draw (site : Site) (a : Attempts) (xs : Args) (d : Dimensions) : Trace :=
  let p := bindings site.workspace d
  let key := stateKey xs p
  match checkEmpties site.edit key with
  | some err => ([], .failed err)
  | none =>
    if reusable site.before d (getValue "arith_type" xs) (sameState site.old key site.hashcell)
    then ([], .reused)
    else
      let links := connections a edges
      let result := finish site key d links.2
      (rewriteActions site xs d p ++ links.1 ++ result.1, result.2)

theorem draw_contract (site : Site) (a : Attempts) (xs : Args) (d : Dimensions) :
    let key := stateKey xs (bindings site.workspace d)
    draw site a xs d =
      match checkEmpties site.edit key with
      | some e => ([], .failed e)
      | none =>
        if sameState site.old key site.hashcell ∧ intact site.before ∧
          formatMatches site.before "Constant" (typePair (getValue "arith_type" xs)).1 d ∧
          formatMatches site.before "Adder" (typePair (getValue "arith_type" xs)).2 d ∧
          lengthsMatch site.before d then ([], .reused)
        else
          let links := connections a [("din","Adder",1),("Mux","Adder",2),("Adder","delay_bram",1)]
          let result := finish site key d links.2
          (rewriteActions site xs d (bindings site.workspace d) ++ links.1 ++ result.1, result.2) := by
  simp only [draw, reusable, Bool.and_eq_true, and_assoc, edges]

def initializeBlock (mask : String) (xs : Args) (h : Children) (site : Site) (a : Attempts) : Trace :=
  match validate mask xs with
  | .error e => ([], .failed e)
  | .ok d =>
    match graphGuard h d.length with
    | .error e => ([], .failed e)
    | .ok .simple => draw site a xs d
    | .ok v => ([], .delegated v)

theorem initialization_contract (mask : String) (xs : Args) (h : Children) (site : Site)
    (a : Attempts) :
    (∀ e, validate mask xs = .error e → initializeBlock mask xs h site a = ([],.failed e)) ∧
    (∀ d, validate mask xs = .ok d →
      (∀ e, graphGuard h d.length = .error e → initializeBlock mask xs h site a = ([],.failed e)) ∧
      (graphGuard h d.length = .ok .addr → initializeBlock mask xs h site a = ([],.delegated .addr)) ∧
      (graphGuard h d.length = .ok .async → initializeBlock mask xs h site a = ([],.delegated .async)) ∧
      (graphGuard h d.length = .ok .simple → initializeBlock mask xs h site a = draw site a xs d)) := by
  constructor
  · intro e he
    simp [initializeBlock, he]
  · intro d hd
    simp only [initializeBlock, hd]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e he; rw [he]
    all_goals intro he; rw [he]

/-- All immediate children of SID 999 in XML order, including the ports
that are not queried by graphGuard. -/
def stockChildNames : List String :=
  ["new_acc","din","Adder","Constant","Mux","delay_bram","pulse_ext","dout","valid"]

def stockChildren (s : String) : Bool := stockChildNames.contains s

theorem stock_child_inventory :
    stockChildNames = ["new_acc", "din", "Adder", "Constant", "Mux",
      "delay_bram", "pulse_ext", "dout", "valid"] := rfl

theorem stock_children_iff :
    stockChildNames.length = 9 ∧ stockChildNames.Nodup ∧
    ∀ s, stockChildren s = true ↔
      s = "new_acc" ∨ s = "din" ∨ s = "Adder" ∨ s = "Constant" ∨ s = "Mux" ∨
      s = "delay_bram" ∨ s = "pulse_ext" ∨ s = "dout" ∨ s = "valid" := by
  refine ⟨rfl, by decide, ?_⟩
  intro s
  simp [stockChildren, stock_child_inventory]

def rawArgs (r : RawConfig) : Args :=
  callback (doubleValue r.vecLen)
    (.text (match r.arithmetic with | .signed => "Signed" | .unsigned => "Unsigned"))
    (doubleValue r.nBits) (doubleValue r.binPt)

def asFailure : ResolutionError → Failure
  | .vecLen => .vecLen
  | .nBits => .nBits
  | .binPt => .binPt
  | .vaccVectorLength => .vectorLength

/-- All stock integer inputs, arbitrary cache, wiring and simulated callback
results. Every rejection is effect-free and precedes the reuse decision. -/
theorem stock_initialization (r : RawConfig) (site : Site) (a : Attempts) :
    initializeBlock "simple_bram_vacc" (rawArgs r) stockChildren site a =
      match resolve r with
      | .error e => ([], .failed (asFailure e))
      | .ok c => draw site a (rawArgs r) ⟨c.length, c.width, c.binaryPoint⟩ := by
  have hv : validate "simple_bram_vacc" (rawArgs r) =
      if r.vecLen ≤ 0 then .error .vecLen
      else if r.nBits ≤ 0 ∨ 4096 < r.nBits then .error .nBits
      else if r.binPt < 0 ∨ r.nBits < r.binPt then .error .binPt
      else .ok ⟨r.vecLen,r.nBits,r.binPt⟩ := by
    unfold validate
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    change (if r.vecLen ≤ 0 then Except.error Failure.vecLen else _) = _
    split <;> rfl
  have hg : graphGuard stockChildren r.vecLen =
      if r.vecLen < 6 then .error .vectorLength else .ok .simple := by rfl
  rw [initializeBlock, hv]
  unfold resolve
  by_cases hl : r.vecLen ≤ 0
  · simp only [hl, ↓reduceIte]; rfl
  by_cases hw : r.nBits ≤ 0 ∨ 4096 < r.nBits
  · simp only [hl, hw, ↓reduceIte, ↓reduceDIte]; rfl
  by_cases hb : r.binPt < 0 ∨ r.nBits < r.binPt
  · simp only [hl, hw, hb, ↓reduceIte, ↓reduceDIte]; rfl
  simp only [hl, hw, hb, ↓reduceIte, ↓reduceDIte, hg]
  by_cases hs : r.vecLen < 6
  · simp only [hs, ↓reduceIte, ↓reduceDIte]; rfl
  simp only [hs, ↓reduceIte, ↓reduceDIte, Config.length,
    show (((r.vecLen - 4).toNat + 4 : Nat) : Int) = r.vecLen by omega,
    show (r.nBits.toNat : Int) = r.nBits by omega]

theorem stock_adapter (r : RawConfig) :
    rawArgs r = [("vec_len",.number .double r.vecLen),
      ("arith_type",if r.arithmetic = .signed then .text "Signed" else .text "Unsigned"),
      ("n_bits",.number .double r.nBits), ("bin_pt",.number .double r.binPt)] ∧
    asFailure .vecLen = .vecLen ∧ asFailure .nBits = .nBits ∧
    asFailure .binPt = .binPt ∧ asFailure .vaccVectorLength = .vectorLength ∧
    variant stockChildren = some .simple := by
  cases r with
  | mk l w b a => cases a <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem stock_five_stops (w b : Int) (mode : ArithmeticMode) (site : Site) (a : Attempts)
    (hw : 1 ≤ w ∧ w ≤ 4096) (hb : 0 ≤ b ∧ b ≤ w) :
    initializeBlock "simple_bram_vacc" (rawArgs ⟨5,w,b,mode⟩) stockChildren site a =
      ([], .failed .vectorLength) := by
  rw [stock_initialization, length_five_rejected w b mode hw hb]
  rfl

/-- Exact no-edit return on any admitted stock invocation. The right side
uses the observed cache fields and each required child check separately. -/
theorem stock_reuse_iff (c : Config) (site : Site) (a : Attempts) :
    let xs := rawArgs c.raw
    let d : Dimensions := ⟨c.length, c.width, c.binaryPoint⟩
    let key := stateKey xs (bindings site.workspace d)
    let g := site.before
    let popup := typePair (getValue "arith_type" xs)
    initializeBlock "simple_bram_vacc" xs stockChildren site a = ([],.reused) ↔
      checkEmpties site.edit key = none ∧
      (scalar site.old.version = some 3 ∨ site.old.version = .text (String.singleton (Char.ofNat 3))) ∧
      site.old.hash = some (site.hashcell key) ∧ site.old.row = some key ∧
      intact g ∧ formatMatches g "Constant" popup.1 d ∧ formatMatches g "Adder" popup.2 d ∧
      g.active "delay_bram" ∧ fieldMatches (g.field "delay_bram" "DelayLen") (d.length - 2) ∧
      g.active "pulse_ext" ∧ fieldMatches (g.field "pulse_ext" "pulse_len") d.length := by
  dsimp only
  rw [stock_initialization, resolve_roundtrip]
  have hn (k : Args) (d : Dimensions) (ok : Bool) : (finish site k d ok).2 ≠ .reused := by
    unfold finish
    split
    · simp
    split <;> simp
  simp only [draw]
  split
  · rename_i he
    simp [he]
  · rename_i he
    simp only [he, eq_self, true_and]
    split
    · rename_i h
      simpa only [eq_self, true_iff, reuse_contract, cache_contract, and_assoc] using h
    · rename_i h
      simp only [Prod.mk.injEq, hn, and_false, false_iff]
      simpa only [reuse_contract, cache_contract, and_assoc] using h

/-- Exercise the entire callback with the current hash and typed snapshot.
The version char(3) permits a no-edit return exactly on intact drawings.
Changing only that code unit to 4 always prevents the return. -/
theorem stock_char_version_reuse (c : Config) (site : Site) (a : Attempts) :
    let xs := rawArgs c.raw
    let d : Dimensions := ⟨c.length, c.width, c.binaryPoint⟩
    let key := stateKey xs (bindings site.workspace d)
    let withVersion := fun n => initializeBlock "simple_bram_vacc" xs stockChildren
      { site with old := ⟨.text (String.singleton (Char.ofNat n)), some (site.hashcell key), some key⟩ } a
    let popup := typePair (getValue "arith_type" xs)
    (withVersion 3 = ([], .reused) ↔ intact site.before ∧
      formatMatches site.before "Constant" popup.1 d ∧
      formatMatches site.before "Adder" popup.2 d ∧ lengthsMatch site.before d) ∧
    withVersion 4 ≠ ([], .reused) := by
  have checked (r : RawConfig) (p : Bindings) :
      checkEmpties site.edit (stateKey (rawArgs r) p) = none := by
    cases r with
    | mk l w b mode => cases mode <;> rfl
  dsimp only
  simp [stock_reuse_iff, checked, scalar, lengthsMatch, and_assoc]

end Casper.SimpleBramVacc
