import Std

/-! Resolved parameter classification for the exact pinned `casper_library_pfbs/tap`.
Raw values remain signed integers. The only source numeric branch is in the delay_bram initializer and its helpers;
all other domain exclusions are explicitly unresolved primitive/type obligations. -/

namespace CasperLean.Tap

structure RawConfig where
  dinWidth : Int
  coeffBusWidth : Int
  tapsWidth : Int
  dataWidth : Int
  coeffWidth : Int
  coeffFracWidth : Int
  multLatency : Int
  delay : Int
  bramLatency : Int
  useHDL : Bool
  useEmbedded : Bool
  deriving DecidableEq, Repr

inductive Diagnostic where
  | depth
  | nonnegativeLatency
  | positiveLatency
  | shortRing (message : String)
  deriving DecidableEq, Repr

inductive DrawDecision where
  | bypass
  | sourceError (reason : Diagnostic)
  | draw
  deriving DecidableEq, Repr

def flintmax : Int := 2^53

def addressCount (d b : Int) : Int :=
  if b < 1 ∨ d - b < 2 then 0 else d - b

/-- The first latency guard is in delay_bram_address_count. Zero skips both. -/
def drawDecision (d b : Int) : DrawDecision :=
  if d < 0 ∨ d > flintmax then .sourceError .depth
  else if d = 0 then .bypass
  else if b < 0 then .sourceError .nonnegativeLatency
  else if b ≤ 0 ∨ b > flintmax then .sourceError .positiveLatency
  else if addressCount d b = 0 then
    .sourceError (.shortRing ("delay_bram_init: delay value (" ++ toString d ++
      ") must exceed BRAM latency (" ++ toString b ++ ") by at least two clocks."))
  else .draw

theorem draw_bypass_iff (d b : Int) : drawDecision d b = .bypass ↔ d = 0 := by
  unfold drawDecision flintmax
  (repeat' split) <;> simp_all <;> omega

theorem draw_success_iff (d b : Int) :
    drawDecision d b = .draw ↔ 1 ≤ b ∧ b + 2 ≤ d ∧ d ≤ 9007199254740992 := by
  unfold drawDecision addressCount flintmax
  (repeat' split) <;> simp_all <;> omega

theorem short_ring_diagnostic (d b : Int) (hd : 0 < d) (hd' : d ≤ 9007199254740992)
    (hb : 0 < b) (hb' : b ≤ 9007199254740992) (short : d ≤ b + 1) :
    drawDecision d b = .sourceError (.shortRing ("delay_bram_init: delay value (" ++
      toString d ++ ") must exceed BRAM latency (" ++ toString b ++ ") by at least two clocks.")) := by
  unfold drawDecision addressCount flintmax
  (repeat' split) <;> first | rfl | omega

theorem validation_order (b : Int) :
    drawDecision (-1) b = .sourceError .depth ∧
    drawDecision 9007199254740993 b = .sourceError .depth ∧
    drawDecision 0 b = .bypass ∧
    drawDecision 1 (-1) = .sourceError .nonnegativeLatency ∧
    drawDecision 1 0 = .sourceError .positiveLatency ∧
    drawDecision 1 9007199254740993 = .sourceError .positiveLatency ∧
    drawDecision 9007199254740992 9007199254740990 = .draw ∧
    addressCount 3 1 = 2 ∧ addressCount 4 0 = 0 ∧ addressCount 4 3 = 0 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def RawConfig.Primitives (r : RawConfig) : Prop :=
  0 < r.dataWidth ∧ r.dataWidth ≤ r.dinWidth ∧
  0 < r.coeffWidth ∧ r.coeffWidth < r.coeffBusWidth ∧ 0 < r.tapsWidth ∧
  0 ≤ r.coeffFracWidth ∧ r.coeffFracWidth ≤ r.coeffWidth ∧ 0 ≤ r.multLatency

def RawConfig.Operational (r : RawConfig) : Prop :=
  r.Primitives ∧ (r.delay = 0 ∨
    (1 ≤ r.bramLatency ∧ r.bramLatency + 2 ≤ r.delay ∧ r.delay ≤ 9007199254740992))

instance (r : RawConfig) : Decidable r.Operational := by
  unfold RawConfig.Operational RawConfig.Primitives
  infer_instance

structure Config where
  raw : RawConfig
  legal : raw.Operational
  deriving DecidableEq

inductive Resolution where
  | sourceError (reason : Diagnostic)
  | unresolvedPrimitiveDomain
  | ready (config : Config)

def resolve (r : RawConfig) : Resolution :=
  match drawDecision r.delay r.bramLatency with
  | .sourceError reason => .sourceError reason
  | _ => if h : r.Operational then .ready ⟨r, h⟩ else .unresolvedPrimitiveDomain

theorem draw_error_iff (d b : Int) :
    (∃ reason, drawDecision d b = .sourceError reason) ↔
    d ≠ 0 ∧ (d < 0 ∨ d > 9007199254740992 ∨ b < 1 ∨ d ≤ b+1) := by
  have a := draw_bypass_iff d b
  have p := draw_success_iff d b
  cases he : drawDecision d b <;> rw [he] at a p <;> simp_all <;> omega

theorem source_error_priority (r : RawConfig) (reason : Diagnostic)
    (h : drawDecision r.delay r.bramLatency = .sourceError reason) :
    resolve r = .sourceError reason := by simp [resolve, h]

theorem resolve_ready (c : Config) : resolve c.raw = .ready c := by
  have h := c.legal
  rcases h.2 with hz | hp
  · simp [resolve, (draw_bypass_iff _ _).mpr hz, h]
  · simp [resolve, (draw_success_iff _ _).mpr hp, h]

theorem ready_iff (r : RawConfig) : (∃ c, resolve r = .ready c) ↔ r.Operational := by
  constructor
  · rintro ⟨c,h⟩
    by_cases hn : r.Operational
    · exact hn
    cases hd : drawDecision r.delay r.bramLatency <;> simp [resolve, hd, hn] at h
  · intro h
    exact ⟨⟨r,h⟩, resolve_ready ⟨r,h⟩⟩

theorem resolution_partition (r : RawConfig) :
    (∃ reason, drawDecision r.delay r.bramLatency = .sourceError reason ∧
      resolve r = .sourceError reason) ∨
    (¬r.Primitives ∧ resolve r = .unresolvedPrimitiveDomain) ∨
    (∃ c, c.raw = r ∧ resolve r = .ready c ∧
      (r.delay = 0 ∨ (1 ≤ r.bramLatency ∧ r.bramLatency + 2 ≤ r.delay ∧
         r.delay ≤ 9007199254740992))) := by
  by_cases h : r.Operational
  · exact Or.inr (Or.inr ⟨⟨r,h⟩, rfl, resolve_ready ⟨r,h⟩, h.2⟩)
  cases hd : drawDecision r.delay r.bramLatency with
  | sourceError e => exact Or.inl ⟨e,rfl,source_error_priority r e hd⟩
  | bypass => exact Or.inr (Or.inl ⟨fun p => h ⟨p,Or.inl ((draw_bypass_iff _ _).mp hd)⟩,
      by simp [resolve,hd,h]⟩)
  | draw => exact Or.inr (Or.inl ⟨fun p => h ⟨p,Or.inr ((draw_success_iff _ _).mp hd)⟩,
      by simp [resolve,hd,h]⟩)

namespace Config

def dinWidth (c : Config) : Nat := c.raw.dinWidth.toNat
def coeffBusWidth (c : Config) : Nat := c.raw.coeffBusWidth.toNat
def tapsWidth (c : Config) : Nat := c.raw.tapsWidth.toNat
def dataWidth (c : Config) : Nat := c.raw.dataWidth.toNat
def coeffWidth (c : Config) : Nat := c.raw.coeffWidth.toNat
def coeffFracWidth (c : Config) : Nat := c.raw.coeffFracWidth.toNat
def multLatency (c : Config) : Nat := c.raw.multLatency.toNat
def delay (c : Config) : Nat := c.raw.delay.toNat
def bramLatency (c : Config) : Nat := c.raw.bramLatency.toNat
def capacity (c : Config) : Nat := c.delay - c.bramLatency
def productWidth (c : Config) : Nat := c.dataWidth + c.coeffWidth
def productBinPt (c : Config) : Nat := c.dataWidth - 1 + c.coeffFracWidth
def coeffOutWidth (c : Config) : Nat := c.coeffBusWidth - c.coeffWidth
def tapsOutWidth (c : Config) : Nat := (c.productWidth + c.productWidth) + c.tapsWidth

theorem dimensions (c : Config) :
    0 < c.dataWidth ∧ c.dataWidth ≤ c.dinWidth ∧ 0 < c.coeffWidth ∧
    c.coeffWidth < c.coeffBusWidth ∧ 0 < c.tapsWidth ∧
    c.coeffFracWidth ≤ c.coeffWidth := by
  have h := c.legal
  unfold RawConfig.Operational RawConfig.Primitives at h
  unfold dataWidth dinWidth coeffWidth coeffBusWidth tapsWidth coeffFracWidth
  omega

theorem active_geometry (c : Config) (hd : 0 < c.delay) :
    1 ≤ c.bramLatency ∧ c.bramLatency + 2 ≤ c.delay ∧ c.delay ≤ 9007199254740992 := by
  have h := c.legal.2
  unfold bramLatency delay at *
  omega

theorem capacity_ge_two (c : Config) (hd : 0 < c.delay) : 2 ≤ c.capacity := by
  have h := c.active_geometry hd
  unfold capacity
  omega

theorem capacity_add_latency (c : Config) (hd : 0 < c.delay) : c.capacity + c.bramLatency = c.delay := by
  have h := c.active_geometry hd
  unfold capacity
  omega

theorem widths_positive (c : Config) :
    0 < c.dinWidth ∧ 0 < c.coeffOutWidth ∧ 0 < c.productWidth ∧ 0 < c.tapsOutWidth := by
  have h := c.dimensions
  unfold coeffOutWidth productWidth tapsOutWidth
  omega

theorem product_scale (c : Config) :
    (c.productBinPt : Int) = c.raw.dataWidth - 1 + c.raw.coeffFracWidth := by
  have h := c.legal
  unfold RawConfig.Operational RawConfig.Primitives at h
  unfold productBinPt dataWidth coeffFracWidth
  omega

def withImplementation (c : Config) (hdl embedded : Bool) : Config :=
  ⟨{ c.raw with useHDL := hdl, useEmbedded := embedded }, c.legal⟩

theorem implementation_preserves_domain (c : Config) (h e : Bool) :
    (c.withImplementation h e).raw.Operational := (c.withImplementation h e).legal

end Config

/-- Physical port widths here are explicit example choices, not library mask defaults. -/
def defaultExampleRaw : RawConfig := ⟨16, 24, 40, 8, 12, 3, 2, 4, 1, false, true⟩
def defaultExample : Config := ⟨defaultExampleRaw, by decide⟩

theorem default_resolves : resolve defaultExampleRaw = .ready defaultExample := resolve_ready defaultExample

theorem default_fields :
    defaultExampleRaw = ⟨16, 24, 40, 8, 12, 3, 2, 4, 1, false, true⟩ := rfl

def standardConfig (d k inputExtra coeffTailPred tapsPred mult bramPred capacityPred frac : Nat)
    (hf : frac ≤ k + 1) (bound : bramPred + capacityPred + 3 ≤ 9007199254740992)
    (hdl embedded : Bool) : Config :=
  { raw := ⟨d+1+inputExtra, k+1+(coeffTailPred+1), tapsPred+1,
      d+1, k+1, frac, mult, bramPred+capacityPred+3, bramPred+1, hdl, embedded⟩
    legal := by unfold RawConfig.Operational RawConfig.Primitives; dsimp; omega }

theorem parameterized_resolves (d k w r t m b n f : Nat) (hf : f ≤ k+1)
    (bound : b+n+3 ≤ 9007199254740992) (h e : Bool) :
    resolve (standardConfig d k w r t m b n f hf bound h e).raw =
      .ready (standardConfig d k w r t m b n f hf bound h e) := resolve_ready _

def bypassConfig (r : RawConfig) (hz : r.delay = 0) (hp : r.Primitives) : Config :=
  ⟨r, hp, Or.inl hz⟩

theorem zero_before_negative_bram (b : Int) :
    ∃ c, resolve { defaultExampleRaw with delay := 0, bramLatency := b } = .ready c :=
  (ready_iff _).mpr ⟨by unfold RawConfig.Primitives defaultExampleRaw; dsimp; decide, Or.inl rfl⟩

theorem too_short_source_error :
    resolve { defaultExampleRaw with delay := 2 } = .sourceError (.shortRing
      "delay_bram_init: delay value (2) must exceed BRAM latency (1) by at least two clocks.") := by rfl

theorem negative_mult_is_unresolved :
    resolve { defaultExampleRaw with multLatency := -1 } = .unresolvedPrimitiveDomain := by rfl

theorem no_coefficient_tail_is_unresolved :
    resolve { defaultExampleRaw with coeffBusWidth := 12 } = .unresolvedPrimitiveDomain := by rfl

theorem negative_delay_source_error :
    resolve { defaultExampleRaw with delay := -1 } = .sourceError .depth := by rfl

namespace Mask

/-- Canonical real integer and NaN arrays with MATLAB size vectors. A cell's
payload is a cons spine in column-major order. Class strings include logical
and char. A NaN has one representation, as required by typed isequaln. -/
inductive Value where
  | array (cls : String) (shape : List Nat) (items : List (Option Int))
  | cell (shape : List Nat) (items : Value)
  | cons (head tail : Value)
  | nil
  deriving DecidableEq, Repr

def scalar (k : String) (x : Int) : Value := .array k [1,1] [some x]
def num (x : Int) : Value := scalar "double" x
def nan : Value := .array "double" [1,1] [none]
def chars (s : String) : Value :=
  .array "char" (if s.isEmpty then [0,0] else [1,s.length])
    (s.toList.map fun c => some (Int.ofNat c.toNat))

def row (xs : List Value) : Value := .cell [1,xs.length] (xs.foldr Value.cons .nil)

def eraseClasses : Value → Value
  | .array _ shape xs => .array "" shape xs
  | .cell shape xs => .cell shape (eraseClasses xs)
  | .cons x xs => .cons (eraseClasses x) (eraseClasses xs)
  | .nil => .nil

def hasNaN : Value → Bool
  | .array _ _ xs => xs.contains none
  | .cell _ xs => hasNaN xs
  | .cons x xs => hasNaN x || hasNaN xs
  | .nil => false

def isequaln (a b : Value) : Bool := decide (eraseClasses a = eraseClasses b)
def isequal (a b : Value) : Bool := isequaln a b && !hasNaN a

/-- Recursive class and size checks strengthen isequaln to structural equality. -/
def sameValues (a b : Value) : Bool := decide (a = b)

theorem typed_equality (a b : Value) :
    sameValues a b = true ↔ a = b := by simp [sameValues]

theorem char_units (s : String) :
    chars s = .array "char" (if s.isEmpty then [0,0] else [1,s.length])
      (s.toList.map fun c => some (Int.ofNat c.toNat)) := rfl

theorem equality_boundaries :
    isequal (chars "A") (num 65) = true ∧
    isequal (chars "Ā") (num 256) = true ∧ isequal (chars "a") (chars "A") = false ∧
    isequal (scalar "uint8" 3) (num 3) = true ∧
    isequal (row [num 0]) (num 0) = false ∧
    isequal (.array "double" [2,1] [some 3,some 4]) (.array "double" [1,2] [some 3,some 4]) = false ∧
    isequal (row [nan]) (row [nan]) = false ∧
    isequaln (row [nan]) (row [nan]) = true ∧ sameValues (row [nan]) (row [nan]) = true ∧
    isequaln (row [num 0]) (row [scalar "logical" 0]) = true ∧
    sameValues (row [num 0]) (row [scalar "logical" 0]) = false ∧
    sameValues (row [chars "A"]) (row [num 65]) = false := by decide

abbrev Args := List (String × Value)

def encode (args : Args) : Value :=
  row (args.flatMap fun (k,v) => [chars k, v])

/-- Return the first direct hit and the first defaults result separately.
Only name slots participate. Even a missing key in the first defaults
prevents selection of a later defaults pair. -/
def scan (key : Value) : Value → Option Value × Option Value
  | .cons name (.cons v rest) =>
    let tail := scan key rest
    let fallback := match v with
      | .cell _ inner =>
        let nested := scan key inner
        nested.1.or nested.2
      | _ => none
    (if name = key then some v else tail.1,
     if name = chars "defaults" then fallback else tail.2)
  | _ => (none,none)

def getVar (key : String) (args : Args) : Value :=
  let entries := args.foldr (fun (k,v) tail => Value.cons (chars k) (.cons v tail)) .nil
  let hits := scan (chars key) entries
  (hits.1.or hits.2).getD nan

def defaults : Args :=
  [("DelayLen",num 0), ("bram_latency",num 2), ("use_dsp48",chars "off"),
   ("async",chars "off"), ("block_version",num 5)]

def callbackArgs (d b : Value) : Args :=
  [("DelayLen",d), ("bram_latency",b), ("use_dsp48",chars "off"), ("async",chars "off")]

def readArgs (xs : Args) : Value × Value × Value × Value :=
  let args := ("defaults",encode defaults) :: xs
  (getVar "DelayLen" args, getVar "bram_latency" args,
   getVar "use_dsp48" args, getVar "async" args)

theorem lookup_contract :
    readArgs [] = (num 0,num 2,chars "off",chars "off") ∧
    getVar "x" [("y",chars "x"), ("x",num 2), ("x",num 3)] = num 2 ∧
    getVar "x" [("X",num 4), ("defaults",encode [("defaults",encode [("x",num 7)])])] = num 7 ∧
    getVar "x" [("defaults",encode [("m",num 2)]), ("defaults",encode [("x",num 1)])] = nan ∧
    getVar "x" [("y",chars "defaults"), ("defaults",encode [("x",num 3)])] = num 3 ∧
    getVar "x" [("defaults",encode [("x",num 3)]), ("x",num 4)] = num 4 ∧
    getVar "x" [] = .array "double" [1,1] [none] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem callback_lookup (d b : Int) (dc bc : String) :
    readArgs (callbackArgs (scalar dc d) (scalar bc b)) =
      (scalar dc d,scalar bc b,chars "off",chars "off") := by rfl

def tapChild (async name parentType maskType : String) : Bool :=
  async == "off" && name == "delay_bram" && parentType == "block" &&
    ["tap", "pfb_tap_real", "first_tap", "first_tap_real"].contains maskType

theorem tap_child_iff (a n p m : String) :
    tapChild a n p m = true ↔ a = "off" ∧ n = "delay_bram" ∧ p = "block" ∧
      (m = "tap" ∨ m = "pfb_tap_real" ∨ m = "first_tap" ∨ m = "first_tap_real") := by
  simp [tapChild, and_assoc]

def timing (d b : Int) (dc bc : String) : Value :=
  if d > 0 then row [.array "double" [1,2] [some d,some b], chars dc, chars bc]
  else num 0

def stateArgs (child : Bool) (args : Args) (exactTiming : Value) : Args :=
  [("defaults",encode defaults), ("tap_child",scalar "logical" (if child then 1 else 0))] ++
    args ++ [("exact_bram_timing",exactTiming)]

def tapKey (d b : Int) (dc bc : String) : Args :=
  stateArgs (tapChild "off" "delay_bram" "block" "tap")
    (callbackArgs (scalar dc d) (scalar bc b)) (timing d b dc bc)

theorem tap_key_order (d b : Int) (dc bc : String) :
    tapKey d b dc bc =
    [("defaults",row [chars "DelayLen",num 0, chars "bram_latency",num 2,
      chars "use_dsp48", chars "off", chars "async", chars "off", chars "block_version",num 5]),
     ("tap_child",.array "logical" [1,1] [some 1]),
     ("DelayLen",.array dc [1,1] [some d]), ("bram_latency",.array bc [1,1] [some b]),
     ("use_dsp48",chars "off"), ("async",chars "off"),
     ("exact_bram_timing",if d > 0 then
       row [.array "double" [1,2] [some d,some b],chars dc,chars bc] else .array "double" [1,1] [some 0])] := rfl

/-- Hash is an arbitrary observation of the ordered cell, including collisions. -/
abbrev Hash := Value → Nat

structure Saved where
  version : Option Value
  state : Option Nat
  snapshot : Option Value
  parameters : Args
  persistent : Bool

def saveState (hash : Hash) (library : Bool) (args : Args) : Saved :=
  let key := encode args
  if library then ⟨none,none,none,args,true⟩
  else ⟨some (num 3),some (hash key),some key,args,true⟩

def sameState (hash : Hash) (s : Saved) (args : Args) : Bool :=
  let key := encode args
  s.version.any (fun v => isequal v (num 3)) && s.state == some (hash key) &&
    s.snapshot.any (fun saved => sameValues saved key)

def bramHit (hash : Hash) (s : Saved) (args : Args) (exactTiming : Value) : Bool :=
  sameState hash s args &&
    (s.parameters.reverse.lookup "exact_bram_timing").any (fun v => isequal v exactTiming)

theorem save_contract (hash : Hash) (xs : Args) :
    saveState hash false xs = ⟨some (.array "double" [1,1] [some 3]),
      some (hash (encode xs)),some (encode xs),xs,true⟩ ∧
    saveState hash true xs = ⟨none,none,none,xs,true⟩ ∧
    sameState hash (saveState hash true xs) xs = false ∧
    sameState hash (saveState hash false xs) xs = true := by
  refine ⟨rfl,rfl,rfl,?_⟩
  simp [sameState,saveState,sameValues,show isequal (num 3) (num 3) = true by decide]

theorem hit_iff (hash : Hash) (s : Saved) (xs : Args) (t : Value) :
    bramHit hash s xs t = true ↔
      (∃ version, s.version = some version ∧ isequal version (num 3) = true) ∧
      s.state = some (hash (encode xs)) ∧ s.snapshot = some (encode xs) ∧
      (∃ v, s.parameters.reverse.lookup "exact_bram_timing" = some v ∧ isequal v t = true) := by
  have any_iff (x : Option Value) (f : Value → Bool) :
      x.any f = true ↔ ∃ v, x = some v ∧ f v = true := by cases x <;> simp
  simp [bramHit,sameState,sameValues,any_iff, and_assoc]

theorem collision_miss (hash : Hash) (old fresh : Args)
    (different : encode old ≠ encode fresh) (t : Value) :
    bramHit hash (saveState hash false old) fresh t = false := by
  simp [bramHit,sameState,saveState,sameValues,different]

theorem legacy_miss (hash : Hash) (xs : Args) (state : Option Nat) (t : Value) :
    bramHit hash ⟨none,state,none,xs,true⟩ xs t = false := rfl

/-- Independent shape and payload contracts for the encoded ordered key. -/
theorem key_encoding (xs : Args) :
    encode xs =
      let values := xs.flatMap (fun (k,v) => [chars k,v])
      Value.cell [1,values.length] (values.foldr Value.cons .nil) := rfl

theorem timing_comparison (x y : Int) (dc bc : String) (positive : 0 < x) :
    timing x y dc bc = .cell [1,3] (.cons (.array "double" [1,2] [some x,some y])
      (.cons (chars dc) (.cons (chars bc) .nil))) ∧
    timing 0 y dc bc = .array "double" [1,1] [some 0] := by
  exact ⟨by rw [timing, ite_eq_left positive]; rfl, rfl⟩

theorem timing_gate (hash : Hash) (xs : Args) (t : Value) :
    bramHit hash { saveState hash false xs with parameters := [] } xs t = false ∧
    bramHit hash { saveState hash false xs with parameters := [("exact_bram_timing",nan)] }
      xs nan = false := by
  simp [bramHit,show isequal nan nan = false by decide]

theorem child_defaults :
    defaults = [("DelayLen",.array "double" [1,1] [some 0]),
      ("bram_latency",.array "double" [1,1] [some 2]),("use_dsp48",chars "off"),
      ("async",chars "off"),("block_version",.array "double" [1,1] [some 5])] ∧
    callbackArgs (num 4) (num 2) =
      [("DelayLen",num 4), ("bram_latency",num 2), ("use_dsp48",chars "off"), ("async",chars "off")] :=
  ⟨rfl,rfl⟩

/-- Numeric validation of a finite integer, before applying geometry bounds.
MATLAB handles logical conversion separately from the numeric class test. -/
def integerValue : Value → Option Int
  | .array cls [1,1] [some v] =>
    if ["double","single","int8","uint8","int16","uint16","int32","uint32","int64","uint64"].contains cls
    then some v else none
  | _ => none

theorem integerValue_classes (cls : String) (v : Int) :
    integerValue (scalar cls v) = some v ↔
      cls ∈ ["double","single","int8","uint8","int16","uint16","int32","uint32","int64","uint64"] := by
  simp only [integerValue, scalar, List.contains_iff_mem]
  split <;> simp_all

theorem integerValue_rejects (v : Int) :
    integerValue (scalar "char" v) = none ∧ integerValue (scalar "logical" v) = none ∧
    integerValue (scalar "cell" v) = none ∧ integerValue (row [num v]) = none ∧
    integerValue (scalar "string" v) = none ∧ integerValue (scalar "struct" v) = none ∧
    integerValue nan = none ∧ integerValue (.array "double" [1] [some v]) = none :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Convert valid logical payloads (zeros and ones) without changing shape.
Only the validation copy is converted. The cache key keeps the original class. -/
def normalizeLogical : Value → Value
  | .array cls shape xs => .array (if cls = "logical" then "double" else cls) shape xs
  | v => v

def scalarClasses : List String :=
  ["logical","double","single","int8","uint8","int16","uint16","int32","uint32","int64","uint64"]

theorem normalized_integer (cls : String) (v : Int) :
    integerValue (normalizeLogical (scalar cls v)) = some v ↔ cls ∈ scalarClasses := by
  change integerValue (scalar (if cls = "logical" then "double" else cls) v) = some v ↔ _
  rw [integerValue_classes]
  split <;> simp_all [scalarClasses]

def validateValues (depth latency : Value) : DrawDecision :=
  match integerValue (normalizeLogical depth) with
  | none => .sourceError .depth
  | some d =>
    if d ≤ 0 ∨ d > flintmax then drawDecision d 0
    else match integerValue (normalizeLogical latency) with
      | none => .sourceError .nonnegativeLatency
      | some b => drawDecision d b

theorem validate_scalars (d b : Int) (dc bc : String)
    (depth : dc ∈ scalarClasses) (latency : bc ∈ scalarClasses) :
    validateValues (scalar dc d) (scalar bc b) = drawDecision d b := by
  unfold validateValues
  rw [(normalized_integer dc d).mpr depth, (normalized_integer bc b).mpr latency]
  change (if d ≤ 0 ∨ d > flintmax then drawDecision d 0 else drawDecision d b) = _
  unfold drawDecision flintmax
  split
  · split <;> first | rfl | (split <;> first | rfl | omega)
  · rfl

theorem validate_zero (dc : String) (depth : dc ∈ scalarClasses) (latency : Value) :
    validateValues (scalar dc 0) latency = .bypass := by
  unfold validateValues
  rw [(normalized_integer dc 0).mpr depth]
  rfl

theorem scalar_validation (d b : Int) :
    validateValues (num d) (num b) = drawDecision d b :=
  validate_scalars d b "double" "double" (by decide) (by decide)

theorem type_boundaries (v : Value) :
    validateValues (scalar "logical" 0) v = .bypass ∧
    validateValues (scalar "logical" 1) (scalar "logical" 0) = .sourceError .positiveLatency ∧
    validateValues (.array "double" [2,1] [some 3,some 3]) v = .sourceError .depth ∧
    validateValues (chars "A") v = .sourceError .depth ∧
    validateValues nan v = .sourceError .depth ∧
    validateValues (num 3) nan = .sourceError .nonnegativeLatency ∧
    validateValues (scalar "uint64" 3) (scalar "single" 1) = .draw :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Mask

end CasperLean.Tap
