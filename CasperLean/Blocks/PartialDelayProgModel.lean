import Std

/-!
Resolved model of `casper_library_delays/partial_delay_prog` at mlib_devel
`6989d899ee09873333fdad1b6c182869bcfa027f`.  The generator is
`partial_delay_init.m`, not a same-named initializer.  This module represents
the canonical disabled-enable/reset, full-precision children; it does not
claim execution of MATLAB, Xilinx primitives, or `CasperLean.Netlist.run`.
-/

namespace CasperLean.PartialDelayProg

universe u v

structure Config where
  lanes : Nat
  latency : Nat
  deriving DecidableEq, Repr

def Supported (c : Config) : Prop := 2 ≤ c.lanes

structure RawParams where
  lanes : Int
  latency : Int
  deriving DecidableEq, Repr

/-- A descriptor retains signed latency: the MATLAB generator does not reject it. -/
inductive InitResult where
  | cached
  | wrongMask
  | tooFewInputs
  | generated (lanes : Nat) (latency : Int)
  deriving DecidableEq, Repr

/-- The ordered, resolved branch structure, after external expression evaluation. -/
def initResolved (sameState maskMatches : Bool) (p : RawParams) : InitResult :=
  if sameState then .cached
  else if !maskMatches then .wrongMask
  else if p.lanes < 2 then .tooFewInputs
  else .generated p.lanes.toNat p.latency

/-- Negative child latency is outside the clock-machine domain, not a MATLAB error. -/
def resolve (p : RawParams) : Option Config :=
  if 2 ≤ p.lanes ∧ 0 ≤ p.latency then
    some ⟨p.lanes.toNat, p.latency.toNat⟩
  else none

def maskDefaults : RawParams := ⟨4, 2⟩

theorem initialize_cached (maskMatches : Bool) (p : RawParams) :
    initResolved true maskMatches p = .cached := by simp [initResolved]

theorem initialize_mask_priority (p : RawParams) :
    initResolved false false p = .wrongMask := by simp [initResolved]

theorem initialize_reject (p : RawParams) (h : p.lanes < 2) :
    initResolved false true p = .tooFewInputs := by simp [initResolved, h]

theorem initialize_generate (p : RawParams) (h : 2 ≤ p.lanes) :
    initResolved false true p = .generated p.lanes.toNat p.latency := by
  simp [initResolved, show ¬p.lanes < 2 by omega]

/-- Exhaustive over the two resolved `same_state` outcomes (hit/miss) and both mask-match
    outcomes, after external evaluation.  `same_state` raising an error for an empty
    evaluated parameter, and `munge_block` rethrowing, are external MATLAB behaviors that
    `initResolved` does not model. -/
theorem initialize_exhaustive (cache mask : Bool) (p : RawParams) :
    (cache = true ∧ initResolved cache mask p = .cached) ∨
    (cache = false ∧ mask = false ∧ initResolved cache mask p = .wrongMask) ∨
    (cache = false ∧ mask = true ∧ p.lanes < 2 ∧
      initResolved cache mask p = .tooFewInputs) ∨
    (cache = false ∧ mask = true ∧ 2 ≤ p.lanes ∧
      initResolved cache mask p = .generated p.lanes.toNat p.latency) := by
  cases cache <;> cases mask <;> simp [initResolved]
  omega

theorem resolve_supported (p : RawParams) (c : Config) (h : resolve p = some c) :
    Supported c ∧ (c.lanes : Int) = p.lanes ∧ (c.latency : Int) = p.latency := by
  unfold resolve at h
  split at h
  · rename_i hp
    cases h
    simp only [Supported]
    omega
  · contradiction

theorem resolve_complete (c : Config) (h : Supported c) :
    resolve ⟨c.lanes, c.latency⟩ = some c := by
  cases c
  simp_all [resolve, Supported]
  omega

theorem resolve_partition (p : RawParams) :
    (p.lanes < 2 ∧ resolve p = none) ∨
    (2 ≤ p.lanes ∧ p.latency < 0 ∧ resolve p = none ∧
      initResolved false true p = .generated p.lanes.toNat p.latency) ∨
    (2 ≤ p.lanes ∧ 0 ≤ p.latency ∧
      resolve p = some ⟨p.lanes.toNat, p.latency.toNat⟩) := by
  by_cases hn : p.lanes < 2
  · exact Or.inl ⟨hn, by simp [resolve, show ¬2 ≤ p.lanes by omega]⟩
  · have hn' : 2 ≤ p.lanes := by omega
    by_cases hl : p.latency < 0
    · exact Or.inr (Or.inl ⟨hn', hl,
        by simp [resolve, show ¬0 ≤ p.latency by omega], initialize_generate p hn'⟩)
    · exact Or.inr (Or.inr ⟨hn', by omega, by simp [resolve, hn', show 0 ≤ p.latency by omega]⟩)

abbrev Frame (α : Type u) (n : Nat) := Fin n → Option α

def blank : Frame α n := fun _ => none

/-- A selected data pin, before the mux's L output registers. -/
inductive Wire (n : Nat) where
  | previous (lane : Fin n)
  | current (lane : Fin n)
  deriving DecidableEq, Repr

/-- Literal zero-based translation of the initializer's separate d0 wire and j,k loop. -/
def generatedWire (i s : Fin n) : Wire n :=
  if hs : s.val = 0 then .previous i
  else if h : (i.val + 1) + (s.val + 1) ≤ n + 1 then
    .previous ⟨i.val + s.val, by omega⟩
  else .current ⟨i.val + s.val - n, by omega⟩

/-- Declarative input-incidence relation, independent of the initializer loop. -/
def WireContract (i s : Fin n) (w : Wire n) : Prop :=
  match w with
  | .previous j => j.val = i.val + s.val ∧ i.val + s.val < n
  | .current j => j.val + n = i.val + s.val ∧ n ≤ i.val + s.val

theorem generatedWire_correct (i s : Fin n) : WireContract i s (generatedWire i s) := by
  by_cases hs : s.val = 0
  · simp [generatedWire, hs, WireContract]
  · by_cases h : (i.val + 1) + (s.val + 1) ≤ n + 1
    · simp only [generatedWire, hs, dite_false, h, dite_true, WireContract]
      exact ⟨True.intro, by omega⟩
    · simp only [generatedWire, hs, dite_false, h, WireContract]
      constructor <;> omega

theorem generatedWire_previous (i s : Fin n) (h : i.val + s.val < n) :
    generatedWire i s = .previous ⟨i.val + s.val, h⟩ := by
  unfold generatedWire
  split
  · rename_i hs
    congr 1
    apply Fin.ext
    simp [hs]
  · simp only [show (i.val + 1) + (s.val + 1) ≤ n + 1 by omega, dite_true]

theorem generatedWire_current (i s : Fin n) (h : n ≤ i.val + s.val) :
    generatedWire i s = .current ⟨i.val + s.val - n, by omega⟩ := by
  unfold generatedWire
  simp only [show s.val ≠ 0 by omega, dite_false,
    show ¬(i.val + 1) + (s.val + 1) ≤ n + 1 by omega]

structure Graph (c : Config) where
  inputPort : Fin c.lanes → Nat
  outputPort : Fin c.lanes → Nat
  delayLatency : Fin c.lanes → Nat
  muxLatency : Fin c.lanes → Nat
  muxData : Fin c.lanes → Fin c.lanes → Wire c.lanes

def generate (c : Config) : Graph c :=
  ⟨(fun i => i.val + 2), (fun i => i.val + 1), (fun _ => 1),
    (fun _ => c.latency), generatedWire⟩

/-- Selector plus, for each lane, a payload input, Delay, Mux, and output. -/
def nodeCount (c : Config) : Nat := 1 + 4 * c.lanes

/-- Per lane: data→Delay, select→Mux, Mux→output, and N mux-data edges. -/
def edgeCount (c : Config) : Nat := c.lanes * (c.lanes + 3)

theorem generated_structure (c : Config) (i s : Fin c.lanes) :
    (generate c).inputPort i = i.val + 2 ∧
    (generate c).outputPort i = i.val + 1 ∧
    (generate c).delayLatency i = 1 ∧
    (generate c).muxLatency i = c.latency ∧
    WireContract i s ((generate c).muxData i s) := by
  exact ⟨rfl, rfl, rfl, rfl, generatedWire_correct i s⟩

theorem default_structure : nodeCount ⟨4, 2⟩ = 17 ∧ edgeCount ⟨4, 2⟩ = 28 := by decide

/-- Explicit total optional convention for absent, negative and out-of-range selectors. -/
def decodeSelector (n : Nat) (s : Int) : Option (Fin n) :=
  if h : 0 ≤ s ∧ s < (n : Int) then some ⟨s.toNat, by omega⟩ else none

theorem decodeSelector_legal (s : Fin n) : decodeSelector n (s.val : Int) = some s := by
  have h : 0 ≤ (s.val : Int) ∧ (s.val : Int) < (n : Int) := by omega
  simp [decodeSelector, h]

theorem decodeSelector_invalid (n : Nat) (s : Int) (h : s < 0 ∨ (n : Int) ≤ s) :
    decodeSelector n s = none := by
  simp [decodeSelector, show ¬(0 ≤ s ∧ s < (n : Int)) by omega]

structure Input (α : Type u) (n : Nat) where
  selector : Option (Fin n)
  data : Frame α n

/-- Precisely N previous-frame cells and L*N mux-pipeline cells. -/
structure State (α : Type u) (c : Config) where
  previous : Frame α c.lanes
  pipeline : Fin c.latency → Frame α c.lanes

def initial : State α c := ⟨blank, fun _ => blank⟩

def readWire (previous current : Frame α n) : Wire n → Option α
  | .previous j => previous j
  | .current j => current j

def selected (c : Config) (st : State α c) (x : Input α c.lanes) : Frame α c.lanes :=
  fun i => match x.selector with
    | none => none
    | some s => readWire st.previous x.data ((generate c).muxData i s)

/-- A one-clock shift of the finite bank of mux registers. -/
def shiftPipeline (p : Fin L → Frame α n) (now : Frame α n) : Fin L → Frame α n :=
  fun k => if h : k.val = 0 then now else p ⟨k.val - 1, by omega⟩

/-- The primitive mux has zero-latency bypass or its oldest registered selection. -/
def output (c : Config) (st : State α c) (x : Input α c.lanes) : Frame α c.lanes :=
  if h : c.latency = 0 then selected c st x
  else st.pipeline ⟨c.latency - 1, by omega⟩

/-- Synchronous read-before-update: all payload registers update on every clock. -/
def step (c : Config) (st : State α c) (x : Input α c.lanes) : State α c × Frame α c.lanes :=
  (⟨x.data, shiftPipeline st.pipeline (selected c st x)⟩, output c st x)

def stateAt (c : Config) (xs : Nat → Input α c.lanes) : Nat → State α c
  | 0 => initial
  | t + 1 => (step c (stateAt c xs t) (xs t)).1

/-- Actual executable entry point: observation before the clock's state update. -/
def run (c : Config) (xs : Nat → Input α c.lanes) (t : Nat) : Frame α c.lanes :=
  (step c (stateAt c xs t) (xs t)).2

/-- Finite execution, independently expressed as repeated transitions. -/
def runList (c : Config) (st : State α c) : List (Input α c.lanes) →
    State α c × List (Frame α c.lanes)
  | [] => (st, [])
  | x :: xs =>
    let (next, y) := step c st x
    let (last, ys) := runList c next xs
    (last, y :: ys)

/- Independent public specification: only external input history and sample
   indices occur here; it never invokes a graph, primitive, state, step or run. -/
def routedHistory (xs : Nat → Input α n) (t : Nat) (i : Fin n) : Option α :=
  match (xs t).selector with
  | none => none
  | some s =>
    if h : i.val + s.val < n then
      if t = 0 then none else (xs (t - 1)).data ⟨i.val + s.val, h⟩
    else (xs t).data ⟨i.val + s.val - n, by omega⟩

def contract (c : Config) (xs : Nat → Input α c.lanes) (t : Nat)
    (i : Fin c.lanes) : Option α :=
  if c.latency ≤ t then routedHistory xs (t - c.latency) i else none

theorem step_previous (c : Config) (st : State α c) (x : Input α c.lanes) :
    (step c st x).1.previous = x.data := rfl

theorem step_pipeline (c : Config) (st : State α c) (x : Input α c.lanes)
    (k : Fin c.latency) :
    (step c st x).1.pipeline k =
      if _h : k.val = 0 then selected c st x else st.pipeline ⟨k.val - 1, by omega⟩ := rfl

theorem state_previous_zero (c : Config) (xs : Nat → Input α c.lanes) :
    (stateAt c xs 0).previous = blank := rfl

theorem state_previous_succ (c : Config) (xs : Nat → Input α c.lanes) (t : Nat) :
    (stateAt c xs (t + 1)).previous = (xs t).data := rfl

/- Mask values use canonical numeric observations (none represents NaN). Dimensions
   and linear cell order are explicit, even for empty arrays. -/
mutual
  inductive MatValue where
    | numeric (kind : String) (shape : List Nat) (data : List (Option Int))
    | text (row : String)
    | cell (shape : List Nat) (items : CellItems)
    deriving DecidableEq
  inductive CellItems where
    | nil
    | cons (item : MatValue) (rest : CellItems)
    deriving DecidableEq
end

abbrev Arguments := List (String × MatValue)

def scalar (kind : String) (v : Int) : MatValue := .numeric kind [1, 1] [some v]

def argumentItems : Arguments → CellItems
  | [] => .nil
  | (name, v) :: tail => .cons (.text name) (.cons v (argumentItems tail))

def parameterCell (args : Arguments) : MatValue :=
  .cell [1, 2 * args.length] (argumentItems args)

def callback (p : RawParams) (nc lc : String) : Arguments :=
  [("n_inputs", scalar nc p.lanes), ("mux_latency", scalar lc p.latency)]

/-- Decode the alternating names and values exposed by a defaults cell's {:}. -/
def cellArgs : CellItems → Arguments
  | .cons (.text key) (.cons value rest) => (key, value) :: cellArgs rest
  | _ => []

/-- Called only on a direct miss. Stop at the first defaults pair, even if
    its subtree misses. Each descent searches the whole child level first. -/
def lookupDefaults (name : String) : CellItems → Option MatValue
  | .cons (.text key) (.cons value rest) =>
    if key = "defaults" then
      match value with
      | .cell _ child => ((cellArgs child).lookup name).or (lookupDefaults name child)
      | _ => none
    else lookupDefaults name rest
  | _ => none

/-- An optional nonempty fallback argument abbreviates a trailing defaults pair.
    The actual partial-delay callback supplies only its two explicit pairs. -/
def getVar (name : String) (args : Arguments) (fallback : Arguments := []) : Option MatValue :=
  let pairs := args ++ (if fallback.isEmpty then [] else [("defaults", parameterCell fallback)])
  (pairs.lookup name).or (lookupDefaults name (argumentItems pairs))

theorem first_name_wins (name : String) (v : MatValue) (tail fallback : Arguments) :
    getVar name ((name, v) :: tail) fallback = some v := by simp [getVar]

theorem lookup_direct (name : String) (args : Arguments) (v : MatValue)
    (h : args.lookup name = some v) : getVar name args = some v := by
  simp [getVar, h]

theorem cell_args_roundtrip (args : Arguments) : cellArgs (argumentItems args) = args := by
  induction args with
  | nil => rfl
  | cons pair tail ih => cases pair; simp [argumentItems, cellArgs, ih]

theorem first_defaults_cell (name : String) (args : Arguments) :
    lookupDefaults name (argumentItems args) =
      match args.lookup "defaults" with
      | some (.cell _ items) => ((cellArgs items).lookup name).or (lookupDefaults name items)
      | _ => none := by
  induction args with
  | nil => rfl
  | cons pair tail ih =>
    rcases pair with ⟨key, value⟩
    by_cases h : key = "defaults"
    · subst key
      cases value <;> simp [argumentItems, lookupDefaults]
    · have ne : ("defaults" == key) = false := by simp [Ne.symm h]
      cases value <;> simp [argumentItems, lookupDefaults, h, List.lookup_cons, ne, ih]

theorem lookup_fallback (name : String) (args fallback : Arguments)
    (miss : args.lookup name = none)
    (first : args.lookup "defaults" = some (parameterCell fallback)) :
    getVar name args = getVar name fallback := by
  conv => lhs; simp [getVar, miss]
  rw [first_defaults_cell, first]
  simp [parameterCell, cell_args_roundtrip, getVar]

theorem lookup_missing (name : String) (args : Arguments)
    (miss : args.lookup name = none) (absent : args.lookup "defaults" = none) :
    getVar name args = none := by
  simp [getVar, miss, first_defaults_cell, absent]

/-- The optional list contributes one final defaults cell with all pairs in order. -/
theorem optional_fallback (name : String) (args fallback : Arguments) :
    getVar name args fallback =
      getVar name (args ++ (if fallback = [] then [] else [("defaults", parameterCell fallback)])) := by
  cases fallback <;> simp [getVar]

/-- After an outer miss, the first binding after any nonmatching prefix wins
    regardless of what follows it, including duplicates of the same name. -/
theorem fallback_first_match (name : String) (args before after : Arguments) (v : MatValue)
    (ordinary : name ≠ "defaults") (miss : args.lookup name = none)
    (absent : args.lookup "defaults" = none) (earlier : before.lookup name = none) :
    getVar name args (before ++ (name, v) :: after) = some v := by
  rw [optional_fallback, ite_eq_right (by simp)]
  have ne : (name == "defaults") = false := by simp [ordinary]
  rw [lookup_fallback name _ (before ++ (name, v) :: after)]
  · exact lookup_direct _ _ _ (by simp [List.lookup_append, earlier])
  · simp [List.lookup_append, miss, List.lookup_cons, ne]
  · simp [List.lookup_append, absent]

theorem fallback_order_examples :
    let pairs := [("a", scalar "double" 1), ("x", scalar "double" 4),
      ("x", scalar "double" 9), ("z", scalar "double" 7)]
    getVar "x" [] pairs = some (scalar "double" 4) ∧
    getVar "z" [] pairs = some (scalar "double" 7) := by decide

theorem nested_defaults :
    getVar "x" [("defaults", parameterCell [("defaults",
      parameterCell [("x", scalar "double" 4)])])] = some (scalar "double" 4) := by decide

theorem outer_overrides_defaults (v : MatValue) :
    getVar "x" [("defaults", parameterCell [("defaults",
      parameterCell [("x", scalar "double" 4)])]), ("x", v)] = some v :=
  lookup_direct _ _ _ rfl

theorem first_defaults_only :
    getVar "x" [("defaults", parameterCell [("y", .text "x")]),
      ("defaults", parameterCell [("x", scalar "double" 7)])] = none ∧
    getVar "x" [] [("defaults", parameterCell [("x", scalar "double" 4)])] =
      some (scalar "double" 4) := by decide

theorem callback_arguments (p : RawParams) (nc lc : String) :
    parameterCell (callback p nc lc) =
      .cell [1, 4] (.cons (.text "n_inputs") (.cons (.numeric nc [1, 1] [some p.lanes])
        (.cons (.text "mux_latency") (.cons (.numeric lc [1, 1] [some p.latency]) .nil)))) ∧
    getVar "n_inputs" (callback p nc lc) [] = some (.numeric nc [1, 1] [some p.lanes]) ∧
    getVar "mux_latency" (callback p nc lc) [] = some (.numeric lc [1, 1] [some p.latency]) ∧
    getVar "defaults" (callback p nc lc) [] = none ∧
    getVar "munge" (callback p nc lc) [] = none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem archived_callback :
    maskDefaults = ⟨4, 2⟩ ∧ callback maskDefaults "double" "double" =
      [("n_inputs", .numeric "double" [1, 1] [some 4]),
       ("mux_latency", .numeric "double" [1, 1] [some 2])] := ⟨rfl, rfl⟩

/-- The saved-field comparison checks class once, then uses isequaln. -/
def outerClass : MatValue → Option (Option String)
  | .numeric k _ _ => some (some k)
  | .text _ => some none
  | .cell _ _ => none

/-- MATLAB stores a character row as UTF-16 code units. Lean Char is a Unicode scalar. -/
def utf16Units (c : Char) : List Nat :=
  let n := c.toNat
  if n ≤ 0xFFFF then [n]
  else [0xD800 + ((n - 0x10000) >>> 10), 0xDC00 + ((n - 0x10000) &&& 0x3FF)]

/-- An independent arithmetic specification for every Unicode scalar. -/
theorem utf16_units_exact (c : Char) :
    utf16Units c = if c.toNat < 65536 then [c.toNat] else
      [55296 + (c.toNat - 65536) / 1024, 56320 + (c.toNat - 65536) % 1024] := by
  have mask (n : Nat) : n &&& 0x3FF = n % 1024 := Nat.and_two_pow_sub_one_eq_mod n 10
  simp only [utf16Units, Nat.shiftRight_eq_div_pow, mask]
  split <;> split <;> first | rfl | omega

theorem utf16_surrogate_pair (c : Char) (h : 65536 ≤ c.toNat) :
    ∃ hi lo, utf16Units c = [hi, lo] ∧
      55296 ≤ hi ∧ hi ≤ 56319 ∧ 56320 ≤ lo ∧ lo ≤ 57343 ∧
      65536 + 1024 * (hi - 55296) + (lo - 56320) = c.toNat := by
  have hc : c.toNat < 55296 ∨ 57343 < c.toNat ∧ c.toNat < 1114112 := c.valid
  rw [utf16_units_exact, ite_eq_right (by omega)]
  exact ⟨_, _, rfl, by omega⟩

theorem utf16_prefix (c d : Char) (xs ys : List Nat) :
    utf16Units c ++ xs = utf16Units d ++ ys ↔ c = d ∧ xs = ys := by
  have hc : c.toNat < 55296 ∨ 57343 < c.toNat ∧ c.toNat < 1114112 := c.valid
  have hd : d.toNat < 55296 ∨ 57343 < d.toNat ∧ d.toNat < 1114112 := d.valid
  constructor
  · rw [utf16_units_exact, utf16_units_exact, ← Char.toNat_inj]
    split <;> split <;> simp only [List.cons_append, List.nil_append, List.cons.injEq]
    · exact id
    · intro h; omega
    · intro h; omega
    · intro h; exact ⟨by omega, h.2.2⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem utf16_injective (cs ds : List Char)
    (h : cs.flatMap utf16Units = ds.flatMap utf16Units) : cs = ds := by
  induction cs generalizing ds with
  | nil =>
    cases ds with
    | nil => rfl
    | cons d ds => rw [List.flatMap_cons, utf16_units_exact] at h; split at h <;> simp at h
  | cons c cs ih =>
    cases ds with
    | nil => rw [List.flatMap_cons, utf16_units_exact] at h; split at h <;> simp at h
    | cons d ds =>
      rw [List.flatMap_cons, List.flatMap_cons, utf16_prefix] at h
      exact List.cons.injEq _ _ _ _ |>.mpr ⟨h.1, ih _ h.2⟩

def charValues (row : String) : List (Option Int) :=
  (row.toList.flatMap utf16Units).map (fun unit => some (Int.ofNat unit))

theorem char_values_injective (a b : String) (h : charValues a = charValues b) : a = b := by
  have recovered := congrArg (List.map (fun x : Option Int => (x.getD 0).toNat)) h
  apply String.toList_injective
  apply utf16_injective
  simpa [charValues, List.map_map, Function.comp_def] using recovered

mutual
  def untyped : MatValue → MatValue
    | .numeric _ dims data => .numeric "" dims data
    | .text row => .numeric "" (if row.isEmpty then [0, 0] else [1, (charValues row).length]) (charValues row)
    | .cell dims xs => .cell dims (untypedItems xs)
  def untypedItems : CellItems → CellItems
    | .nil => .nil
    | .cons v vs => .cons (untyped v) (untypedItems vs)
end

def fieldMatches (old new : MatValue) : Bool :=
  decide (outerClass old = outerClass new ∧ untyped old = untyped new)

theorem numeric_field (a b : String) (d e : List Nat) (x y : List (Option Int)) :
    fieldMatches (.numeric a d x) (.numeric b e y) = true ↔ a = b ∧ d = e ∧ x = y := by
  simp [fieldMatches, outerClass, untyped]

theorem text_field (a b : String) :
    fieldMatches (.text a) (.text b) = true ↔ a = b := by
  constructor
  · intro h
    simp only [fieldMatches, decide_eq_true_eq, untyped, MatValue.numeric.injEq] at h
    exact char_values_injective a b h.2.2.2
  · rintro rfl
    simp [fieldMatches]

theorem cell_field (d e : List Nat) (x y : CellItems) :
    fieldMatches (.cell d x) (.cell e y) = true ↔
      d = e ∧ untypedItems x = untypedItems y := by
  simp [fieldMatches, outerClass, untyped]

theorem cell_comparison (v w : MatValue) (xs ys : CellItems) :
    untypedItems (.cons v xs) = untypedItems (.cons w ys) ↔
      untyped v = untyped w ∧ untypedItems xs = untypedItems ys := by
  simp [untypedItems]

/-- Missing parameters differ from a present non-struct for invalidate_state. -/
inductive Parameters where
  | missing
  | nonStruct
  | fields (pairs : Arguments)

structure UserData where
  version : Option Int
  state : Option Nat
  snapshot : Option MatValue
  parameters : Parameters

/-- Probe after validation. The hash observation is arbitrary, including collisions.
    Absent, empty or unreadable cache components give none. -/
def sameState (ud : UserData) (key : MatValue) (hash : Nat) : Bool :=
  decide (ud.version = some 3 ∧ ud.state = some hash ∧ ud.snapshot = some key)

theorem snapshot_hit_iff (ud : UserData) (key : MatValue) (hash : Nat) :
    sameState ud key hash = true ↔
      ud.version = some 3 ∧ ud.state = some hash ∧ ud.snapshot = some key := by
  simp [sameState]

theorem collision_miss (ud : UserData) (key : MatValue) (hash : Nat)
    (h : ud.snapshot ≠ some key) : sameState ud key hash = false := by
  simp [sameState, h]

theorem legacy_miss (ud : UserData) (key : MatValue) (hash : Nat)
    (h : ud.version ≠ some 3 ∨ ud.state ≠ some hash) :
    sameState ud key hash = false := by
  rcases h with h | h <;> simp [sameState, h]

def fieldsMatch (saved : Parameters) (args : Arguments) : Bool :=
  match saved with
  | .fields pairs =>
    (pairs.length == args.length) && args.all (fun arg =>
      match pairs.lookup arg.1 with
      | some old => fieldMatches old arg.2
      | none => false)
  | _ => false

/-- Companion helper. partial_delay_init itself only requests same_state. -/
def sameStateExact (ud : UserData) (args : Arguments) (hash : Nat) : Bool :=
  sameState ud (parameterCell args) hash && fieldsMatch ud.parameters args

theorem exact_hit_iff (ud : UserData) (args : Arguments) (hash : Nat) :
    sameStateExact ud args hash = true ↔
      ud.version = some 3 ∧ ud.state = some hash ∧
      ud.snapshot = some (.cell [1, 2 * args.length] (argumentItems args)) ∧
      ∃ pairs, ud.parameters = .fields pairs ∧ pairs.length = args.length ∧
        ∀ arg ∈ args, ∃ old, pairs.lookup arg.1 = some old ∧
          outerClass old = outerClass arg.2 ∧ untyped old = untyped arg.2 := by
  have check (pairs : Arguments) (arg : String × MatValue) :
      (match pairs.lookup arg.1 with
       | some old => fieldMatches old arg.2
       | none => false) = true ↔
      ∃ old, pairs.lookup arg.1 = some old ∧ outerClass old = outerClass arg.2 ∧
        untyped old = untyped arg.2 := by
    cases pairs.lookup arg.1 <;> simp [fieldMatches]
  cases h : ud.parameters <;>
    simp [sameStateExact, snapshot_hit_iff, parameterCell, h, fieldsMatch, List.all_eq_true,
      and_assoc, check]

/-- The two comparisons have different behavior even on a hash collision. -/
theorem defaults_class_distinction (a b : String) (h : a ≠ b)
    (v : Option Int) (hash : Nat) :
    let old := parameterCell [("width", .numeric a [1, 1] [v])]
    let new := parameterCell [("width", .numeric b [1, 1] [v])]
    let args := [("defaults", new)]
    let ud : UserData := ⟨some 3, some hash, some (parameterCell args),
      .fields [("defaults", old)]⟩
    sameStateExact ud args hash = true ∧
      sameStateExact {ud with snapshot := some (parameterCell [("defaults", old)])}
        args hash = false := by
  simp [sameStateExact, sameState, fieldsMatch, parameterCell, argumentItems,
    fieldMatches, outerClass, untyped, untypedItems, h]

/-- One Unicode scalar occupies one or two MATLAB columns. -/
theorem singleton_shape (c : Char) :
    untyped (.text (String.singleton c)) =
      .numeric "" (if c.toNat < 65536 then [1, 1] else [1, 2])
        ((utf16Units c).map (fun unit => some (Int.ofNat unit))) := by
  simp [untyped, charValues, utf16_units_exact]
  split <;> simp

theorem nested_character_code (c : Char) (kind : String) (dims : List Nat)
    (data : List (Option Int)) :
    fieldMatches (parameterCell [("x", .text (String.singleton c))])
        (parameterCell [("x", .numeric kind dims data)]) = true ↔
      dims = (if c.toNat < 65536 then [1, 1] else [1, 2]) ∧
      data = (utf16Units c).map (fun unit => some (Int.ofNat unit)) := by
  simp only [fieldMatches, decide_eq_true_eq, parameterCell, argumentItems, outerClass, untyped,
    untypedItems, MatValue.cell.injEq, CellItems.cons.injEq, MatValue.numeric.injEq]
  simp [charValues, utf16_units_exact]
  split <;> simp [eq_comm]

theorem nested_sunglasses_pair :
    fieldMatches (parameterCell [("x", .text "😎")])
      (parameterCell [("x", .numeric "double" [1, 2] [some 55357, some 56846])]) = true := by
  decide

theorem nested_sunglasses_not_scalar :
    fieldMatches (parameterCell [("x", .text "😎")])
      (parameterCell [("x", scalar "double" 128526)]) = false := by decide

theorem mixed_utf16_row :
    untyped (.text "A😎b") = .numeric "" [1, 4] [some 65, some 55357, some 56846, some 98] := by
  decide

theorem nested_uppercase_code :
    fieldMatches (parameterCell [("x", .text "A")])
      (parameterCell [("x", scalar "double" 65)]) = true := by decide

theorem nested_control_three :
    fieldMatches (parameterCell [("x", .text (String.singleton (Char.ofNat 3)))])
      (parameterCell [("x", scalar "double" 3)]) = true := by decide

theorem nested_logical_true :
    fieldMatches (parameterCell [("x", .text (String.singleton (Char.ofNat 1)))])
      (parameterCell [("x", scalar "logical" 1)]) = true := by decide

theorem nested_case_sensitive :
    fieldMatches (parameterCell [("x", .text "A")])
      (parameterCell [("x", .text "a")]) = false := by decide

theorem nested_control_two :
    fieldMatches (parameterCell [("x", .text (String.singleton (Char.ofNat 2)))])
      (parameterCell [("x", scalar "double" 2)]) = true := by decide

/-- The relaxed comparison applies only inside the saved cell. The outer
    field and the ordered snapshot still distinguish text from numbers. -/
theorem exact_character_snapshot (c : Char) (kind : String) (hash : Nat) :
    let text := MatValue.text (String.singleton c)
    let number := MatValue.numeric kind (if c.toNat < 65536 then [1, 1] else [1, 2])
      ((utf16Units c).map (fun unit => some (Int.ofNat unit)))
    let old := parameterCell [("x", text)]
    let new := parameterCell [("x", number)]
    let args := [("defaults", new)]
    let ud : UserData := ⟨some 3, some hash, some (parameterCell args),
      .fields [("defaults", old)]⟩
    fieldMatches text number = false ∧ sameStateExact ud args hash = true ∧
      sameStateExact {ud with snapshot := some (parameterCell [("defaults", old)])}
        args hash = false := by
  simp [sameStateExact, sameState, fieldsMatch, parameterCell, argumentItems,
    fieldMatches, outerClass, untyped, untypedItems, charValues, utf16_units_exact]
  split <;> simp

def saveState (library : Bool) (key : MatValue) (hash : Nat) (args : Arguments) : UserData :=
  if library then ⟨none, none, none, .fields args⟩
  else ⟨some 3, some hash, some key, .fields args⟩

theorem save_modes (key : MatValue) (hash : Nat) (fields : Arguments) :
    saveState false key hash fields = ⟨some 3, some hash, some key, .fields fields⟩ ∧
    saveState true key hash fields = ⟨none, none, none, .fields fields⟩ := ⟨rfl, rfl⟩

def saveCallback (library : Bool) (p : RawParams) (nc lc : String) (hash : Nat) : UserData :=
  let args := callback p nc lc
  saveState library (parameterCell args) hash args

theorem saved_callback_hit_iff (p q : RawParams) (a b x y : String) (k h : Nat)
    (library : Bool) :
    sameState (saveCallback library p a b k) (parameterCell (callback q x y)) h = true ↔
    library = false ∧ k = h ∧ a = x ∧ b = y ∧ p = q := by
  cases p
  cases q
  cases library <;> simp [saveCallback, saveState, sameState, parameterCell, argumentItems,
    callback, scalar, and_assoc, and_left_comm, and_comm]

def invalidate (ud : UserData) : UserData :=
  match ud.parameters with
  | .missing => ud
  | _ => {ud with state := none}

theorem invalidate_contract (ud : UserData) :
    (ud.parameters = .missing → invalidate ud = ud) ∧
    (ud.parameters ≠ .missing → invalidate ud = {ud with state := none} ∧
      ∀ key hash, sameState (invalidate ud) key hash = false) := by
  cases h : ud.parameters <;> simp [invalidate, h, sameState]

/-- Inputs to the empty-mask validation loop. A failed eval_param is distinct
    from evaluating a nonempty expression to a nonempty value. -/
inductive MaskError where
  | evaluation
  | unexpectedEmpty

structure MaskRead where
  empty : Bool
  evaluated : Bool
  hasExpression : Bool
  evaluatedEmpty : Option Bool

def validateRead (r : MaskRead) : Option MaskError :=
  if r.empty && r.evaluated && r.hasExpression then
    match r.evaluatedEmpty with
    | none => some .evaluation
    | some false => some .unexpectedEmpty
    | some true => none
  else none

theorem validation_paths (r : MaskRead) :
    (r.empty = false ∨ r.evaluated = false ∨ r.hasExpression = false →
      validateRead r = none) ∧
    (r.empty = true → r.evaluated = true → r.hasExpression = true →
      (r.evaluatedEmpty = none → validateRead r = some .evaluation) ∧
      (r.evaluatedEmpty = some false → validateRead r = some .unexpectedEmpty) ∧
      (r.evaluatedEmpty = some true → validateRead r = none)) := by
  rcases r with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d with
  | none => simp [validateRead]
  | some v => cases v <;> simp [validateRead]

def probe (reads : List MaskRead) (ud : UserData) (key : MatValue) (hash : Nat) :
    Except MaskError Bool :=
  match reads.findSome? validateRead with
  | some e => .error e
  | none => .ok (sameState ud key hash)

theorem validation_priority (reads : List MaskRead) (ud : UserData) (key : MatValue)
    (hash : Nat) :
    (∀ e, reads.findSome? validateRead = some e → probe reads ud key hash = .error e) ∧
    (reads.findSome? validateRead = none → probe reads ud key hash =
      .ok (decide (ud.version = some 3 ∧ ud.state = some hash ∧ ud.snapshot = some key))) := by
  exact ⟨fun e h => by simp [probe, h], fun h => by simp [probe, h, sameState]⟩

/-- A depth-one search has already restricted candidates to blocks with this name.
    Source matching is the result of the editor's normalized strcmpi. -/
def directHandles (parent : String) (hits : List (String × Nat)) : List Nat :=
  ((hits.filter (fun hit => hit.1 == parent)).map Prod.snd).eraseDups

inductive Reuse where
  | add
  | update (handle : Nat)
  | forced (handle : Nat)
  | replace (handle : Nat)
  | multiple

def reuseBlock (parent : String) (hits : List (String × Nat)) (matchesRef : Nat → Bool)
    (force : Bool) : Reuse :=
  match directHandles parent hits with
  | [] => .add
  | [h] => if matchesRef h then .update h else if force then .forced h else .replace h
  | _ => .multiple

theorem direct_filter (parent : String) (hits : List (String × Nat)) :
    directHandles parent hits =
      (hits.filterMap (fun hit => if hit.1 = parent then some hit.2 else none)).eraseDups := by
  unfold directHandles
  congr 1
  induction hits with
  | nil => rfl
  | cons a tail ih =>
    by_cases h : a.1 = parent <;> simp [h, ih]

theorem reuse_paths (parent : String) (hits : List (String × Nat))
    (matchesRef : Nat → Bool) (force : Bool) :
    (directHandles parent hits = [] → reuseBlock parent hits matchesRef force = .add) ∧
    (∀ h, directHandles parent hits = [h] →
      (matchesRef h = true → reuseBlock parent hits matchesRef force = .update h) ∧
      (matchesRef h = false → reuseBlock parent hits matchesRef true = .forced h) ∧
      (matchesRef h = false → reuseBlock parent hits matchesRef false = .replace h)) ∧
    (∀ a b rest, directHandles parent hits = a :: b :: rest →
      reuseBlock parent hits matchesRef force = .multiple) := by
  refine ⟨fun h => by simp [reuseBlock, h], ?_, fun a b rest h => by simp [reuseBlock, h]⟩
  intro k h
  cases e : matchesRef k <;> simp [reuseBlock, h, e]

inductive DrawResult where
  | validation (error : MaskError)
  | cached
  | wrongMask
  | mungeError
  | tooFewInputs
  | redrawError
  | generated (lanes : Nat) (latency : Int)

/-- The two nonempty scalar arguments need no re-evaluation. Reads can also
    describe an earlier validation failure before entering the resolved domain.
    The editor flag includes delete/child/wiring/cleanup failures after expiry. -/
structure DrawContext where
  reads : List MaskRead
  saved : UserData
  hash : Nat
  mask : String
  library : Bool
  mungeFailed : Bool
  editorFailed : Bool

def request (ctx : DrawContext) (p : RawParams) (nc lc : String) : Except MaskError Bool :=
  probe ctx.reads ctx.saved (parameterCell (callback p nc lc)) ctx.hash

def redraw (ctx : DrawContext) (p : RawParams) (nc lc : String) : DrawResult × UserData :=
  match request ctx p nc lc with
  | .error e => (.validation e, ctx.saved)
  | .ok true => (.cached, ctx.saved)
  | .ok false =>
    if ctx.mask ≠ "partial_delay" then (.wrongMask, ctx.saved)
    else if !ctx.library && ctx.mungeFailed then (.mungeError, ctx.saved)
    else if p.lanes < 2 then (.tooFewInputs, ctx.saved)
    else if ctx.editorFailed then (.redrawError, invalidate ctx.saved)
    else (.generated p.lanes.toNat p.latency, saveCallback ctx.library p nc lc ctx.hash)

theorem request_identity (ctx : DrawContext) (p : RawParams) (nc lc : String) :
    request ctx p nc lc = .ok true ↔ ctx.reads.findSome? validateRead = none ∧
      ctx.saved.version = some 3 ∧ ctx.saved.state = some ctx.hash ∧
      ctx.saved.snapshot = some (.cell [1, 4] (.cons (.text "n_inputs")
        (.cons (.numeric nc [1, 1] [some p.lanes]) (.cons (.text "mux_latency")
          (.cons (.numeric lc [1, 1] [some p.latency]) .nil))))) := by
  cases h : ctx.reads.findSome? validateRead <;>
    simp [request, probe, h, snapshot_hit_iff, (callback_arguments p nc lc).1]

theorem redraw_priority (ctx : DrawContext) (p : RawParams) (nc lc : String) :
    (∀ e, request ctx p nc lc = .error e →
      redraw ctx p nc lc = (.validation e, ctx.saved)) ∧
    (request ctx p nc lc = .ok true → redraw ctx p nc lc = (.cached, ctx.saved)) ∧
    (request ctx p nc lc = .ok false → ctx.mask ≠ "partial_delay" →
      redraw ctx p nc lc = (.wrongMask, ctx.saved)) ∧
    (request ctx p nc lc = .ok false → ctx.mask = "partial_delay" →
      ctx.library = false → ctx.mungeFailed = true →
      redraw ctx p nc lc = (.mungeError, ctx.saved)) := by
  refine ⟨fun e h => ?_, fun h => ?_, fun h m => ?_, fun h m l f => ?_⟩ <;> simp_all [redraw]

theorem redraw_miss (ctx : DrawContext) (p : RawParams) (nc lc : String)
    (miss : request ctx p nc lc = .ok false) (mask : ctx.mask = "partial_delay")
    (ok : ctx.library = true ∨ ctx.mungeFailed = false) :
    (p.lanes < 2 → redraw ctx p nc lc = (.tooFewInputs, ctx.saved)) ∧
    (2 ≤ p.lanes → ctx.editorFailed = true →
      redraw ctx p nc lc = (.redrawError, invalidate ctx.saved)) ∧
    (2 ≤ p.lanes → ctx.editorFailed = false →
      redraw ctx p nc lc = (.generated p.lanes.toNat p.latency,
        saveCallback ctx.library p nc lc ctx.hash)) := by
  have h : (!ctx.library && ctx.mungeFailed) = false := by
    rcases ok with h | h <;> simp [h]
  simp only [redraw, miss, mask, ne_eq, not_true_eq_false, h, Bool.false_eq_true,
    ite_false]
  refine ⟨fun hn => ?_, fun hn he => ?_, fun hn he => ?_⟩
  · simp [hn]
  · simp [he, show ¬ p.lanes < 2 by omega]
  · simp [he, show ¬ p.lanes < 2 by omega]

theorem erased_values (k : String) (d : List Nat) (x : List (Option Int)) (s : String)
    (xs : CellItems) :
    untyped (.numeric k d x) = .numeric "" d x ∧
    untyped (.text s) = .numeric "" (if s.isEmpty then [0, 0] else [1, (s.toList.flatMap utf16Units).length])
      ((s.toList.flatMap utf16Units).map (fun unit => some (Int.ofNat unit))) ∧
    untyped (.cell d xs) = .cell d (untypedItems xs) ∧ untypedItems .nil = .nil ∧
    ∀ v, untypedItems (.cons v xs) = .cons (untyped v) (untypedItems xs) := by
  simp [untyped, untypedItems, charValues]

theorem saved_fields (p : RawParams) (nc lc : String) (hash : Nat) :
    saveCallback false p nc lc hash =
      ⟨some 3, some hash, some (parameterCell (callback p nc lc)),
        .fields [("n_inputs", scalar nc p.lanes), ("mux_latency", scalar lc p.latency)]⟩ ∧
    saveCallback true p nc lc hash =
      ⟨none, none, none,
        .fields [("n_inputs", scalar nc p.lanes), ("mux_latency", scalar lc p.latency)]⟩ :=
  ⟨rfl, rfl⟩

theorem callback_ignores_fields (p : RawParams) (nc lc : String) (hash : Nat) :
    let args := callback p nc lc
    let ud : UserData := ⟨some 3, some hash, some (parameterCell args), .missing⟩
    sameState ud (parameterCell args) hash = true ∧ sameStateExact ud args hash = false := by
  simp [sameStateExact, fieldsMatch, sameState]

theorem ordered_key_iff (args saved : Arguments) :
    parameterCell args = parameterCell saved ↔ args = saved := by
  have injective (a b : Arguments) : argumentItems a = argumentItems b → a = b := by
    induction a generalizing b with
    | nil => cases b <;> simp [argumentItems]
    | cons pair tail ih =>
      rcases pair with ⟨k, v⟩
      cases b with
      | nil => simp [argumentItems]
      | cons pair rest =>
        rcases pair with ⟨k', v'⟩
        simp only [argumentItems, CellItems.cons.injEq, MatValue.text.injEq]
        rintro ⟨rfl, rfl, e⟩
        rw [ih rest e]
  constructor
  · intro h
    exact injective args saved (MatValue.cell.inj h).2
  · exact congrArg parameterCell

theorem field_class_partition (k : String) (dims : List Nat) (data : List (Option Int))
    (row : String) (items : CellItems) :
    outerClass (.numeric k dims data) = some (some k) ∧
    outerClass (.text row) = some none ∧ outerClass (.cell dims items) = none :=
  ⟨rfl, rfl, rfl⟩

theorem argument_order (name : String) (v : MatValue) (rest : Arguments) :
    argumentItems [] = .nil ∧
    argumentItems ((name, v) :: rest) = .cons (.text name) (.cons v (argumentItems rest)) ∧
    parameterCell rest = .cell [1, 2 * rest.length] (argumentItems rest) := ⟨rfl, rfl, rfl⟩

theorem resolved_request (ctx : DrawContext) (p : RawParams) (nc lc : String) :
    request ctx p nc lc =
      match ctx.reads.findSome? validateRead with
      | some e => .error e
      | none => .ok (decide (ctx.saved.version = some 3 ∧ ctx.saved.state = some ctx.hash ∧
          ctx.saved.snapshot = some (parameterCell (callback p nc lc)))) := by
  cases h : ctx.reads.findSome? validateRead <;> simp [request, probe, h, sameState]

/-- Composition through the actual initializer, including when the two hashes
    coincide. No condition on the mask, lane count or child editor is needed. -/
theorem redraw_cached_iff (ctx : DrawContext) (p q : RawParams) (a b x y : String)
    (hash : Nat) (wasLibrary : Bool)
    (saved : ctx.saved = saveCallback wasLibrary p a b hash) :
    (redraw ctx q x y).1 = .cached ↔
      ctx.reads.findSome? validateRead = none ∧ wasLibrary = false ∧
      hash = ctx.hash ∧ a = x ∧ b = y ∧ p = q := by
  have cached : (redraw ctx q x y).1 = .cached ↔ request ctx q x y = .ok true := by
    unfold redraw
    cases request ctx q x y with
    | error e => simp
    | ok v =>
      cases v
      · simp
        repeat' split
        all_goals simp
      · simp
  rw [cached]
  cases h : ctx.reads.findSome? validateRead <;>
    simp [request, probe, h, saved, saved_callback_hit_iff]

theorem failed_redraw_expires (ctx : DrawContext) (p : RawParams) (nc lc : String)
    (miss : request ctx p nc lc = .ok false) (mask : ctx.mask = "partial_delay")
    (ok : ctx.library = true ∨ ctx.mungeFailed = false)
    (hn : 2 ≤ p.lanes) (failure : ctx.editorFailed = true)
    (fields : ctx.saved.parameters ≠ .missing) :
    (redraw ctx p nc lc).1 = .redrawError ∧
    (redraw ctx p nc lc).2 = {ctx.saved with state := none} ∧
    ∀ key hash, sameState (redraw ctx p nc lc).2 key hash = false := by
  rw [(redraw_miss ctx p nc lc miss mask ok).2.1 hn failure]
  exact ⟨rfl, (invalidate_contract ctx.saved).2 fields⟩

end CasperLean.PartialDelayProg
