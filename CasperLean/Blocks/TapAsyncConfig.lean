import Std

/-! The signed tap fields are the results of validated double conversion.
Physical bus widths are explicit interface inputs. -/
namespace CasperLean.TapAsync

structure RawConfig where
  thisTap : Int
  totalTaps : Int
  pfbBits : Int
  simulBits : Int
  dataWidth : Int
  dinWidth : Int
  coeffWidth : Int
  coeffBusWidth : Int
  tapsWidth : Int
  multLatency : Int
  bramLatency : Int
  fwidth : Int
  debugMode : Bool
  useHDL : Bool
  useEmbedded : Bool
  async : Bool
  deriving DecidableEq, Repr

/-- Resolved positive-integer guard after total_taps and this_tap validation. -/
def sourceRejects (thisTap totalTaps : Int) : Bool :=
  decide (thisTap ≤ 0 ∨ totalTaps ≤ thisTap)

theorem source_rejection_iff (i t : Int) :
    sourceRejects i t = true ↔ i ≤ 0 ∨ t ≤ i := by simp [sourceRejects]

theorem source_acceptance_iff (i t : Int) :
    sourceRejects i t = false ↔ 0 < i ∧ i < t := by
  simp [sourceRejects, Int.not_le]

inductive TopologyAction where
  | keepFirst
  | removePrior
  | addPrior
  | keepPrior
  deriving DecidableEq, Repr

/-- Presence describes the prior topology. Interior redraws always rewire tapcat. -/
def topologyAction (thisTap : Int) (tapsInExists : Bool) : TopologyAction :=
  if 1 < thisTap then
    if tapsInExists then .keepPrior else .addPrior
  else if tapsInExists then .removePrior else .keepFirst

theorem topology_partition (i : Int) (present : Bool) :
    (i ≤ 1 ∧ present = false ∧ topologyAction i present = .keepFirst) ∨
    (i ≤ 1 ∧ present = true ∧ topologyAction i present = .removePrior) ∨
    (1 < i ∧ present = false ∧ topologyAction i present = .addPrior) ∨
    (1 < i ∧ present = true ∧ topologyAction i present = .keepPrior) := by
  by_cases hi : 1 < i
  · cases present <;> simp [topologyAction, hi]
  · have hle : i ≤ 1 := by omega
    cases present <;> simp [topologyAction, hi, hle]

inductive InitDecision where
  | cached
  | maskError
  | tapError
  | configure (action : TopologyAction)
  deriving DecidableEq, Repr

/-- Projection after successful argument evaluation and geometry completion. -/
def initDecision (cached maskMatches tapsInExists : Bool) (r : RawConfig) : InitDecision :=
  if !maskMatches then .maskError
  else if sourceRejects r.thisTap r.totalTaps then .tapError
  else if cached then .cached
  else .configure (topologyAction r.thisTap tapsInExists)

theorem mask_precedes_guard (cache present : Bool) (r : RawConfig) :
    initDecision cache false present r = .maskError := rfl

theorem guard_precedes_topology (cache present : Bool) (r : RawConfig)
    (h : r.thisTap ≤ 0 ∨ r.totalTaps ≤ r.thisTap) :
    initDecision cache true present r = .tapError := by
  simp [initDecision, sourceRejects, h]

theorem accepted_topology (present : Bool) (r : RawConfig)
    (hi : 0 < r.thisTap) (ht : r.thisTap < r.totalTaps) :
    initDecision false true present r = .configure (topologyAction r.thisTap present) := by
  simp [initDecision, sourceRejects, Int.not_le.mpr hi, Int.not_le.mpr ht]

theorem initialization_partition (cache mask present : Bool) (r : RawConfig) :
    initDecision cache mask present r =
      if mask = false then .maskError
      else if r.thisTap ≤ 0 ∨ r.totalTaps ≤ r.thisTap then .tapError
      else if cache then .cached else .configure (topologyAction r.thisTap present) := by
  cases mask <;> simp [initDecision, sourceRejects]

/-- Exactly string `on` chooses the unsigned debug branch in the source. -/
def debugFromString (s : String) : Bool := s == "on"

theorem debug_string_partition (s : String) :
    (debugFromString s = true ↔ s = "on") ∧
    (debugFromString s = false ↔ s ≠ "on") := by simp [debugFromString]

/-- Positive physical widths and nonnegative latencies for represented primitives.
K=0 gives a represented one-cell memory; vendor zero-width Counter legality is separate.
The two equal Slice widths must fit the exact integer budget of bus_expand. -/
def RawConfig.Operational (r : RawConfig) : Prop :=
  0 < r.thisTap ∧ r.thisTap < r.totalTaps ∧
  0 < r.dataWidth ∧ 2 * r.dataWidth ≤ r.dinWidth ∧
  0 < r.coeffWidth ∧ r.coeffWidth < r.coeffBusWidth ∧
  (1 < r.thisTap → 0 < r.tapsWidth) ∧
  r.simulBits ≤ r.pfbBits ∧ 0 ≤ r.multLatency ∧ 0 ≤ r.bramLatency ∧ 2 * r.dataWidth ≤ 9007199254740992

instance (r : RawConfig) : Decidable r.Operational :=
  inferInstanceAs (Decidable (0 < r.thisTap ∧ r.thisTap < r.totalTaps ∧
    0 < r.dataWidth ∧ 2 * r.dataWidth ≤ r.dinWidth ∧
    0 < r.coeffWidth ∧ r.coeffWidth < r.coeffBusWidth ∧
    (1 < r.thisTap → 0 < r.tapsWidth) ∧
    r.simulBits ≤ r.pfbBits ∧ 0 ≤ r.multLatency ∧ 0 ≤ r.bramLatency ∧ 2 * r.dataWidth ≤ 9007199254740992))

structure Config where
  raw : RawConfig
  legal : raw.Operational
  deriving DecidableEq

inductive Resolution where
  | sourceError
  | unresolvedPrimitiveDomain
  | ready (config : Config)

/-- Source error takes priority over downstream bit-width/latency classification. -/
def resolve (r : RawConfig) : Resolution :=
  if sourceRejects r.thisTap r.totalTaps then .sourceError
  else if h : r.Operational then .ready ⟨r, h⟩ else .unresolvedPrimitiveDomain

theorem resolution_partition (r : RawConfig) :
    (sourceRejects r.thisTap r.totalTaps = true ∧ resolve r = .sourceError) ∨
    (sourceRejects r.thisTap r.totalTaps = false ∧ ¬r.Operational ∧
      resolve r = .unresolvedPrimitiveDomain) ∨
    (∃ c, c.raw = r ∧ resolve r = .ready c) := by
  cases hg : sourceRejects r.thisTap r.totalTaps
  · by_cases hl : r.Operational
    · exact Or.inr (Or.inr ⟨⟨r, hl⟩, rfl, by simp [resolve, hg, hl]⟩)
    · exact Or.inr (Or.inl ⟨rfl, hl, by simp [resolve, hg, hl]⟩)
  · exact Or.inl ⟨rfl, by simp [resolve, hg]⟩

theorem resolve_ready (c : Config) : resolve c.raw = .ready c := by
  have h := c.legal
  have hg : sourceRejects c.raw.thisTap c.raw.totalTaps = false :=
    (source_acceptance_iff _ _).2 ⟨h.1, h.2.1⟩
  cases c
  simp_all [resolve]

theorem ready_iff (r : RawConfig) : (∃ c, resolve r = .ready c) ↔ r.Operational := by
  constructor
  · intro ⟨c, hc⟩
    unfold resolve at hc
    split at hc
    · contradiction
    · split at hc
      · assumption
      · contradiction
  · intro h
    exact ⟨⟨r, h⟩, resolve_ready ⟨r, h⟩⟩

theorem source_error_priority (r : RawConfig)
    (h : r.thisTap ≤ 0 ∨ r.totalTaps ≤ r.thisTap) : resolve r = .sourceError := by
  simp [resolve, sourceRejects, h]

namespace Config

def interior (c : Config) : Bool := decide (1 < c.raw.thisTap)
def dataWidth (c : Config) : Nat := c.raw.dataWidth.toNat
def dinWidth (c : Config) : Nat := c.raw.dinWidth.toNat
def coeffWidth (c : Config) : Nat := c.raw.coeffWidth.toNat
def coeffBusWidth (c : Config) : Nat := c.raw.coeffBusWidth.toNat
def coeffOutWidth (c : Config) : Nat := c.coeffBusWidth - c.coeffWidth
def tapsWidth (c : Config) : Nat := if c.interior then c.raw.tapsWidth.toNat else 0
def multLatency (c : Config) : Nat := c.raw.multLatency.toNat
def bramLatency (c : Config) : Nat := c.raw.bramLatency.toNat
def addressWidth (c : Config) : Nat := (c.raw.pfbBits - c.raw.simulBits).toNat
def capacity (c : Config) : Nat := 2 ^ c.addressWidth
def remainingTaps (c : Config) : Nat := (c.raw.totalTaps - c.raw.thisTap).toNat
def alignmentLatency (c : Config) : Nat := c.bramLatency * c.remainingTaps
def latency (c : Config) : Nat := c.multLatency + c.alignmentLatency
def productWidth (c : Config) : Nat := c.dataWidth + c.coeffWidth
def productBinPt (c : Config) : Nat :=
  if c.raw.debugMode then 0 else (c.dataWidth - 1) + (c.coeffWidth - 1)
def tapsOutWidth (c : Config) : Nat := 2 * c.productWidth + c.tapsWidth

theorem dimensions (c : Config) :
    0 < c.dataWidth ∧ 2 * c.dataWidth ≤ c.dinWidth ∧
    0 < c.coeffWidth ∧ c.coeffWidth < c.coeffBusWidth ∧
    0 < c.remainingTaps := by
  have h := c.legal
  unfold RawConfig.Operational at h
  unfold dataWidth dinWidth coeffWidth coeffBusWidth remainingTaps
  omega

theorem capacity_pos (c : Config) : 0 < c.capacity := by
  unfold capacity
  exact Nat.two_pow_pos _

theorem width_bounds (c : Config) :
    0 < c.dinWidth ∧ 0 < c.coeffOutWidth ∧ 0 < c.productWidth ∧
    0 < c.tapsOutWidth := by
  have h := c.dimensions
  unfold tapsOutWidth coeffOutWidth productWidth
  omega

theorem interior_width_positive (c : Config) (h : c.interior = true) : 0 < c.tapsWidth := by
  have hi : 1 < c.raw.thisTap := by simpa [interior] using h
  have hp := c.legal.2.2.2.2.2.2.1 hi
  simp only [tapsWidth, h, ↓reduceIte]
  omega

theorem first_width_zero (c : Config) (h : c.interior = false) : c.tapsWidth = 0 := by
  simp [tapsWidth, h]

theorem product_scale (c : Config) :
    (c.productBinPt : Int) = if c.raw.debugMode then 0
      else c.raw.dataWidth + c.raw.coeffWidth - 2 := by
  have h := c.legal
  unfold RawConfig.Operational at h
  unfold productBinPt dataWidth coeffWidth
  cases c.raw.debugMode <;> simp <;> omega

theorem depth_one (c : Config) (h : c.raw.pfbBits = c.raw.simulBits) : c.capacity = 1 := by
  simp [capacity, addressWidth, h]

theorem latency_decomposition (c : Config) :
    c.latency = c.multLatency + c.bramLatency * c.remainingTaps := rfl

/-- Implementation flags, async, and fwidth have no numerical-domain effect. -/
def withFlags (c : Config) (hdl embedded async : Bool) (fwidth : Int) : Config :=
  ⟨{c.raw with useHDL := hdl, useEmbedded := embedded, async := async, fwidth := fwidth}, c.legal⟩

theorem flags_preserve_domain (c : Config) (h e a : Bool) (f : Int) :
    (c.withFlags h e a f).raw.Operational := (c.withFlags h e a f).legal

theorem flags_preserve_dimensions (c : Config) (h e a : Bool) (f : Int) :
    (c.withFlags h e a f).dinWidth = c.dinWidth ∧
    (c.withFlags h e a f).capacity = c.capacity ∧
    (c.withFlags h e a f).latency = c.latency ∧
    (c.withFlags h e a f).tapsOutWidth = c.tapsOutWidth := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end Config

/-- All mask values; actual port widths use the usual two-word data and coefficient buses. -/
def maskDefaults : RawConfig :=
  ⟨1, 2, 5, 1, 8, 16, 8, 16, 0, 2, 3, 1, false, true, false, true⟩

/-- Only the draw version is supplied as an initializer default. -/
def initializerDefaults : List (String × Int) := [("block_version", 7)]

def defaultConfig : Config := ⟨maskDefaults, by decide⟩

theorem mask_defaults_resolve : resolve maskDefaults = .ready defaultConfig :=
  resolve_ready defaultConfig

theorem initializer_version : initializerDefaults = [("block_version", 7)] := rfl

/-- Any signed tap pair admitted by the real guard, any nonnegative address width,
positive data/coefficient/tail widths, wider data buses, both arithmetic modes and flags.
The supplied taps width is ignored by a first tap and positive for an interior tap. -/
def standardConfig (i t : Int) (hi : 0 < i) (ht : i < t)
    (a c inputExtra coeffTailPred tapsPred k m b : Nat)
    (bound : 2 * (a+1) ≤ 9007199254740992) (simul fwidth : Int) (debug hdl embedded async : Bool) : Config :=
  { raw := ⟨i, t, simul + (k : Int), simul,
      (a : Int)+1, 2*((a : Int)+1)+(inputExtra : Int),
      (c : Int)+1, (c : Int)+1+((coeffTailPred : Int)+1),
      (tapsPred : Int)+1, m, b, fwidth, debug, hdl, embedded, async⟩
    legal := by unfold RawConfig.Operational; dsimp; omega }

theorem parameterized_resolves (i t : Int) (hi : 0 < i) (ht : i < t)
    (a c w r s k m b : Nat) (bound : 2 * (a+1) ≤ 9007199254740992) (simul f : Int) (debug h e async : Bool) :
    resolve (standardConfig i t hi ht a c w r s k m b bound simul f debug h e async).raw =
      .ready (standardConfig i t hi ht a c w r s k m b bound simul f debug h e async) :=
  resolve_ready _

theorem nonpositive_tap_or_total_rejected (r : RawConfig)
    (bad : r.thisTap ≤ 0 ∨ r.totalTaps ≤ 0) (cache present : Bool) :
    resolve r = .sourceError ∧ initDecision cache true present r = .tapError :=
  ⟨source_error_priority r (by omega), guard_precedes_topology cache present r (by omega)⟩

theorem mask_default_fields :
    maskDefaults = ⟨1, 2, 5, 1, 8, 16, 8, 16, 0, 2, 3, 1, false, true, false, true⟩ := rfl

theorem geometry_exact (c : Config) :
    c.capacity = 2 ^ (c.raw.pfbBits - c.raw.simulBits).toNat ∧
    c.bramLatency = c.raw.bramLatency.toNat ∧
    c.alignmentLatency = c.raw.bramLatency.toNat * (c.raw.totalTaps - c.raw.thisTap).toNat ∧
    2 * c.dataWidth ≤ 9007199254740992 ∧ 0 < c.raw.thisTap ∧ c.raw.thisTap < c.raw.totalTaps := by
  have h := c.legal
  unfold RawConfig.Operational at h
  exact ⟨rfl,rfl,rfl,by unfold Config.dataWidth; omega,by omega,by omega⟩

theorem zero_tap_rejected_before_bad_width :
    resolve {maskDefaults with thisTap := 0, dataWidth := -1} = .sourceError := rfl

theorem equal_endpoint_rejected :
    resolve {maskDefaults with thisTap := 2} = .sourceError := rfl

theorem negative_latency_unresolved :
    resolve {maskDefaults with multLatency := -1} = .unresolvedPrimitiveDomain := rfl

theorem zero_data_width_unresolved :
    resolve {maskDefaults with dataWidth := 0} = .unresolvedPrimitiveDomain := rfl

theorem zero_coefficient_tail_unresolved :
    resolve {maskDefaults with coeffBusWidth := 8} = .unresolvedPrimitiveDomain := rfl

theorem negative_address_width_unresolved :
    resolve {maskDefaults with pfbBits := 0} = .unresolvedPrimitiveDomain := rfl

theorem wider_input_supported :
    ({maskDefaults with dinWidth := 17} : RawConfig).Operational := by decide

theorem zero_latencies_supported :
    ({maskDefaults with multLatency := 0, bramLatency := 0} : RawConfig).Operational := by decide

theorem one_cell_supported :
    ({maskDefaults with pfbBits := 1} : RawConfig).Operational := by decide

end CasperLean.TapAsync

namespace CasperLean.TapAsync.Mask

/-- Canonical evaluated components. Finite rationals denote the exact
represented value, including fractions. NaNs compare equal only in isequaln. -/
inductive Part where
  | finite (value : Rat)
  | nan
  | posInf
  | negInf
  deriving DecidableEq, Repr

abbrev Number := Part × Part

def real (x : Int) : Number := (.finite x,.finite 0)

/-- Shape is MATLAB size, with at least two axes. Arrays carry column-major
(real,imaginary) pairs, so complex zero imaginary parts are value equal to
real ones. The storage flag matters separately to validateattributes. -/
inductive Value where
  | array (cls : String) (shape : List Nat) (complexStorage : Bool) (xs : List Number)
  | cell (shape : List Nat) (items : Value)
  | cons (head tail : Value)
  | nil
  deriving DecidableEq, Repr

def scalar (cls : String) (n : Int) := Value.array cls [1,1] false [real n]
def num (n : Int) := scalar "double" n
def empty := Value.array "double" [0,0] false []
def nan := Value.array "double" [1,1] false [(.nan,.finite 0)]

def units (c : Char) : List Nat :=
  if c.toNat < 65536 then [c.toNat]
  else [55296 + (c.toNat-65536)/1024,56320 + (c.toNat-65536)%1024]

def chars (s : String) : Value :=
  let codes := s.toList.flatMap units
  .array "char" (if codes.isEmpty then [0,0] else [1,codes.length]) false
    (codes.map fun c => real (Int.ofNat c))

def row (xs : List Value) : Value :=
  .cell (if xs.isEmpty then [0,0] else [1,xs.length]) (xs.foldr Value.cons .nil)

def classes : List String :=
  ["double","single","int8","uint8","int16","uint16","int32","uint32","int64","uint64","logical"]

/-- Unrestricted numeric/char comparison for isequal(n), class-sensitive
comparison at every array leaf for same_values. Cells retain their shapes. -/
def canonical (typed : Bool) : Value → Value
  | .array k dims _ xs =>
    .array (if !typed && (classes.contains k || k == "char") then "double" else k) dims false xs
  | .cell dims xs => .cell dims (canonical typed xs)
  | .cons x xs => .cons (canonical typed x) (canonical typed xs)
  | .nil => .nil

def hasNaN : Value → Bool
  | .array _ _ _ xs => xs.any fun x => x.1 == .nan || x.2 == .nan
  | .cell _ xs => hasNaN xs
  | .cons x xs => hasNaN x || hasNaN xs
  | .nil => false

def isequaln (a b : Value) := decide (canonical false a = canonical false b)
def isequal (a b : Value) := isequaln a b && !hasNaN a
def sameValues (a b : Value) := decide (canonical true a = canonical true b)

theorem typed_leaf (a b : String) (s t : List Nat) (c d : Bool) (x y : List Number) :
    sameValues (.array a s c x) (.array b t d y) = true ↔ a = b ∧ s = t ∧ x = y := by
  simp [sameValues,canonical]

theorem typed_cell (s t : List Nat) (x y xs ys : Value) :
    sameValues (.cell s (.cons x xs)) (.cell t (.cons y ys)) = true ↔
    s = t ∧ sameValues x y = true ∧ sameValues xs ys = true := by
  simp [sameValues,canonical]

theorem cross_class (a b : String) (s t : List Nat) (c d : Bool) (x y : List Number)
    (ha : a ∈ ["double","single","int8","uint8","int16","uint16","int32","uint32","int64","uint64","logical","char"])
    (hb : b ∈ ["double","single","int8","uint8","int16","uint16","int32","uint32","int64","uint64","logical","char"]) :
    isequaln (.array a s c x) (.array b t d y) = true ↔ s = t ∧ x = y := by
  have h (k : String) (hk : k ∈ classes ++ ["char"]) : k ∈ classes ∨ k = "char" := by
    simpa using hk
  simp [isequaln,canonical,h a ha,h b hb]

theorem char_units (c : Char) :
    units c = if c.toNat ≤ 65535 then [c.toNat] else
      [0xd800 + (c.toNat-0x10000)/1024,0xdc00 + (c.toNat-0x10000)%1024] := by
  unfold units
  split <;> split <;> first | rfl | omega

theorem equality_boundaries :
    chars "A😀" = .array "char" [1,3] false [real 65,real 55357,real 56832] ∧
    isequal (chars "A") (num 65) = true ∧ isequal (chars "") empty = true ∧
    isequal empty (.array "double" [1,0] false []) = false ∧
    isequal (scalar "logical" 1) (num 1) = true ∧
    isequal (num 3) (.array "uint64" [1,1] true [real 3]) = true ∧
    isequal (num 3) (.array "double" [1,1] true [(.finite 3,.finite 1)]) = false ∧
    isequal (row [nan]) (row [nan]) = false ∧ isequaln (row [nan]) (row [nan]) = true ∧
    sameValues (row [row [num 1]]) (row [row [scalar "logical" 1]]) = false ∧
    sameValues (row [row [nan]]) (row [row [nan]]) = true ∧
    sameValues (num 1) (.array "double" [1,1] true [real 1]) = true ∧
    isequal (row [num 1]) (num 1) = false := by decide +kernel

abbrev Args := List (String × Value)

def encode (args : Args) := row (args.flatMap fun (k,v) => [chars k,v])

/-- Scan both channels to the end. The first direct hit wins, even after
defaults. A miss in the first defaults cell masks every later defaults cell. -/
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

def entries (xs : Args) := xs.foldr (fun (k,v) tail => Value.cons (chars k) (.cons v tail)) .nil
def getVar (key : String) (args : Args) :=
  let hits := scan (chars key) (entries args)
  (hits.1.or hits.2).getD nan

theorem lookup_step (key name : Value) (dims : List Nat) (items rest : Value) :
    scan key (.cons name (.cons (.cell dims items) rest)) =
      (if name = key then some (.cell dims items) else (scan key rest).1,
       if name = chars "defaults" then (scan key items).1.or (scan key items).2
       else (scan key rest).2) := rfl

theorem direct_traversal (key : String) (xs : Args) :
    (scan (chars key) (entries xs)).1 =
      (xs.find? fun p => decide (chars p.1 = chars key)).map Prod.snd := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨k,v⟩
    rw [List.find?_cons]
    cases v <;> change (if chars k = chars key then some _ else (scan (chars key) (entries xs)).1) = _
    all_goals rw [ih]; by_cases h : chars k = chars key <;> simp [h]

theorem lookup_contract :
    getVar "x" [("y",chars "x"),("x",num 2),("x",num 3)] = num 2 ∧
    getVar "x" [("X",num 0),("defaults",encode [("a",num 5),("defaults",
      encode [("z",num 0),("w",num 6),("x",num 7)])])] = num 7 ∧
    getVar "x" [("defaults",encode [("y",num 0)]),("defaults",encode [("x",num 5)])] = nan ∧
    getVar "x" [("y",chars "defaults"),("defaults",encode [("x",num 1)]),("x",num 2)] = num 2 ∧
    getVar "x" [] = .array "double" [1,1] false [(.nan,.finite 0)] := by decide +kernel

def defaults : Args := initializerDefaults.map (fun (k,v) => (k,num v))
def withDefaults (args : Args) : Args := ("defaults",encode defaults) :: args

def callbackArgs (i p c t w m b s f h u a debug : Value) : Args :=
  [("this_tap",i),("pfb_bits",p),("coeff_bits",c),("total_taps",t),("data_in_bits",w),
   ("mult_latency",m),("bram_latency",b),("simul_bits",s),("fwidth",f),
   ("use_hdl",h),("use_embedded",u),("async",a),("debug_mode",debug)]

def libraryArgs := callbackArgs (num 1) (num 5) (num 8) (num 2) (num 8) (num 2) (num 3)
  (num 1) (num 1) (chars "on") (chars "off") (chars "on") (chars "off")

theorem callback_contract (i p c t w m b s f h u a debug : Value) :
    withDefaults (callbackArgs i p c t w m b s f h u a debug) =
      [("defaults",row [chars "block_version",num 7]),("this_tap",i),("pfb_bits",p),
       ("coeff_bits",c),("total_taps",t),("data_in_bits",w),("mult_latency",m),
       ("bram_latency",b),("simul_bits",s),("fwidth",f),("use_hdl",h),("use_embedded",u),
       ("async",a),("debug_mode",debug)] ∧
    libraryArgs = callbackArgs (num 1) (num 5) (num 8) (num 2) (num 8) (num 2) (num 3)
      (num 1) (num 1) (chars "on") (chars "off") (chars "on") (chars "off") := ⟨rfl,rfl⟩

def integer : Value → Option Int
  | .array k [1,1] false [(.finite x,.finite y)] =>
    if classes.contains k && x.den == 1 && y == 0 then some x.num else none
  | _ => none

/-- For positive validated integers the only additional rounding is integer
to binary64, nearest with ties to even. Inputs are finite MATLAB values. -/
def toDoubleInt (n : Nat) : Nat :=
  let step := 2 ^ (n.log2 - 52)
  let lower := n / step
  let r := n % step
  if 2*r > step ∨ (2*r = step ∧ lower % 2 = 1) then (lower+1)*step else lower*step

def positive (v : Value) : Option Nat :=
  (integer v).bind fun n => if 0 < n then some (toDoubleInt n.toNat) else none

inductive Guard where
  | invalidTotal
  | invalidTap
  | endpoint
  | ok (tap total : Nat)
  deriving DecidableEq, Repr

def validate (total tap : Value) : Guard :=
  match positive total with
  | none => .invalidTotal
  | some t => match positive tap with
    | none => .invalidTap
    | some i => if i < t then .ok i t else .endpoint

theorem validate_iff (total tap : Value) (i t : Nat) :
    validate total tap = .ok i t ↔ positive total = some t ∧ positive tap = some i ∧ i < t := by
  unfold validate
  (repeat' split) <;> simp_all <;> omega

theorem validation_boundaries :
    validate (num (-1)) (num (-2)) = .invalidTotal ∧
    validate (num 2) (num (-1)) = .invalidTap ∧ validate (num 2) (num 2) = .endpoint ∧
    validate (num 2) (scalar "logical" 1) = .ok 1 2 ∧
    validate (scalar "uint64" 9007199254740993) (num 9007199254740992) = .endpoint ∧
    validate (num 3) (chars "1") = .invalidTap ∧
    validate (num 3) (.array "double" [1,2] false [real 1,real 2]) = .invalidTap ∧
    validate (num 3) (.array "double" [1,1] false [(.finite (3/2),.finite 0)]) = .invalidTap ∧
    validate (num 3) (.array "double" [1,1] true [real 1]) = .invalidTap ∧
    validate nan (num 1) = .invalidTotal ∧ validate (num 3) empty = .invalidTap ∧
    validate (num 2) (.array "double" [1,1] false [(.posInf,.finite 0)]) = .invalidTap := by decide +kernel

def cls : Value → String
  | .array k _ _ _ => k
  | _ => "cell"

def isEmpty : Value → Bool
  | .array _ dims _ _ | .cell dims _ => dims.contains 0
  | _ => false

/-- Resolution is the result of slResolve(raw,blk,'expression') at this edit. -/
structure Field where
  raw : String
  evaluated : Bool
  edit : Bool
  resolution : Option Value

abbrev Workspace := String → Field

def evalParam (f : Field) : Option Value :=
  if f.raw.isEmpty || !f.evaluated || !f.edit then some (chars f.raw) else f.resolution

def emptyOK (ws : Workspace) (args : Args) : Bool :=
  args.all fun (key,v) =>
    let f := ws key
    if isEmpty v && f.evaluated && !f.raw.isEmpty then (evalParam f).any isEmpty else true

def appendMissing (ws : Workspace) (xs : Args) (name : String) : Option Args :=
  if name ∈ xs.map Prod.fst then some xs
  else (evalParam (ws name)).map (fun v => xs ++ [(name,v)])

def completeGeometry (ws : Workspace) (xs : Args) : Option Args :=
  ["pfb_bits","simul_bits","bram_latency"].foldlM (appendMissing ws) xs

theorem completion_order (ws : Workspace) (xs : Args) :
    completeGeometry ws xs = (do
      let a ← appendMissing ws xs "pfb_bits"
      let b ← appendMissing ws a "simul_bits"
      appendMissing ws b "bram_latency") := by simp [completeGeometry,List.foldlM]

theorem eval_cases (raw : String) (h : raw.isEmpty = false) (v : Option Value) :
    evalParam ⟨raw,true,true,v⟩ = v ∧
    evalParam ⟨raw,false,true,v⟩ = some (chars raw) ∧
    evalParam ⟨raw,true,false,v⟩ = some (chars raw) ∧
    evalParam ⟨"",true,true,v⟩ = some (chars "") := by simp [evalParam,h]

theorem geometry_examples :
    let ws : Workspace := fun k => ⟨k,true,true,some (num 5)⟩
    let bad : Workspace := fun k => ⟨k,true,true,none⟩
    completeGeometry ws [("x",chars "pfb_bits"),("simul_bits",num 1)] =
      some [("x",chars "pfb_bits"),("simul_bits",num 1),("pfb_bits",num 5),("bram_latency",num 5)] ∧
    completeGeometry bad libraryArgs = some libraryArgs ∧ completeGeometry bad [] = none ∧
    emptyOK ws [("x",empty)] = false ∧ emptyOK bad [("x",empty)] = false ∧
    emptyOK (fun k => ⟨k,true,true,some empty⟩) [("x",empty)] = true := by decide +kernel

abbrev Hash := Value → Nat

/-- parameters represents ordered setfield assignments. Last assignment wins. -/
structure Saved where
  version : Option Value
  state : Option Nat
  snapshot : Option Value
  parameters : Option Args
  persistent : Bool
  deriving DecidableEq

def saveState (hash : Hash) (lib : Bool) (args : Args) : Saved :=
  if lib then ⟨none,none,none,some args,true⟩
  else ⟨some (num 3),some (hash (encode args)),some (encode args),some args,true⟩

def sameState (hash : Hash) (s : Saved) (args : Args) : Bool :=
  s.version.any (fun v => isequal v (num 3)) && s.state == some (hash (encode args)) &&
    s.snapshot.any (fun v => sameValues v (encode args))

def exactParameters (saved : Option Args) (xs : Args) : Bool :=
  saved.any fun ps =>
    (ps.map Prod.fst).eraseDups.length == xs.length &&
    xs.all fun (k,v) => (ps.reverse.lookup k).any fun old => cls old == cls v && isequaln old v

def sameStateExact (hash : Hash) (s : Saved) (xs : Args) :=
  sameState hash s xs && exactParameters s.parameters xs

def invalidate (s : Saved) : Saved :=
  if s.parameters.isSome && s.state.isSome then {s with state := none} else s

theorem save_contract (hash : Hash) (xs : Args) :
    saveState hash false xs = ⟨some (num 3),some (hash (encode xs)),some (encode xs),some xs,true⟩ ∧
    saveState hash true xs = ⟨none,none,none,some xs,true⟩ ∧
    sameState hash (saveState hash true xs) xs = false ∧
    sameState hash (saveState hash false xs) xs = true := by
  refine ⟨rfl,rfl,rfl,?_⟩
  simp [sameState,saveState,sameValues,show isequal (num 3) (num 3) = true by decide +kernel]

theorem hit_iff (hash : Hash) (s : Saved) (xs : Args) :
    sameState hash s xs = true ↔
      (∃ v, s.version = some v ∧ isequal v (num 3) = true) ∧
      s.state = some (hash (encode xs)) ∧
      (∃ a, s.snapshot = some a ∧ canonical true a = canonical true (encode xs)) := by
  have any_iff (x : Option Value) (f : Value → Bool) :
      x.any f = true ↔ ∃ v, x = some v ∧ f v = true := by cases x <;> simp
  simp [sameState,sameValues,any_iff,and_assoc]

theorem collision_miss (hash : Hash) (old fresh : Args)
    (different : canonical true (encode old) ≠ canonical true (encode fresh)) :
    sameState hash (saveState hash false old) fresh = false ∧
    sameStateExact hash (saveState hash false old) fresh = false := by
  simp [sameStateExact,sameState,saveState,sameValues,different]

theorem legacy_miss (hash : Hash) (s : Saved) (xs : Args) (h : s.version = none) :
    sameState hash s xs = false := by simp [sameState,h]

theorem invalidate_contract (hash : Hash) (xs ys : Args) :
    (invalidate (saveState hash false xs)).parameters = some xs ∧
    sameState hash (invalidate (saveState hash false xs)) ys = false := by
  simp [invalidate,saveState,sameState]

def busDefaults : Args :=
  [("mode",chars "divisions of equal size"),("outputNum",num 2),("outputWidth",num 8),
   ("outputBinaryPt",num 7),("outputArithmeticType",num 1),("outputToWorkspace",chars "off"),
   ("variablePrefix",chars "out"),("outputToModelAsWell",chars "off"),("block_version",num 1),
   ("draw_version",num 3)]

def busKey (width bp arith : Value) : Args :=
  [("defaults",encode busDefaults),("mode",chars "divisions of equal size"),("outputNum",num 2),
   ("outputWidth",width),("outputBinaryPt",bp),("outputArithmeticType",arith),("show_format",chars "off"),
   ("outputToWorkspace",chars "off"),("variablePrefix",chars "out"),("outputToModelAsWell",chars "on")]

theorem bus_contract (w bp a : Value) :
    busKey w bp a =
    [("defaults",encode [("mode",chars "divisions of equal size"),("outputNum",num 2),
      ("outputWidth",num 8),("outputBinaryPt",num 7),("outputArithmeticType",num 1),
      ("outputToWorkspace",chars "off"),("variablePrefix",chars "out"),("outputToModelAsWell",chars "off"),
      ("block_version",num 1),("draw_version",num 3)]),("mode",chars "divisions of equal size"),
     ("outputNum",num 2),("outputWidth",w),("outputBinaryPt",bp),("outputArithmeticType",a),
     ("show_format",chars "off"),("outputToWorkspace",chars "off"),("variablePrefix",chars "out"),
     ("outputToModelAsWell",chars "on")] := rfl

theorem exact_contract (hash : Hash) (s : Saved) (xs : Args) :
    sameStateExact hash s xs = true ↔ sameState hash s xs = true ∧
      ∃ ps, s.parameters = some ps ∧ (ps.map Prod.fst).eraseDups.length = xs.length ∧
        ∀ p ∈ xs, ∃ old, ps.reverse.lookup p.1 = some old ∧ cls old = cls p.2 ∧ isequaln old p.2 = true := by
  have any_iff {α : Type} (x : Option α) (f : α → Bool) :
      x.any f = true ↔ ∃ v, x = some v ∧ f v = true := by cases x <;> simp
  simp [sameStateExact,exactParameters,any_iff]

def directHandles (parent : String) (hits : List (String × Nat)) : List Nat :=
  ((hits.filter fun x => x.1 == parent).map Prod.snd).eraseDups.mergeSort

def childPath (parent name : String) := parent ++ "/" ++ String.ofList (name.toList.flatMap fun c => if c.toNat = 47 then [c,c] else [c])

inductive Action where
  | add (path : String)
  | set (handle : Nat)
  | replace (handle : Nat) (path : String)
  | multiple
  deriving DecidableEq, Repr

def reuse (parent name : String) (hits : List (String × Nat)) (matchesSource force : Bool) :=
  match directHandles parent hits with
  | [] => Action.add (childPath parent name)
  | [h] => if matchesSource || force then Action.set h else Action.replace h (childPath parent name)
  | _ => Action.multiple

theorem handle_contract (parent : String) (hits : List (String × Nat)) :
    directHandles parent hits = ((hits.filter (fun p => p.1 == parent)).map Prod.snd).eraseDups.mergeSort ∧
    (∀ h, h ∈ directHandles parent hits ↔ (parent,h) ∈ hits) := by
  refine ⟨rfl,?_⟩
  simp [directHandles,List.mem_eraseDups]

theorem reuse_examples :
    directHandles "a" [("a",7),("a",3),("a",3),("b",4)] = [3,7] ∧
    reuse "a" "a" [("root",3)] false false = .add "a/a" ∧
    reuse "a" "x" [("a",7),("a",7)] true false = .set 7 ∧
    reuse "a" "x" [("a",7)] false true = .set 7 ∧
    reuse "a" "x/y" [("a",7)] false false = .replace 7 "a/x//y" ∧
    reuse "a" "x" [("a",9),("a",7)] true true = .multiple := by

  have h1 : [7].mergeSort = ([7] : List Nat) := by rw [List.mergeSort_singleton]
  have h2 : [7,3].mergeSort = ([3,7] : List Nat) := by rw [List.mergeSort_pair]; rfl
  have h3 : [9,7].mergeSort = ([7,9] : List Nat) := by rw [List.mergeSort_pair]; rfl
  have h0 : [].mergeSort = ([] : List Nat) := by rw [List.mergeSort_nil]
  have he : directHandles "a" [("root",3)] = [] := h0
  have hs : directHandles "a" [("a",7)] = [7] := h1
  have hd : directHandles "a" [("a",7),("a",7)] = [7] := h1
  have hm : directHandles "a" [("a",9),("a",7)] = [7,9] := h3
  refine ⟨h2,?_⟩
  simp only [reuse,he,hs,hd,hm]
  decide +kernel

theorem typed_integer (k : String) (v : Int) :
    integer (scalar k v) = some v ↔
      k ∈ ["double","single","int8","uint8","int16","uint16","int32","uint32","int64","uint64","logical"] := by
  simp [integer,scalar,real,classes]; grind

theorem key_encoding (xs : Args) :
    encode xs = (let items := xs.flatMap fun (k,v) => [chars k,v]
                 Value.cell (if items.isEmpty then [0,0] else [1,items.length])
                  (items.foldr Value.cons .nil)) := rfl

theorem append_contract (ws : Workspace) (xs : Args) (k : String) :
    appendMissing ws xs k =
      if k ∈ xs.map Prod.fst then some xs
      else (evalParam (ws k)).map fun v => xs ++ [(k,v)] := rfl

theorem strict_shape (v : Value) :
    isEmpty empty = true ∧ isEmpty (chars "") = true ∧ isEmpty (row [v]) = false ∧
    sameValues (row [v]) (.cell [1,1] (.cons v .nil)) = true := by
  exact ⟨rfl,rfl,rfl,by simp [sameValues,row]⟩

/-- Name matching searches only odd slots, including the search for the first
defaults argument. Later defaults cannot repair a miss in the first cell. -/
theorem fallback_traversal (key : String) (xs : Args) :
    (scan (chars key) (entries xs)).2 =
      (xs.find? (fun p => decide (chars p.1 = chars "defaults"))).bind (fun p =>
       match p.2 with
       | .cell _ items => (scan (chars key) items).1.or (scan (chars key) items).2
       | _ => none) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨k,v⟩
    have step : (scan (chars key) (entries ((k,v)::xs))).2 =
        if chars k = chars "defaults" then
          (match v with
           | .cell _ items => (scan (chars key) items).1.or (scan (chars key) items).2
           | _ => none)
        else (scan (chars key) (entries xs)).2 := by cases v <;> rfl
    rw [step,List.find?_cons]
    by_cases h : chars k = chars "defaults" <;> simp [h,ih]

theorem encoded_entries (xs : Args) :
    encode xs = .cell (if xs.isEmpty then [0,0] else [1,2*xs.length]) (entries xs) := by
  have items : (xs.flatMap fun (k,v) => [chars k,v]).foldr Value.cons .nil = entries xs := by
    induction xs with
    | nil => rfl
    | cons p xs ih =>
      simp only [List.flatMap_cons,List.foldr_append,ih]
      rfl
  have count : (xs.flatMap fun (k,v) => [chars k,v]).length = 2*xs.length := by
    clear items
    induction xs with
    | nil => rfl
    | cons p xs ih =>
      rw [List.flatMap_cons,List.length_append,ih]
      simp only [List.length_cons,List.length_nil]
      omega
  unfold encode row
  rw [count,items]
  cases xs <;> simp

/-- The same lookup is repeated on the entire selected cell, with no fixed
depth or length limit. The outer direct search runs before any fallback. -/
theorem recursive_defaults (key : String) (xs inner : Args)
    (miss : xs.find? (fun p => decide (chars p.1 = chars key)) = none)
    (first : xs.find? (fun p => decide (chars p.1 = chars "defaults")) =
      some ("defaults",encode inner)) :
    getVar key xs = getVar key inner := by
  simp only [getVar]
  rw [direct_traversal,fallback_traversal,miss,first,encoded_entries]
  rfl

theorem positive_scalar (k : String) (c : Bool) (x y : Rat) (n : Nat) :
    positive (.array k [1,1] c [(.finite x,.finite y)]) = some n ↔
      k ∈ ["double","single","int8","uint8","int16","uint16","int32","uint32","int64","uint64","logical"] ∧
      c = false ∧ x.den = 1 ∧ 0 < x.num ∧ y = 0 ∧ toDoubleInt x.num.toNat = n := by
  cases c
  · simp only [positive,integer, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq,classes]
    split <;> simp_all <;> grind
  · simp [positive,integer]

theorem positivity_edges :
    positive (num 0) = none ∧ positive (scalar "logical" 0) = none ∧
    positive (.array "double" [1,1] false [(.negInf,.finite 0)]) = none ∧
    positive (.array "single" [1,1] true [(.finite 1,.finite 1)]) = none ∧
    positive (scalar "uint64" 9007199254740995) = some 9007199254740996 ∧
    positive (scalar "uint64" 18446744073709551615) = some 18446744073709551616 := by decide +kernel

/-- A NaN in either component at any position breaks reflexivity of isequal.
The same array remains equal to itself under isequaln. -/
theorem complex_nan (k : String) (shape : List Nat) (xs : List Number) (z : Number)
    (mem : z ∈ xs) (bad : z.1 = .nan ∨ z.2 = .nan) :
    let v := Value.array k shape true xs
    isequal v v = false ∧ isequaln v v = true := by
  have h : hasNaN (.array k shape true xs) = true := by
    rw [hasNaN,List.any_eq_true]
    exact ⟨z,mem,by simpa using bad⟩
  simp [isequal,isequaln,h]

/-- Empty arrays and cells may have a zero extent on any axis. -/
theorem empty_shapes (k : String) (shape : List Nat) (c : Bool) (xs : List Number)
    (items : Value) :
    (isEmpty (.array k shape c xs) = true ↔ 0 ∈ shape) ∧
    (isEmpty (.cell shape items) = true ↔ 0 ∈ shape) := by
  simp [isEmpty]

/-- Every empty argument in an evaluated field with nonempty source text
must resolve successfully to an empty value, regardless of class or shape. -/
theorem empty_recheck (ws : Workspace) (args : Args) :
    emptyOK ws args = true ↔
      ∀ p ∈ args, isEmpty p.2 = true → (ws p.1).evaluated = true →
        (ws p.1).raw.isEmpty = false →
        ∃ v, evalParam (ws p.1) = some v ∧ isEmpty v = true := by
  have any_empty (o : Option Value) :
      o.any isEmpty = true ↔ ∃ v, o = some v ∧ isEmpty v = true := by
    cases o <;> simp
  simp [emptyOK,List.all_eq_true,any_empty]
  grind

theorem empty_recheck_examples :
    let a := Value.array "single" [0,5] false []
    let b := Value.cell [3,0,2] .nil
    let fields : Option Value → Workspace := fun v _ => ⟨"expr",true,true,v⟩
    emptyOK (fields none) [("x",a)] = false ∧
    emptyOK (fields (some (num 1))) [("x",num 1),("y",b)] = false ∧
    emptyOK (fields (some b)) [("x",a)] = true ∧
    emptyOK (fields (some a)) [("x",b)] = true := by decide +kernel

end CasperLean.TapAsync.Mask
