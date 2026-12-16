import Std

/-!
# Pinned `casper_library_pfbs/pfb_coeff_gen` source model

The parameters and expressions in this file describe the canonical resolved
block at mlib_devel `6989d899ee09873333fdad1b6c182869bcfa027f`.
`RawConfig.modelAdmissible` is the domain of this Lean representation, not a
claim that the MATLAB initializer performs these checks. In particular, the
initializer has no numerical rejection guards and no empty-block return.

`CoeffExpr` retains the half-sample sinc formula without supplying an unproved
transcendental evaluator or an invented ROM rounding/overflow policy. The
runtime model consumes the finite ROM words obtained after external MATLAB
expression evaluation and vendor ROM conversion. No correctness axiom relates
that external conversion to these expressions.
-/

namespace Casper.PfbCoeffGen

structure Config where
  pfbSize : Nat
  nInputs : Nat
  taps : Nat
  width : Nat
  lane : Nat
  fan : Nat
  bram : Nat
  debug : Bool
  distributed : Bool
  window : String
  fwidthNumerator : Int
  fwidthDenominator : Nat
  deriving DecidableEq, Repr

def Config.points (c : Config) : Nat := 2 ^ c.pfbSize
def Config.stride (c : Config) : Nat := 2 ^ c.nInputs
def Config.depth (c : Config) : Nat := 2 ^ (c.pfbSize - c.nInputs)
def Config.latency (c : Config) : Nat := c.fan + c.bram + 1
def Config.packedWidth (c : Config) : Nat := c.taps * c.width

def Config.Valid (c : Config) : Prop :=
  c.nInputs ≤ c.pfbSize ∧ 0 < c.taps ∧ 0 < c.width ∧
    c.lane < c.stride ∧ 0 < c.fwidthDenominator

instance (c : Config) : Decidable c.Valid := inferInstanceAs (Decidable
  (c.nInputs ≤ c.pfbSize ∧ 0 < c.taps ∧ 0 < c.width ∧
    c.lane < c.stride ∧ 0 < c.fwidthDenominator))

/-- Mask defaults, not initializer fallback values (`defaults = {'block_version', 2}`). -/
def maskDefaults : Config :=
  { pfbSize := 2, nInputs := 0, taps := 4, width := 8, lane := 0
    fan := 1, bram := 2, debug := false, distributed := false
    window := "hamming", fwidthNumerator := 1, fwidthDenominator := 1 }

theorem mask_defaults_valid : maskDefaults.Valid := by decide

theorem mask_defaults_shape :
    maskDefaults.depth = 4 ∧ maskDefaults.stride = 1 ∧
    maskDefaults.latency = 4 ∧ maskDefaults.packedWidth = 32 := by decide

private theorem source_two_power_positive (n : Nat) : 0 < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [Nat.pow_succ]
    omega

theorem Config.depth_pos (c : Config) : 0 < c.depth :=
  source_two_power_positive _

theorem Config.stride_pos (c : Config) : 0 < c.stride :=
  source_two_power_positive _

theorem Config.points_pos (c : Config) : 0 < c.points :=
  source_two_power_positive _

theorem Config.latency_pos (c : Config) : 0 < c.latency := by
  simp only [Config.latency]
  omega

theorem Config.depth_mul_stride (c : Config) (h : c.nInputs ≤ c.pfbSize) :
    c.depth * c.stride = c.points := by
  simp only [Config.depth, Config.stride, Config.points]
  rw [← Nat.pow_add, Nat.sub_add_cancel h]

theorem Config.depth_one (c : Config) (h : c.pfbSize = c.nInputs) :
    c.depth = 1 := by simp [Config.depth, h]

/-- A productive geometry witness for every address size, stream exponent,
positive tap/word size, latency pair, debug mode, and memory mode. Vendor
legality of such parameters is separately outside this representation. -/
def familyWitness (addressBits streamBits tapsPred widthPred fan bram : Nat)
    (debug distributed : Bool) : Config :=
  { pfbSize := addressBits + streamBits, nInputs := streamBits
    taps := tapsPred + 1, width := widthPred + 1, lane := 0
    fan := fan, bram := bram, debug := debug, distributed := distributed
    window := "hamming", fwidthNumerator := 1, fwidthDenominator := 1 }

theorem family_witness_valid (addressBits streamBits tapsPred widthPred fan bram : Nat)
    (debug distributed : Bool) :
    (familyWitness addressBits streamBits tapsPred widthPred fan bram debug distributed).Valid := by
  change streamBits ≤ addressBits + streamBits ∧ 0 < tapsPred + 1 ∧
    0 < widthPred + 1 ∧ 0 < 2 ^ streamBits ∧ 0 < (1 : Nat)
  refine ⟨by omega, by omega, by omega, ?_, by decide⟩
  exact source_two_power_positive streamBits

/-! ## Raw integer inputs and explicit representation boundaries -/

/-- Integer-valued raw inputs remain signed until model-domain classification.
Noninteger/complex/nonfinite MATLAB expressions, missing values (`get_var`
returns NaN), and expression failures are outside this resolved input type. -/
structure RawConfig where
  pfbSize : Int
  nInputs : Int
  taps : Int
  width : Int
  lane : Int
  fan : Int
  bram : Int
  debugMode : String
  distMem : String
  window : String
  fwidthNumerator : Int
  fwidthDenominator : Int
  deriving DecidableEq, Repr

def RawConfig.modelAdmissible (r : RawConfig) : Prop :=
  0 ≤ r.pfbSize ∧ 0 ≤ r.nInputs ∧ r.nInputs ≤ r.pfbSize ∧
    0 < r.taps ∧ 0 < r.width ∧ 0 ≤ r.lane ∧
    r.lane.toNat < 2 ^ r.nInputs.toNat ∧
    0 ≤ r.fan ∧ 0 ≤ r.bram ∧ 0 < r.fwidthDenominator

instance (r : RawConfig) : Decidable r.modelAdmissible := inferInstanceAs (Decidable
  (0 ≤ r.pfbSize ∧ 0 ≤ r.nInputs ∧ r.nInputs ≤ r.pfbSize ∧
    0 < r.taps ∧ 0 < r.width ∧ 0 ≤ r.lane ∧
    r.lane.toNat < 2 ^ r.nInputs.toNat ∧
    0 ≤ r.fan ∧ 0 ≤ r.bram ∧ 0 < r.fwidthDenominator))

def RawConfig.toConfig (r : RawConfig) : Config :=
  { pfbSize := r.pfbSize.toNat, nInputs := r.nInputs.toNat
    taps := r.taps.toNat, width := r.width.toNat, lane := r.lane.toNat
    fan := r.fan.toNat, bram := r.bram.toNat
    debug := r.debugMode == "on", distributed := r.distMem == "on"
    window := r.window, fwidthNumerator := r.fwidthNumerator
    fwidthDenominator := r.fwidthDenominator.toNat }

/-- `none` means external/unresolved, never "CASPER rejected this input". -/
def resolveRaw (r : RawConfig) : Option Config :=
  if r.modelAdmissible then some r.toConfig else none

theorem resolve_raw_exact_domain (r : RawConfig) :
    resolveRaw r = some r.toConfig ↔ r.modelAdmissible := by
  simp [resolveRaw]

theorem resolve_raw_unresolved (r : RawConfig) :
    resolveRaw r = none ↔ ¬r.modelAdmissible := by
  simp [resolveRaw]

theorem resolve_raw_valid (r : RawConfig) (h : r.modelAdmissible) :
    r.toConfig.Valid := by
  rcases h with ⟨hp, hi, hip, ht, hw, hl, hls, hf, hb, hd⟩
  change r.nInputs.toNat ≤ r.pfbSize.toNat ∧ 0 < r.taps.toNat ∧
    0 < r.width.toNat ∧ r.lane.toNat < 2 ^ r.nInputs.toNat ∧
    0 < r.fwidthDenominator.toNat
  exact ⟨by omega, by omega, by omega, hls, by omega⟩

theorem negative_size_external (r : RawConfig) (h : r.pfbSize < 0) :
    resolveRaw r = none := by
  apply (resolve_raw_unresolved r).mpr
  intro hvalid
  have := hvalid.1
  omega

theorem nonpositive_taps_external (r : RawConfig) (h : r.taps ≤ 0) :
    resolveRaw r = none := by
  apply (resolve_raw_unresolved r).mpr
  intro hvalid
  have := hvalid.2.2.2.1
  omega

theorem negative_fan_external (r : RawConfig) (h : r.fan < 0) :
    resolveRaw r = none := by
  apply (resolve_raw_unresolved r).mpr
  intro hvalid
  have := hvalid.2.2.2.2.2.2.2.1
  omega

/-! ## Independent global indices versus helper enumeration -/

/-- Public zero-based global coefficient identity. Both `tap` and `addr` are
zero-based; `lane` is the original source `nput`. -/
def coeffIndex (c : Config) (tap addr : Nat) : Nat :=
  tap * c.points + addr * c.stride + c.lane

def helperIndex (c : Config) (tap addr : Nat) : Nat :=
  coeffIndex c tap addr + 1

/-- Source arithmetic progression: `(a-1)*2^P + 1 + nput : 2^I : a*2^P`.
For valid geometry its `depth` entries are the resolved per-ROM indices. -/
def helperIndices (c : Config) (tap : Nat) : List Nat :=
  (List.range c.depth).map (fun addr =>
    (tap * c.points + 1 + c.lane) + addr * c.stride)

theorem helper_indices_length (c : Config) (tap : Nat) :
    (helperIndices c tap).length = c.depth := by
  simp [helperIndices]

theorem helper_indices_independent_spec (c : Config) (tap : Nat) :
    helperIndices c tap = (List.range c.depth).map (helperIndex c tap) := by
  apply congrArg (fun f : Nat → Nat => (List.range c.depth).map f)
  funext addr
  simp only [helperIndex, coeffIndex]
  omega

theorem helper_index_at (c : Config) (tap addr : Nat) (h : addr < c.depth) :
    (helperIndices c tap)[addr]'(by simpa [helperIndices] using h) =
      coeffIndex c tap addr + 1 := by
  simp [helperIndices, coeffIndex, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem helper_index_positive (c : Config) (tap addr : Nat) :
    0 < helperIndex c tap addr := by
  simp only [helperIndex]
  omega

theorem coefficient_phase_bound (c : Config) (hv : c.Valid)
    (addr : Nat) (ha : addr < c.depth) :
    addr * c.stride + c.lane < c.points := by
  have hm := Nat.mul_le_mul_right c.stride (show addr + 1 ≤ c.depth by omega)
  rw [c.depth_mul_stride hv.1] at hm
  have hl := hv.2.2.2.1
  simp only [Nat.add_mul, Nat.one_mul] at hm
  omega

theorem helper_index_in_tap (c : Config) (hv : c.Valid)
    (tap addr : Nat) (ha : addr < c.depth) :
    tap * c.points < helperIndex c tap addr ∧
      helperIndex c tap addr ≤ (tap + 1) * c.points := by
  have hp := coefficient_phase_bound c hv addr ha
  simp only [helperIndex, coeffIndex, Nat.add_mul, Nat.one_mul]
  omega

/-- The helper's inclusive MATLAB colon endpoint admits exactly `depth`
nonnegative stride steps. Thus `helperIndices` neither omits an admissible
index nor adds an index beyond `(a-1)*N+N`. -/
theorem helper_colon_exhaustive (c : Config) (hv : c.Valid)
    (tap addr : Nat) :
    helperIndex c tap addr ≤ tap * c.points + c.points ↔ addr < c.depth := by
  constructor
  · intro hend
    by_cases hin : addr < c.depth
    · exact hin
    · have hge : c.depth ≤ addr := by omega
      have hm := Nat.mul_le_mul_right c.stride hge
      rw [c.depth_mul_stride hv.1] at hm
      simp only [helperIndex, coeffIndex] at hend
      omega
  · intro hin
    have hend := (helper_index_in_tap c hv tap addr hin).2
    simpa only [Nat.add_mul, Nat.one_mul] using hend

theorem helper_colon_lower_bound (c : Config) (tap addr : Nat) :
    tap * c.points + 1 ≤ helperIndex c tap addr := by
  simp only [helperIndex, coeffIndex]
  omega

theorem coefficient_global_bound (c : Config) (hv : c.Valid)
    (tap addr : Nat) (ht : tap < c.taps) (ha : addr < c.depth) :
    coeffIndex c tap addr < c.taps * c.points := by
  have hp := coefficient_phase_bound c hv addr ha
  have hm := Nat.mul_le_mul_right c.points (show tap + 1 ≤ c.taps by omega)
  simp only [Nat.add_mul, Nat.one_mul] at hm
  simp only [coeffIndex]
  omega

theorem index_address_step (c : Config) (tap addr : Nat) :
    coeffIndex c tap (addr + 1) = coeffIndex c tap addr + c.stride := by
  simp only [coeffIndex, Nat.add_mul]
  omega

theorem index_tap_step (c : Config) (tap addr : Nat) :
    coeffIndex c (tap + 1) addr = coeffIndex c tap addr + c.points := by
  simp only [coeffIndex, Nat.add_mul]
  omega

theorem index_address_injective (c : Config) (tap a b : Nat)
    (h : coeffIndex c tap a = coeffIndex c tap b) : a = b := by
  have hs := c.stride_pos
  have hm : a * c.stride = b * c.stride := by
    simp only [coeffIndex] at h
    omega
  exact Nat.eq_of_mul_eq_mul_right hs hm

/-- Bit offset of a tap within the unsigned packed coefficient bus. -/
def tapBitOffset (c : Config) (tap : Nat) : Nat :=
  c.width * (c.taps - 1 - tap)

theorem last_tap_low_bits (c : Config) :
    tapBitOffset c (c.taps - 1) = 0 := by simp [tapBitOffset]

theorem first_tap_high_bits (c : Config) :
    tapBitOffset c 0 = c.width * (c.taps - 1) := by simp [tapBitOffset]

/-! ## Exact symbolic coefficient expressions, before vendor conversion -/

/-! ## CASPER-192. The stock window API and the two independent MATLAB catches.

The algebra below specifies samples over exact rationals with explicit external
transcendental and transform results. It describes the mathematical recipes,
without equating evaluation in Python or MATLAB with exact arithmetic. -/

def canonicalWindow (name : String) : String :=
  if name = "bohamwin" then "bohmanwin" else name

namespace Window

inductive Stock where
  | bartlett | barthannwin | blackman | blackmanharris | bohmanwin | chebwin
  | flattopwin | gausswin | hamming | hanning | kaiser | nuttallwin
  | parzenwin | rectwin | tukeywin | triang
  deriving DecidableEq

def advertised : Stock → String
  | .bartlett => "bartlett"
  | .barthannwin => "barthannwin"
  | .blackman => "blackman"
  | .blackmanharris => "blackmanharris"
  | .bohmanwin => "bohamwin"
  | .chebwin => "chebwin"
  | .flattopwin => "flattopwin"
  | .gausswin => "gausswin"
  | .hamming => "hamming"
  | .hanning => "hann"
  | .kaiser => "kaiser"
  | .nuttallwin => "nuttallwin"
  | .parzenwin => "parzenwin"
  | .rectwin => "rectwin"
  | .tukeywin => "tukeywin"
  | .triang => "triang"

def method : String → Option Stock
  | "bartlett" => some .bartlett
  | "barthannwin" => some .barthannwin
  | "blackman" => some .blackman
  | "blackmanharris" => some .blackmanharris
  | "bohamwin" | "bohmanwin" => some .bohmanwin
  | "chebwin" => some .chebwin
  | "flattopwin" => some .flattopwin
  | "gausswin" => some .gausswin
  | "hamming" => some .hamming
  | "hann" | "hanning" => some .hanning
  | "kaiser" => some .kaiser
  | "nuttallwin" => some .nuttallwin
  | "parzenwin" => some .parzenwin
  | "rectwin" => some .rectwin
  | "tukeywin" => some .tukeywin
  | "triang" => some .triang
  | _ => none

theorem stock_dispatch (w : Stock) :
    method (advertised w) = some w ∧ method (canonicalWindow (advertised w)) = some w := by
  cases w <;> decide

theorem aliases :
    canonicalWindow "bohamwin" = "bohmanwin" ∧ canonicalWindow "hann" = "hann" ∧
    method "hanning" = some .hanning ∧ method "bohmanwin" = some .bohmanwin ∧
    method "userwindow" = none := by decide

inductive Transform where
  | radixTwo | bluestein (padded : Nat)
  deriving DecidableEq

def transform (m : Nat) : Transform :=
  if m &&& (m - 1) = 0 then .radixTwo else .bluestein (2 ^ (2*m - 2).log2.succ)

/-- In the spectrum each pair is amplitude and phase in radians.
The transform provider returns its real component at a given index. -/
structure Math where
  pi : Rat
  sin : Rat → Rat
  cos : Rat → Rat
  acos : Rat → Rat
  cosh : Rat → Rat
  acosh : Rat → Rat
  exp : Rat → Rat
  sqrt : Rat → Rat
  i0 : Rat → Rat
  dft : Transform → List (Rat × Rat) → Nat → Rat

def spectrum (o : Math) (m k : Nat) : Rat × Rat :=
  let order := m - 1
  let beta := o.cosh (o.acosh 100000 / order)
  let x := beta * o.cos (o.pi * k / m)
  let p := if x > 1 then o.cosh (order * o.acosh x)
           else if x < -1 then (-1 : Rat)^order * o.cosh (order * o.acosh (-x))
           else o.cos (order * o.acos x)
  (p, if m % 2 = 1 then 0 else o.pi * k / m)

def mirror (m n : Nat) : Nat :=
  let half := (m+1)/2
  if m % 2 = 1 then (half-1-n) + (n+1-half)
  else if n < half then half-n else n-half+1

def cheb (o : Math) (m n : Nat) : Rat :=
  let re := o.dft (transform m) ((List.range m).map (spectrum o m))
  let values := (List.range m).map (fun j => re (mirror m j))
  re (mirror m n) / (values.max?).getD 1

def cosineSum (o : Math) (m n : Nat) (a : List Rat) : Rat :=
  (a.zipIdx.map (fun (v,k) => v * o.cos (2*o.pi*k*n/(m-1 : Nat)))).sum

def sample (o : Math) (m n : Nat) (w : Stock) : Rat :=
  let x : Rat := 2*(n : Rat)/(m-1 : Nat)-1
  let t := max x (-x)
  let y : Rat := 2*(n : Rat)+1-m
  let u := max y (-y)
  match w with
  | .bartlett => 1-t
  | .barthannwin => 62/100 - 48/100*(t/2) + 38/100*o.cos (o.pi*x)
  | .blackman => cosineSum o m n [42/100, -50/100, 8/100]
  | .blackmanharris => cosineSum o m n [35875/100000, -48829/100000, 14128/100000, -1168/100000]
  | .bohmanwin => if n = 0 ∨ n+1 = m then 0
                  else (1-t)*o.cos (o.pi*t) + o.sin (o.pi*t)/o.pi
  | .chebwin => cheb o m n
  | .flattopwin => cosineSum o m n [21557895/100000000, -41663158/100000000,
      277263158/1000000000, -83578947/1000000000, 6947368/1000000000]
  | .gausswin => o.exp (-(1/2)*(5/2*x)^2)
  | .hamming => cosineSum o m n [54/100, -46/100]
  | .hanning => cosineSum o m n [1/2, -1/2]
  | .kaiser => o.i0 (1/2*o.sqrt (1-x^2)) / o.i0 (1/2)
  | .nuttallwin => cosineSum o m n [3635819/10000000, -4891775/10000000,
      1365995/10000000, -106411/10000000]
  | .parzenwin =>
    let z := u/m
    if z ≤ 1/2 then 1-6*z*z*(1-z) else 2*(1-z)^3
  | .rectwin => 1
  | .tukeywin => if t ≤ 1/2 then 1 else (1+o.cos (2*o.pi*(t-1/2)))/2
  | .triang => 1-u/(m + m%2 : Nat)

def sinc (o : Math) (x : Rat) := if o.pi*x = 0 then 1 else o.sin (o.pi*x)/(o.pi*x)

theorem sinc_cases (o : Math) (x : Rat) :
    sinc o x = (if o.pi*x = 0 then 1 else o.sin (o.pi*x)/(o.pi*x)) := rfl

def vector (o : Math) (w : Stock) (m : Nat) : List Rat :=
  if m < 1 then [] else if m = 1 then [1]
  else (List.range m).map (fun n => sample o m n w)

abbrev Custom := String → Int → Option (List Rat)

/-- User methods see the original argument, before the stock length guards. -/
def python (o : Math) (custom : Custom) (name : String) (m : Int) : Option (List Rat) :=
  match method name with
  | some w => some (vector o w m.toNat)
  | none => custom name m

theorem stock_exact (o : Math) (custom : Custom) (w : Stock) (m : Int) :
    python o custom (canonicalWindow (advertised w)) m =
      some (if m < 1 then [] else if m = 1 then [1]
        else (List.range m.toNat).map (fun n => sample o m.toNat n w)) := by
  simp only [python, (stock_dispatch w).2, vector]
  simp only [show (m.toNat < 1) ↔ (m < 1) by omega, show (m.toNat = 1) ↔ (m = 1) by omega]

theorem vector_length (o : Math) (w : Stock) (m : Nat) :
    (vector o w m).length = m := by
  simp only [vector]
  split
  · simp only [List.length_nil]; omega
  · split
    · simp; omega
    · simp

theorem userwindow (o : Math) (custom : Custom) (m : Int) :
    python o custom "userwindow" m = custom "userwindow" m := rfl

inductive Attempt (α : Type) where
  | ok (a : α) | undefined | other (identifier : String)

inductive Failure where
  | rethrow (identifier : String) | pythonWindow | pythonSinc

def catchUndefined (native : Attempt α) (fallback : Unit → Option α)
    (err : Failure) : Except Failure α :=
  match native with
  | .ok a => .ok a
  | .other id => .error (.rethrow id)
  | .undefined => match fallback () with
    | some a => .ok a
    | none => .error err

def calculate (o : Math) (custom : Custom) (name : String) (m : Nat)
    (native : String → Nat → Attempt (List Rat)) (nativeSinc : Attempt (List Rat))
    (pythonSinc : Unit → Option (List Rat)) (debug : Bool) (indices : List Nat) :
    Except Failure (List (Option Rat)) := do
  if debug then return indices.map (fun i : Nat => some (i : Rat))
  let key := canonicalWindow name
  let win ← catchUndefined (native key m)
    (fun _ => python o custom key (min m 2147483647 : Nat)) .pythonWindow
  let s ← catchUndefined nativeSinc pythonSinc .pythonSinc
  let coeffs := win.zipWith (· * ·) s
  return indices.map (fun i => if i = 0 then none else coeffs[i-1]?)

/-- The original popup spelling must reach MATLAB as "bohmanwin", even
when MATLAB succeeds and the Python fallback is never called. -/
theorem native_window_success (o : Math) (custom : Custom) (name : String) (m : Nat)
    (native : String → Nat → Attempt (List Rat)) (win s : List Rat)
    (py : Unit → Option (List Rat)) (ix : List Nat)
    (ok : native (if name = "bohamwin" then "bohmanwin" else name) m = .ok win) :
    calculate o custom name m native (.ok s) py false ix =
      .ok (ix.map (fun i => if i = 0 then none else (win.zipWith (· * ·) s)[i-1]?)) := by
  change native (canonicalWindow name) m = .ok win at ok
  simp only [calculate, Bool.false_eq_true, ↓reduceIte, ok]
  rfl

theorem stock_fallback (o : Math) (custom : Custom) (w : Stock)
    (m : Nat) (hm : m ≤ 2147483647) (s : List Rat) (indices : List Nat) :
    calculate o custom (advertised w) m (fun _ _ => .undefined) .undefined
      (fun _ => some s) false indices =
    .ok (indices.map (fun i => if i = 0 then none else ((vector o w m).zipWith (· * ·) s)[i-1]?)) ∧
    (vector o w m).length = m := by
  refine ⟨?_, vector_length ..⟩
  simp only [calculate, Bool.false_eq_true, ↓reduceIte, python, (stock_dispatch w).2,
    Nat.min_eq_left hm, Int.toNat_natCast]
  rfl

theorem debug_bypass (o : Math) (custom : Custom) (name : String) (m : Nat)
    (win : String → Nat → Attempt (List Rat)) (s : Attempt (List Rat))
    (py : Unit → Option (List Rat)) (ix : List Nat) :
    calculate o custom name m win s py true ix = .ok (ix.map (fun i : Nat => some (i : Rat))) := rfl

theorem error_order (o : Math) (custom : Custom) (name id : String) (m : Nat)
    (s : Attempt (List Rat)) (py : Unit → Option (List Rat)) (ix : List Nat) :
    calculate o custom name m (fun _ _ => .other id) s py false ix =
      .error (.rethrow id) ∧
    calculate o custom name m (fun _ _ => .ok []) (.other id) py false ix =
      .error (.rethrow id) ∧
    calculate o custom name m (fun _ _ => .ok []) .undefined (fun _ => none) false ix =
      .error .pythonSinc ∧
    calculate o (fun _ _ => none) "userwindow" m (fun _ _ => .undefined) s py false ix =
      .error .pythonWindow := by exact ⟨rfl, rfl, rfl, rfl⟩

end Window

inductive CoeffExpr where
  | rational (numerator : Int) (denominator : Nat)
  | windowSample (window : String) (length index : Nat)
  | sub (left right : CoeffExpr)
  | mul (left right : CoeffExpr)
  | sinc (argument : CoeffExpr)
  deriving DecidableEq, Repr

/-- Source helper expression, whose input is a MATLAB one-based index. -/
def helperExpressionAtOneBased (c : Config) (index : Nat) : CoeffExpr :=
  if c.debug then .rational (index : Int) 1 else
    .mul (.windowSample (canonicalWindow c.window) (c.taps * c.points) (index - 1))
      (.sinc (.mul (.rational c.fwidthNumerator c.fwidthDenominator)
        (.sub (.rational (2 * (index : Int) - 1) (2 * c.points))
          (.rational (c.taps : Int) 2))))

/-- Independent public expression uses zero-based global sample identity and
the source's half-sample position `(j + 1/2)/N - T/2`. -/
def coefficientExpr (c : Config) (tap addr : Nat) : CoeffExpr :=
  let j := coeffIndex c tap addr
  if c.debug then .rational ((j + 1 : Nat) : Int) 1 else
    .mul (.windowSample (canonicalWindow c.window) (c.taps * c.points) j)
      (.sinc (.mul (.rational c.fwidthNumerator c.fwidthDenominator)
        (.sub (.rational (2 * (j : Int) + 1) (2 * c.points))
          (.rational (c.taps : Int) 2))))

theorem helper_expression_correct (c : Config) (tap addr : Nat) :
    helperExpressionAtOneBased c (helperIndex c tap addr) =
      coefficientExpr c tap addr := by
  have hhalf : 2 * ((coeffIndex c tap addr : Int) + 1) - 1 =
      2 * (coeffIndex c tap addr : Int) + 1 := by omega
  simp [helperExpressionAtOneBased, coefficientExpr, helperIndex, hhalf]

def helperCoefficients (c : Config) (tap : Nat) : List CoeffExpr :=
  (helperIndices c tap).map (helperExpressionAtOneBased c)

theorem helper_coefficients_independent_spec (c : Config) (tap : Nat) :
    helperCoefficients c tap =
      (List.range c.depth).map (coefficientExpr c tap) := by
  rw [helperCoefficients, helper_indices_independent_spec, List.map_map]
  apply congrArg (fun f : Nat → CoeffExpr => (List.range c.depth).map f)
  funext addr
  exact helper_expression_correct c tap addr

theorem helper_coefficients_length (c : Config) (tap : Nat) :
    (helperCoefficients c tap).length = c.depth := by
  simp [helperCoefficients, helper_indices_length]

theorem debug_expression (c : Config) (h : c.debug = true) (tap addr : Nat) :
    coefficientExpr c tap addr =
      CoeffExpr.rational ((coeffIndex c tap addr + 1 : Nat) : Int) 1 := by
  simp [coefficientExpr, h]

theorem memory_choice_preserves_expression (c : Config) (distributed : Bool)
    (tap addr : Nat) :
    coefficientExpr { c with distributed := distributed } tap addr =
      coefficientExpr c tap addr := by rfl

theorem debug_default_tap_order :
    helperIndices maskDefaults 0 = [1, 2, 3, 4] ∧
    helperIndices maskDefaults 1 = [5, 6, 7, 8] ∧
    helperIndices maskDefaults 2 = [9, 10, 11, 12] ∧
    helperIndices maskDefaults 3 = [13, 14, 15, 16] := by decide

theorem debug_parallel_lane_witness :
    helperIndices { maskDefaults with nInputs := 1, lane := 0 } 0 = [1, 3] ∧
    helperIndices { maskDefaults with nInputs := 1, lane := 1 } 0 = [2, 4] := by decide

theorem half_sample_first_expression :
    coefficientExpr maskDefaults 0 0 =
      CoeffExpr.mul (.windowSample "hamming" 16 0)
        (.sinc (.mul (.rational 1 1)
          (.sub (.rational 1 8) (.rational 4 2)))) := by decide


namespace Window
/-- A rational test algebra makes coefficients and branch choices observable
in the kernel. It does not approximate the transcendental functions. -/
private def testMath : Math where
  pi := 2
  sin x := 3*x
  cos x := 1+x
  acos x := x
  cosh x := x
  acosh x := x
  exp x := x
  sqrt x := x
  i0 x := x+1
  dft _ _ j := j+1

theorem transform_cases :
    transform 8 = .radixTwo ∧ transform 5 = .bluestein 16 ∧
    (List.range 5).map (mirror 5) = [2,1,0,1,2] ∧
    (List.range 6).map (mirror 6) = [3,2,1,1,2,3] ∧
    spectrum testMath 4 0 = (100000,0) ∧ spectrum testMath 5 1 = (140000,0) ∧
    spectrum testMath 4 1 = (150000,1/2) := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem recipe_cases :
    let s := sample testMath 5 1
    s .bartlett = 1/2 ∧ s .barthannwin = 1/2 ∧
    s .blackman = -17/50 ∧ s .blackmanharris = -24071/100000 ∧
    s .bohmanwin = 5/2 ∧ s .chebwin = 2/3 ∧ s .gausswin = -25/32 ∧
    s .hamming = -38/100 ∧ s .hanning = -1/2 ∧ s .kaiser = 11/12 ∧
    s .parzenwin = 53/125 ∧ s .rectwin = 1 ∧ s .tukeywin = 1 ∧ s .triang = 2/3 ∧
    s .flattopwin = -21368421/250000000 ∧ s .nuttallwin = -247539/1000000 ∧
    sample testMath 5 0 .parzenwin = 2/125 ∧ sample testMath 5 0 .tukeywin = 2 ∧
    sample testMath 6 1 .triang = 1/2 ∧ sample testMath 6 5 .bohmanwin = 0 := by
  decide +kernel
end Window

/-- Source order for the helper's six explicit double conversions. The
coordinates below use the resulting values in the exact formula domain. -/
def coordinate (c : Config) (j : Nat) : Rat :=
  ((c.fwidthNumerator : Rat) / c.fwidthDenominator) *
    (((j : Rat) + 1/2) / c.points - (c.taps : Rat) / 2)

/-- The sinc argument uses the center of sample j in the full PFB. -/
theorem coordinate_half_sample (c : Config) (j : Nat) :
    coordinate c j = ((c.fwidthNumerator : Rat) / c.fwidthDenominator) *
      (((j : Rat) + 1/2) / (2 ^ c.pfbSize : Nat) - (c.taps : Rat) / 2) := rfl

theorem first_default_coordinate : coordinate maskDefaults 0 = -15/8 := by decide +kernel

def sincVector (o : Window.Math) (c : Config) :=
  (List.range (c.taps*c.points)).map (fun j => Window.sinc o (coordinate c j))

def windowRequest : CoeffExpr → Option (String × Nat × Nat)
  | .mul (.windowSample key m j) _ => some (key,m,j)
  | _ => none

theorem coefficient_window (c : Config) (h : c.debug = false) (w : Window.Stock)
    (hw : c.window = Window.advertised w) (tap addr : Nat) :
    windowRequest (coefficientExpr c tap addr) =
      some (canonicalWindow (Window.advertised w), c.taps*c.points, coeffIndex c tap addr) ∧
    Window.method (canonicalWindow c.window) = some w := by
  simp [windowRequest, coefficientExpr, h, hw, (Window.stock_dispatch w).2]

theorem fallback_at_address (c : Config) (hv : c.Valid) (h : c.debug = false)
    (o : Window.Math) (custom : Window.Custom) (w : Window.Stock)
    (hw : c.window = Window.advertised w) (hm : c.taps*c.points ≤ 2147483647)
    (tap addr : Nat) (ht : tap < c.taps) (ha : addr < c.depth) :
    let m := c.taps*c.points
    let j := coeffIndex c tap addr
    Window.calculate o custom c.window m (fun _ _ => .undefined) .undefined
      (fun _ => some (sincVector o c)) c.debug [helperIndex c tap addr] =
      .ok [some ((if m = 1 then 1 else Window.sample o m j w) *
        Window.sinc o (coordinate c j))] := by
  have hj := coefficient_global_bound c hv tap addr ht ha
  have len := Window.vector_length o w (c.taps*c.points)
  dsimp only
  rw [hw, h, (Window.stock_fallback o custom w _ hm _ _).1]
  have get : (Window.vector o w (c.taps*c.points))[coeffIndex c tap addr]? =
      some (if c.taps*c.points = 1 then 1 else
        Window.sample o (c.taps*c.points) (coeffIndex c tap addr) w) := by
    unfold Window.vector
    split
    · omega
    split
    · rw [show coeffIndex c tap addr = 0 by omega]
      rfl
    · simp [List.getElem?_range hj]
  simp [helperIndex, List.getElem?_zipWith, get, sincVector, List.getElem?_range hj]

/-- The standalone negative-tap request ignores the lane and stride.
The generator itself requests only one-based positive taps. -/
def calcIndices (c : Config) (a : Int) : List Nat :=
  if a < 0 then (List.range (c.taps*c.points)).map Nat.succ
  else helperIndices c (a.toNat-1)

theorem all_taps_branch (c : Config) (a : Int) (h : a < 0) :
    calcIndices c a = (List.range (c.taps*c.points)).map (· + 1) := by
  simp [calcIndices, h]

theorem rom_branch (c : Config) (tap : Nat) :
    (calcIndices c (tap+1 : Nat)).map (helperExpressionAtOneBased c) =
      (List.range c.depth).map (coefficientExpr c tap) := by
  rw [← helper_coefficients_independent_spec]
  simp [helperCoefficients, calcIndices, show ¬ ((tap : Int)+1 < 0) by omega]

/-! ## Canonical source graph and primitive parameters -/

inductive SourceNode where
  | din | sync | dout | syncOut | coeff
  | syncDelay | counter | dataDelay | concat | register
  | fanDelay (tap : Nat) | rom (tap : Nat) | reinterpret (tap : Nat)
  deriving DecidableEq, Repr

abbrev SourcePort := SourceNode × Nat
abbrev SourceWire := SourcePort × SourcePort

def publicInputs : List (String × Nat) := [("din", 1), ("sync", 2)]
def publicOutputs : List (String × Nat) := [("dout", 1), ("sync_out", 2), ("coeff", 3)]

def staticSourceNodes (taps : Nat) : List SourceNode :=
  [.din, .sync, .dout, .syncOut, .coeff,
   .syncDelay, .counter, .dataDelay] ++ (if taps > 1 then [.concat] else []) ++ [.register]

def dynamicSourceNodes : Nat → List SourceNode
  | 0 => []
  | n + 1 => dynamicSourceNodes n ++ [.fanDelay n, .rom n, .reinterpret n]

def sourceNodes (c : Config) : List SourceNode :=
  staticSourceNodes c.taps ++ dynamicSourceNodes c.taps

def staticSourceWires (taps : Nat) : List SourceWire :=
  [((.din, 1), (.dataDelay, 1)),
   ((.dataDelay, 1), (.dout, 1)),
   ((.sync, 1), (.counter, 1)),
   ((.sync, 1), (.syncDelay, 1)),
   ((.syncDelay, 1), (.syncOut, 1))] ++
   (if taps > 1 then [((.concat, 1), (.register, 1))] else []) ++
   [((.register, 1), (.coeff, 1))]

def dynamicSourceWires (total : Nat) : Nat → List SourceWire
  | 0 => []
  | n + 1 => dynamicSourceWires total n ++
      [((.counter, 1), (.fanDelay n, 1)),
       ((.fanDelay n, 1), (.rom n, 1)),
       ((.rom n, 1), (.reinterpret n, 1)),
       ((.reinterpret n, 1), if total = 1 then (.register, 1) else (.concat, n + 1))]

def sourceWires (c : Config) : List SourceWire :=
  staticSourceWires c.taps ++ dynamicSourceWires c.taps c.taps

theorem dynamic_source_nodes_length (n : Nat) :
    (dynamicSourceNodes n).length = 3 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [dynamicSourceNodes, ih, Nat.mul_add]

theorem dynamic_source_wires_length (total n : Nat) :
    (dynamicSourceWires total n).length = 4 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [dynamicSourceWires, ih, Nat.mul_add]

theorem source_graph_counts (c : Config) :
    (sourceNodes c).length = (if c.taps > 1 then 10 else 9) + 3 * c.taps ∧
    (sourceWires c).length = (if c.taps > 1 then 7 else 6) + 4 * c.taps := by
  by_cases h : c.taps > 1 <;> simp [h, sourceNodes, sourceWires, staticSourceNodes, staticSourceWires,
    dynamic_source_nodes_length, dynamic_source_wires_length] <;> omega

theorem inventory_recursion (n total : Nat) :
    dynamicSourceNodes 0 = [] ∧ dynamicSourceWires total 0 = [] ∧
    dynamicSourceNodes (n+1) = dynamicSourceNodes n ++ [.fanDelay n, .rom n, .reinterpret n] ∧
    dynamicSourceWires total (n+1) = dynamicSourceWires total n ++
      [((.counter,1),(.fanDelay n,1)), ((.fanDelay n,1),(.rom n,1)),
       ((.rom n,1),(.reinterpret n,1)),
       ((.reinterpret n,1), if total = 1 then (.register,1) else (.concat,n+1))] :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem source_public_interface :
    publicInputs = [("din", 1), ("sync", 2)] ∧
    publicOutputs = [("dout", 1), ("sync_out", 2), ("coeff", 3)] := by decide

inductive SourceArithmetic where
  | unsigned | signedTwosComplement
  deriving DecidableEq, Repr

/-- The successful direct probe and the forwarding-link scratch probe supply
the same two pieces of information. Missing field/Enum means no menu. -/
structure CounterMask where
  defaultValue : String
  enumValues : Option (List String)

inductive Period where
  | checkbox | menu
  deriving DecidableEq, Repr

def Period.literal : Period → String
  | .checkbox => "on"
  | .menu => "Explicit"

def supportsExplicit (m : CounterMask) : Bool :=
  (m.enumValues.getD []).any (fun x => x.toLower == "explicit")

def probePeriod (m : CounterMask) : Period :=
  if supportsExplicit m || !(["on", "off"].contains m.defaultValue) then .menu
  else .checkbox

def periodMode (cache : Option Period) (direct : Option CounterMask)
    (scratch : Unit → CounterMask) : Period :=
  match cache with
  | some p => p
  | none => probePeriod (match direct with | some m => m | none => scratch ())

theorem period_probe_exact (m : CounterMask) :
    probePeriod m = .checkbox ↔
      (m.defaultValue = "on" ∨ m.defaultValue = "off") ∧
      ∀ s ∈ m.enumValues.getD [], s.toLower ≠ "explicit" := by
  simp [probePeriod, supportsExplicit]
  grind

theorem period_cache_and_forwarding (p : Period) (m : CounterMask)
    (scratch : Unit → CounterMask) (d : Option CounterMask) :
    periodMode (some p) d scratch = p ∧
    periodMode none (some m) scratch = probePeriod m ∧
    periodMode none none scratch = probePeriod (scratch ()) ∧
    periodMode (some (periodMode none d scratch)) (some m) scratch =
      periodMode none d scratch := by exact ⟨rfl, rfl, rfl, rfl⟩

theorem period_literals :
    Period.checkbox.literal = "on" ∧ Period.menu.literal = "Explicit" ∧
    probePeriod ⟨"off", none⟩ = .checkbox ∧
    probePeriod ⟨"Inherited", none⟩ = .menu := by decide

/-- Arguments retained before deferred MATLAB evaluation of initVector. -/
structure VectorCall where
  pfbSize : Nat
  taps : Nat
  name : String
  nInputs : Nat
  lane : Nat
  numerator : Int
  denominator : Nat
  oneBasedTap : Nat
  debugLiteral : String
  deriving DecidableEq

structure Child where
  name : String
  reference : String
  position : Nat × Nat × Nat × Nat
  latencyExpression : Option String := none
  vectorCall : Option VectorCall := none
  deriving DecidableEq

def child (c : Config) : SourceNode → Child
  | .din => ⟨"din", "built-in/inport", (235,28,265,42), none, none⟩
  | .sync => ⟨"sync", "built-in/inport", (15,93,45,107), none, none⟩
  | .dout => ⟨"dout", "built-in/outport", (360,28,390,42), none, none⟩
  | .syncOut => ⟨"sync_out", "built-in/outport", (130,28,160,42), none, none⟩
  | .coeff => ⟨"coeff", "built-in/outport", (500,343,530,357), none, none⟩
  | .syncDelay => ⟨"Delay", "xbsIndex_r4/Delay", (65,12,110,58),
      some "double(bram_latency)+1+double(fan_latency)", none⟩
  | .counter => ⟨"Counter", "xbsIndex_r4/Counter", (65,75,115,125), none, none⟩
  | .dataDelay => ⟨"Delay1", "xbsIndex_r4/Delay", (290,12,335,58),
      some "double(bram_latency)+1+double(fan_latency)", none⟩
  | .concat => ⟨"Concat", "xbsIndex_r4/Concat", (360,97,415,643), none, none⟩
  | .register => ⟨"Register", "xbsIndex_r4/Register", (435,325,480,375), none, none⟩
  | .fanDelay i => ⟨"fan_delay" ++ toString (i+1), "xbsIndex_r4/Delay",
      (150,65*i+74,180,65*i+126), some "double(fan_latency)", none⟩
  | .rom i => ⟨"ROM" ++ toString (i+1), "xbsIndex_r4/ROM",
      (200,65*i+74,250,65*i+126), some "double(bram_latency)",
      some ⟨c.pfbSize, c.taps, c.window, c.nInputs, c.lane, c.fwidthNumerator,
        c.fwidthDenominator, i+1, if c.debug then "true" else "false"⟩⟩
  | .reinterpret i => ⟨"Reinterpret" ++ toString (i+1), "xbsIndex_r4/Reinterpret",
      (270,65*i+84,310,65*i+116), none, none⟩

def tapChildren (c : Config) : Nat → List Child
  | 0 => []
  | i+1 => tapChildren c i ++ [child c (.fanDelay i), child c (.rom i), child c (.reinterpret i)]

def children (c : Config) :=
  (staticSourceNodes c.taps).map (child c) ++ tapChildren c c.taps

theorem child_recursion (c : Config) (i : Nat) :
    tapChildren c 0 = [] ∧
    tapChildren c (i+1) = tapChildren c i ++
      [child c (.fanDelay i), child c (.rom i), child c (.reinterpret i)] :=
  ⟨rfl, rfl⟩

theorem children_nodes (c : Config) : children c = (sourceNodes c).map (child c) := by
  have h (n : Nat) : tapChildren c n = (dynamicSourceNodes n).map (child c) := by
    induction n with
    | zero => rfl
    | succ n ih => simp [tapChildren, dynamicSourceNodes, ih]
  simp [children, sourceNodes, h]

inductive PrimitiveParameters where
  | port (input : Bool) (number : Nat)
  | delay (latency : Nat) (reset enable : Bool)
  | freeRunningCounter (width start increment : Nat) (reset enable : Bool)
      (arithmetic : SourceArithmetic) (operation : String) (load : Bool)
      (binPoint : Nat) (explicitPeriod period : String)
  | concat (inputs : Nat)
  | register (initial : Nat) (reset enable : Bool)
  | rom (depth width binPoint latency initialRegister : Nat)
      (arithmetic : SourceArithmetic) (distributed reset enable : Bool)
      (initialVector : List CoeffExpr) (useRpm : String)
  | reinterpret (arithmetic : SourceArithmetic) (binPoint : Nat) (forceArith forceBin : String)
  deriving DecidableEq, Repr

def sourceArithmetic (c : Config) : SourceArithmetic :=
  if c.debug then .unsigned else .signedTwosComplement

def sourceBinPoint (c : Config) : Nat :=
  if c.debug then 0 else c.width - 1

def primitiveParameters (c : Config) (mode : Period) : SourceNode → Option PrimitiveParameters
  | .din => some (.port true 1)
  | .sync => some (.port true 2)
  | .dout => some (.port false 1)
  | .syncOut => some (.port false 2)
  | .coeff => some (.port false 3)
  | .syncDelay | .dataDelay => some (.delay c.latency false false)
  | .counter => some (.freeRunningCounter (c.pfbSize - c.nInputs) 0 1 true false
      .unsigned "Up" false 0 (if mode.literal = "on" then "on" else mode.literal) "1")
  | .concat => if c.taps > 1 then some (.concat c.taps) else none
  | .register => some (.register 0 false false)
  | .fanDelay _ => some (.delay c.fan false false)
  | .rom tap => some (.rom c.depth c.width (sourceBinPoint c) c.bram 0
      (sourceArithmetic c) c.distributed false false (helperCoefficients c tap) "on")
  | .reinterpret _ => some (.reinterpret .unsigned 0 "on" "on")

theorem source_tap_pipeline (c : Config) (mode : Period) (tap : Nat) :
    primitiveParameters c mode (.fanDelay tap) = some (.delay c.fan false false) ∧
    primitiveParameters c mode (.rom tap) = some (.rom (2 ^ (c.pfbSize-c.nInputs)) c.width
      (if c.debug then 0 else c.width-1) c.bram 0 (if c.debug then .unsigned else .signedTwosComplement)
      c.distributed false false ((List.range c.depth).map (coefficientExpr c tap)) "on") ∧
    primitiveParameters c mode (.reinterpret tap) = some (.reinterpret .unsigned 0 "on" "on") := by
  simp [primitiveParameters, helper_coefficients_independent_spec, Config.depth,
    sourceArithmetic, sourceBinPoint]

theorem source_control_and_latency (c : Config) (mode : Period) :
    primitiveParameters c mode .counter =
      some (.freeRunningCounter (c.pfbSize - c.nInputs) 0 1 true false .unsigned
        "Up" false 0 (match mode with | .checkbox => "on" | .menu => "Explicit") "1") ∧
    primitiveParameters c mode .syncDelay = some (.delay (c.fan + c.bram + 1) false false) ∧
    primitiveParameters c mode .dataDelay = some (.delay (c.fan + c.bram + 1) false false) ∧
    primitiveParameters c mode .register = some (.register 0 false false) ∧
    primitiveParameters c mode .concat =
      (if c.taps > 1 then some (.concat c.taps) else none) := by
  cases mode <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem counter_mask_contract (c : Config) (m : CounterMask) :
    primitiveParameters c (probePeriod m) .counter =
      some (.freeRunningCounter (c.pfbSize-c.nInputs) 0 1 true false .unsigned "Up" false 0
        (if (m.defaultValue = "on" ∨ m.defaultValue = "off") ∧ supportsExplicit m = false
          then "on" else "Explicit") "1") := by
  have h := (source_control_and_latency c (probePeriod m)).1
  rw [h]
  have iff : probePeriod m = .checkbox ↔
      (m.defaultValue = "on" ∨ m.defaultValue = "off") ∧ supportsExplicit m = false := by
    rw [period_probe_exact]
    simp [supportsExplicit]
  simp only [← iff]
  cases probePeriod m <;> rfl

theorem source_debug_representation (c : Config) (h : c.debug = true) :
    sourceArithmetic c = .unsigned ∧ sourceBinPoint c = 0 := by
  simp [sourceArithmetic, sourceBinPoint, h]

theorem source_normal_representation (c : Config) (h : c.debug = false) :
    sourceArithmetic c = .signedTwosComplement ∧ sourceBinPoint c = c.width - 1 := by
  simp [sourceArithmetic, sourceBinPoint, h]

end Casper.PfbCoeffGen
