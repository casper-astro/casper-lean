/-
  Source-grounded resolved model of casper_library_downconverter/fir_dbl_tap.
  The executable entry point is `execute`, through the typed expression
  interpreter `eval`. It is not Netlist.run or a claim about a vendor simulator.
  Pipeline fill is logical absence; event origins are ghost observations.
-/
import CasperLean.Blocks.FirDblTapArithmetic
import CasperLean.Blocks.FirDblTapPipeline
import CasperLean.Core.Ports

namespace Casper.FirDblTap

inductive Lane | a | b | c | d
  deriving DecidableEq, Repr

inductive PairLane | real | imag
  deriving DecidableEq, Repr

inductive Port | a_out | b_out | c_out | d_out | real | imag
  deriving DecidableEq, Repr

def pairLeft : PairLane → Lane | .real => .a | .imag => .b
def pairRight : PairLane → Lane | .real => .c | .imag => .d

/-- The five evaluated public mask fields; signed raw integer parameters are retained. -/
structure Raw where
  factor : Factor
  addLatency : Int
  multLatency : Int
  coeffWidth : Int
  coeffBinPt : Int

/-- Inherited primitive precision. User-mode formats are fixed by the CASPER source. -/
inductive Mode | full | user (quant : Quant) (overflow : Overflow)
  deriving DecidableEq, Repr

/-- Explicit resolved template choices, not guessed defaults of xbsIndex_r4. -/
structure Resolution where
  coefficientSigned : Bool
  coefficientQuant : Quant
  coefficientOverflow : Overflow
  subtract : PairLane → Bool
  addMode : PairLane → Mode
  multMode : PairLane → Mode
  multSigned : PairLane → Bool

def addPrecision (r : Resolution) (p : PairLane) : Precision :=
  match r.addMode p with
  | .full => .full
  | .user q o => .user ⟨18, true, 16⟩ q o

def multPrecision (r : Resolution) (p : PairLane) : Precision :=
  match r.multMode p with
  | .full => .full
  | .user q o => .user ⟨18, r.multSigned p, 17⟩ q o

structure Config where
  factor : Factor
  coeffWidth : Nat
  coeffBinPt : Int
  addLatency : Nat
  multLatency : Nat
  resolution : Resolution

def totalLatency (cfg : Config) : Nat := cfg.addLatency + cfg.multLatency

def coeffFormat (cfg : Config) : Format :=
  ⟨cfg.coeffWidth, cfg.resolution.coefficientSigned, cfg.coeffBinPt⟩

def coeff (cfg : Config) : Word :=
  coefficient (coeffFormat cfg) cfg.resolution.coefficientQuant
    cfg.resolution.coefficientOverflow cfg.factor

inductive Unresolved | negativeWidth | negativeAddLatency | negativeMultLatency | zeroDenominator
  deriving DecidableEq, Repr

inductive Plan | empty | built (cfg : Config) | unresolved (reason : Unresolved)

/-- This adapter checks the represented fixed-point domain. Its failures are
    unresolved vendor inputs, not invented MATLAB `error` branches. -/
def resolve (raw : Raw) (r : Resolution) : Plan :=
  if raw.coeffWidth = 0 then .empty
  else if raw.coeffWidth < 0 then .unresolved .negativeWidth
  else if raw.addLatency < 0 then .unresolved .negativeAddLatency
  else if raw.multLatency < 0 then .unresolved .negativeMultLatency
  else if raw.factor.den = 0 then .unresolved .zeroDenominator
  else .built ⟨raw.factor, raw.coeffWidth.toNat, raw.coeffBinPt,
    raw.addLatency.toNat, raw.multLatency.toNat, r⟩

inductive InitResult | maskMismatch | unchanged | resolved (plan : Plan)

/-- Abstract post-validation adapter. The source-level entry point is runTap. -/
def initializePlan (maskMatches cacheHit : Bool) (raw : Raw) (r : Resolution) : InitResult :=
  if !maskMatches then .maskMismatch
  else if cacheHit then .unchanged
  else .resolved (resolve raw r)

theorem initialize_mask_priority (cacheHit : Bool) (raw : Raw) (r : Resolution) :
    initializePlan false cacheHit raw r = .maskMismatch := rfl

theorem initialize_cache_priority (raw : Raw) (r : Resolution) :
    initializePlan true true raw r = .unchanged := rfl

theorem resolve_zero_priority (raw : Raw) (r : Resolution) (h : raw.coeffWidth = 0) :
    resolve raw r = .empty := by simp [resolve, h]

theorem resolve_negative_width (raw : Raw) (r : Resolution) (h : raw.coeffWidth < 0) :
    resolve raw r = .unresolved .negativeWidth := by
  have hn : raw.coeffWidth ≠ 0 := by omega
  simp [resolve, hn, h]

theorem resolve_supported (raw : Raw) (r : Resolution)
    (hw : 0 < raw.coeffWidth) (ha : 0 ≤ raw.addLatency)
    (hm : 0 ≤ raw.multLatency) (hd : raw.factor.den ≠ 0) :
    resolve raw r = .built ⟨raw.factor, raw.coeffWidth.toNat, raw.coeffBinPt,
      raw.addLatency.toNat, raw.multLatency.toNat, r⟩ := by
  have hn : raw.coeffWidth ≠ 0 := by omega
  simp [resolve, hn, show ¬ raw.coeffWidth < 0 by omega,
    show ¬ raw.addLatency < 0 by omega, show ¬ raw.multLatency < 0 by omega, hd]

/-- All signed-integer inputs are partitioned; no negative case is lost to Nat. -/
theorem resolve_partition (raw : Raw) (r : Resolution) :
    (raw.coeffWidth = 0 ∧ resolve raw r = .empty) ∨
    (raw.coeffWidth < 0 ∧ resolve raw r = .unresolved .negativeWidth) ∨
    (0 < raw.coeffWidth ∧ raw.addLatency < 0 ∧
      resolve raw r = .unresolved .negativeAddLatency) ∨
    (0 < raw.coeffWidth ∧ 0 ≤ raw.addLatency ∧ raw.multLatency < 0 ∧
      resolve raw r = .unresolved .negativeMultLatency) ∨
    (0 < raw.coeffWidth ∧ 0 ≤ raw.addLatency ∧ 0 ≤ raw.multLatency ∧
      raw.factor.den = 0 ∧ resolve raw r = .unresolved .zeroDenominator) ∨
    (0 < raw.coeffWidth ∧ 0 ≤ raw.addLatency ∧ 0 ≤ raw.multLatency ∧
      raw.factor.den ≠ 0 ∧ resolve raw r = .built
        ⟨raw.factor, raw.coeffWidth.toNat, raw.coeffBinPt,
          raw.addLatency.toNat, raw.multLatency.toNat, r⟩) := by
  by_cases hz : raw.coeffWidth = 0
  · exact Or.inl ⟨hz, resolve_zero_priority raw r hz⟩
  by_cases hw : raw.coeffWidth < 0
  · exact Or.inr (Or.inl ⟨hw, resolve_negative_width raw r hw⟩)
  have hp : 0 < raw.coeffWidth := by omega
  by_cases ha : raw.addLatency < 0
  · exact Or.inr (Or.inr (Or.inl ⟨hp, ha, by simp [resolve, hz, hw, ha]⟩))
  have hpa : 0 ≤ raw.addLatency := by omega
  by_cases hm : raw.multLatency < 0
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hp, hpa, hm, by simp [resolve, hz, hw, ha, hm]⟩)))
  have hpm : 0 ≤ raw.multLatency := by omega
  by_cases hd : raw.factor.den = 0
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hp, hpa, hpm, hd, by simp [resolve, hz, hw, ha, hm, hd]⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hp, hpa, hpm, hd, resolve_supported raw r hp hpa hpm hd⟩))))

def inputPorts : List String := ["a", "b", "c", "d"]
def outputPorts : List String := ["a_out", "b_out", "c_out", "d_out", "real", "imag"]

def planPorts : Plan → List String × List String
  | .built _ => (inputPorts, outputPorts)
  | _ => ([], [])

theorem resolved_interface (cfg : Config) :
    planPorts (.built cfg) = (["a", "b", "c", "d"],
      ["a_out", "b_out", "c_out", "d_out", "real", "imag"]) := rfl

theorem empty_interface : planPorts .empty = ([], []) := rfl

structure Event where
  lane : Lane
  clock : Nat
  deriving DecidableEq, Repr

structure Token where
  value : Word
  origins : List Event
  deriving DecidableEq, Repr

abbrev Inputs := Lane → Stream (Option Word)

inductive Expr
  | input (lane : Lane)
  | constant (word : Word)
  | pipe (latency : Nat) (source : Expr)
  | add (subtract : Bool) (precision : Precision) (left right : Expr)
  | mul (precision : Precision) (left right : Expr)

def combine (f : Word → Word → Word) (x y : Option Token) : Option Token := do
  let a ← x
  let b ← y
  pure ⟨f a.value b.value, a.origins ++ b.origins⟩

/-- Executable circuit interpreter: arithmetic nodes followed by actual cascades. -/
def eval (inputs : Inputs) : Expr → Stream (Option Token)
  | .input lane => fun t => (inputs lane t).map (fun w => ⟨w, [⟨lane,t⟩]⟩)
  | .constant word => fun _ => some ⟨word, []⟩
  | .pipe latency source => pipeline none latency (eval inputs source)
  | .add sub precision left right => fun t =>
      combine (addValue sub precision) (eval inputs left t) (eval inputs right t)
  | .mul precision left right => fun t =>
      combine (mulValue precision) (eval inputs left t) (eval inputs right t)

def pairExpr (cfg : Config) (p : PairLane) : Expr :=
  .pipe cfg.multLatency
    (.mul (multPrecision cfg.resolution p) (.constant (coeff cfg))
      (.pipe cfg.addLatency (.add (cfg.resolution.subtract p)
        (addPrecision cfg.resolution p) (.input (pairLeft p)) (.input (pairRight p)))))

def circuit (cfg : Config) : Port → Expr
  | .a_out => .pipe 1 (.input .a)
  | .b_out => .pipe 1 (.input .b)
  | .c_out => .pipe 1 (.input .c)
  | .d_out => .pipe 1 (.input .d)
  | .real => pairExpr cfg .real
  | .imag => pairExpr cfg .imag

def execute (cfg : Config) (inputs : Inputs) (port : Port) (t : Nat) : Option Token :=
  eval inputs (circuit cfg port) t

def publicOutput (cfg : Config) (inputs : Inputs) (port : Port) (t : Nat) : Option Word :=
  (execute cfg inputs port t).map Token.value

/-- Closed, direct arithmetic expression: no call to `eval`, `execute` or `circuit`. -/
def pairSpecAt (cfg : Config) (inputs : Inputs) (p : PairLane) (n : Nat) : Option Token := do
  let x ← inputs (pairLeft p) n
  let y ← inputs (pairRight p) n
  pure ⟨mulSpec (multPrecision cfg.resolution p) (coeff cfg)
    (addSpec (cfg.resolution.subtract p) (addPrecision cfg.resolution p) x y),
    [⟨pairLeft p, n⟩, ⟨pairRight p, n⟩]⟩

def forwardSpec (inputs : Inputs) (lane : Lane) (t : Nat) : Option Token :=
  if t = 0 then none else (inputs lane (t - 1)).map (fun w => ⟨w, [⟨lane,t-1⟩]⟩)

def pairSpec (cfg : Config) (inputs : Inputs) (p : PairLane) (t : Nat) : Option Token :=
  if t < totalLatency cfg then none else pairSpecAt cfg inputs p (t - totalLatency cfg)

/-- Independently indexed specification of all six public output ports. -/
def specification (cfg : Config) (inputs : Inputs) : Port → Stream (Option Token)
  | .a_out => forwardSpec inputs .a
  | .b_out => forwardSpec inputs .b
  | .c_out => forwardSpec inputs .c
  | .d_out => forwardSpec inputs .d
  | .real => pairSpec cfg inputs .real
  | .imag => pairSpec cfg inputs .imag

theorem pairExpr_contract (cfg : Config) (inputs : Inputs) (p : PairLane) (t : Nat) :
    eval inputs (pairExpr cfg p) t = pairSpec cfg inputs p t := by
  simp only [pairExpr, eval]
  rw [pipeline_eq_delayed]
  unfold delayed pairSpec totalLatency
  by_cases hm : t < cfg.multLatency
  · have ht : t < cfg.addLatency + cfg.multLatency := by omega
    simp [hm, ht]
  · simp only [ite_eq_right hm]
    rw [pipeline_eq_delayed]
    unfold delayed
    by_cases ha : t - cfg.multLatency < cfg.addLatency
    · have ht : t < cfg.addLatency + cfg.multLatency := by omega
      simp [ha, ht, combine]
    · have ht : ¬ t < cfg.addLatency + cfg.multLatency := by omega
      have heq : t - cfg.multLatency - cfg.addLatency =
          t - (cfg.addLatency + cfg.multLatency) := by omega
      simp only [ite_eq_right ha, ite_eq_right ht, heq]
      cases hx : inputs (pairLeft p) (t - (cfg.addLatency + cfg.multLatency)) <;>
        cases hy : inputs (pairRight p) (t - (cfg.addLatency + cfg.multLatency)) <;>
        simp [combine, pairSpecAt, hx, hy, addValue_eq_spec, mulValue_eq_spec]

theorem forward_contract (inputs : Inputs) (lane : Lane) (t : Nat) :
    eval inputs (.pipe 1 (.input lane)) t = forwardSpec inputs lane t := by
  rw [eval, pipeline_eq_delayed]
  by_cases h : t = 0
  · simp [h, delayed, forwardSpec]
  · have ht : ¬ t < 1 := by omega
    simp [delayed, ht, forwardSpec, h, eval]

/-- Principal contract: every output, every resolved configuration, every clock,
    and arbitrary independent optional input histories, including event identities. -/
theorem complete_contract (cfg : Config) (inputs : Inputs) (port : Port) (t : Nat) :
    execute cfg inputs port t = specification cfg inputs port t := by
  cases port <;> simp only [execute, circuit, specification]
  · exact forward_contract inputs .a t
  · exact forward_contract inputs .b t
  · exact forward_contract inputs .c t
  · exact forward_contract inputs .d t
  · exact pairExpr_contract cfg inputs .real t
  · exact pairExpr_contract cfg inputs .imag t

theorem public_contract (cfg : Config) (inputs : Inputs) (port : Port) (t : Nat) :
    publicOutput cfg inputs port t = (specification cfg inputs port t).map Token.value := by
  rw [publicOutput, complete_contract]

theorem arithmetic_delivery (cfg : Config) (inputs : Inputs) (p : PairLane) (n : Nat) :
    eval inputs (pairExpr cfg p) (n + totalLatency cfg) = pairSpecAt cfg inputs p n := by
  rw [pairExpr_contract]
  have h : ¬ n + totalLatency cfg < totalLatency cfg := by omega
  simp [pairSpec, h]

theorem arithmetic_startup (cfg : Config) (inputs : Inputs) (p : PairLane) (t : Nat)
    (h : t < totalLatency cfg) : eval inputs (pairExpr cfg p) t = none := by
  rw [pairExpr_contract]
  simp [pairSpec, h]

theorem arithmetic_origins (cfg : Config) (inputs : Inputs) (p : PairLane)
    (t : Nat) (tok : Token) (h : eval inputs (pairExpr cfg p) t = some tok) :
    totalLatency cfg ≤ t ∧ tok.origins =
      [⟨pairLeft p, t - totalLatency cfg⟩, ⟨pairRight p, t - totalLatency cfg⟩] := by
  rw [pairExpr_contract] at h
  by_cases ht : t < totalLatency cfg
  · simp [pairSpec, ht] at h
  · refine ⟨by omega, ?_⟩
    simp only [pairSpec, ite_eq_right ht] at h
    cases hx : inputs (pairLeft p) (t - totalLatency cfg) <;>
      cases hy : inputs (pairRight p) (t - totalLatency cfg) <;>
      simp [pairSpecAt, hx, hy] at h
    subst tok
    rfl

/-- Every present pair is delivered; no output-side service or fairness assumption. -/
theorem productive_pair (cfg : Config) (inputs : Inputs) (p : PairLane) (n : Nat)
    (x y : Word) (hx : inputs (pairLeft p) n = some x)
    (hy : inputs (pairRight p) n = some y) :
    eval inputs (pairExpr cfg p) (n + totalLatency cfg) =
      some ⟨mulSpec (multPrecision cfg.resolution p) (coeff cfg)
        (addSpec (cfg.resolution.subtract p) (addPrecision cfg.resolution p) x y),
        [⟨pairLeft p,n⟩, ⟨pairRight p,n⟩]⟩ := by
  rw [arithmetic_delivery]
  simp [pairSpecAt, hx, hy]

theorem pair_gap (cfg : Config) (inputs : Inputs) (p : PairLane) (n : Nat)
    (h : inputs (pairLeft p) n = none ∨ inputs (pairRight p) n = none) :
    eval inputs (pairExpr cfg p) (n + totalLatency cfg) = none := by
  rw [arithmetic_delivery]
  rcases h with h | h
  · simp [pairSpecAt, h]
  · simp [pairSpecAt, h]

theorem contract_prefix (cfg : Config) (x y : Inputs) (t : Nat)
    (h : ∀ lane n, n ≤ t → x lane n = y lane n) (port : Port) :
    execute cfg x port t = execute cfg y port t := by
  rw [complete_contract, complete_contract]
  have hf (lane : Lane) : forwardSpec x lane t = forwardSpec y lane t := by
    unfold forwardSpec
    split
    · rfl
    · rw [h lane (t - 1) (by omega)]
  have hp (p : PairLane) : pairSpec cfg x p t = pairSpec cfg y p t := by
    unfold pairSpec
    split
    · rfl
    · unfold pairSpecAt
      rw [h (pairLeft p) (t - totalLatency cfg) (by omega),
        h (pairRight p) (t - totalLatency cfg) (by omega)]
  cases port <;> simp only [specification]
  · exact hf .a
  · exact hf .b
  · exact hf .c
  · exact hf .d
  · exact hp .real
  · exact hp .imag

def runPrefix (cfg : Config) (inputs : Inputs) (port : Port) (n : Nat) : List (Option Token) :=
  (List.range n).map (execute cfg inputs port)

theorem runPrefix_length (cfg : Config) (inputs : Inputs) (port : Port) (n : Nat) :
    (runPrefix cfg inputs port n).length = n := by simp [runPrefix]

theorem forwarded_delivery (inputs : Inputs) (lane : Lane) (n : Nat) :
    eval inputs (.pipe 1 (.input lane)) (n + 1) =
      (inputs lane n).map (fun w => ⟨w, [⟨lane,n⟩]⟩) := by
  rw [eval, pipeline_delivery]
  rfl

theorem forwarded_initial (inputs : Inputs) (lane : Lane) :
    eval inputs (.pipe 1 (.input lane)) 0 = none := rfl

theorem finite_prefix_contract (cfg : Config) (inputs : Inputs) (port : Port) (n : Nat) :
    runPrefix cfg inputs port n = (List.range n).map (specification cfg inputs port) := by
  unfold runPrefix
  congr 1
  funext t
  exact complete_contract cfg inputs port t


/- Evaluated scalar mask interface. Integer classes carry their actual integer,
   and floating values are exact rationals after evaluation. Class tags on the
   remaining four fields survive in the typed snapshot. -/
inductive Scalar
  | floating (kind : String) (x : Factor)
  | logical (x : Bool)
  | small (kind : String) (x : Int)
  | int64 (x : Int)
  | uint64 (x : Int)
  deriving DecidableEq

def scalarValue : Scalar → Factor
  | .floating _ f => f
  | .logical b => ⟨if b then 1 else 0, 1⟩
  | .small _ x | .int64 x | .uint64 x => ⟨x, 1⟩

/-- No decimal literal is parsed through double on the 64-bit path.
    The decimal constructor denotes mat2str(double(x),17) before printing. -/
inductive CoeffText
  | blank
  | decimal (x : Factor)
  | shifted (kind : String) (hi lo : Int)
  deriving DecidableEq

def coeffText (active : Bool) (x : Scalar) : CoeffText :=
  if !active then .blank else
  match x with
  | .int64 n => .shifted "int64" (n / 4294967296) (n % 4294967296)
  | .uint64 n => .shifted "uint64" (n / 4294967296) (n % 4294967296)
  | other => .decimal (scalarValue other)

theorem coefficient_text_contract (x : Scalar) :
    coeffText false x = .blank ∧ coeffText true x =
      match x with
      | .int64 n => .shifted "int64" (n / 2^32) (n % 2^32)
      | .uint64 n => .shifted "uint64" (n / 2^32) (n % 2^32)
      | .small _ n => .decimal ⟨n, 1⟩
      | .logical b => .decimal ⟨if b then 1 else 0, 1⟩
      | .floating _ f => .decimal f := by
  constructor
  · rfl
  · cases x <;> rfl

/-- Below the leading bit, binary64 retains 52 additional bits. At intmax
    MATLAB's saturating cast back can conceal a lost bit. -/
def needsWords (n limit : Int) : Bool :=
  n == limit || n.natAbs % (2 ^ (n.natAbs.log2 - 52)) != 0

inductive Feed
  | direct
  | asDouble
  | split (hi lo : Int)
  deriving DecidableEq

def integerFeed (n limit : Int) : Feed :=
  if needsWords n limit then .split ((n / 4294967296) % 8589934592) (n % 4294967296)
  else .asDouble

def selectFeed : Scalar → Feed
  | .int64 n => integerFeed n 9223372036854775807
  | .uint64 n => integerFeed n 18446744073709551615
  | .small .. => .asDouble
  | _ => .direct

theorem integer_feed_contract (n limit : Int) :
    integerFeed n limit =
      if n = limit ∨ n.natAbs % 2 ^ (n.natAbs.log2 - 52) ≠ 0
      then .split ((n / 2^32) % 2^33) (n % 2^32) else .asDouble := by
  simp [integerFeed, needsWords]

theorem feed_classes (n : Int) (k : String) (f : Factor) (b : Bool) :
    selectFeed (.int64 n) = integerFeed n (2^63-1) ∧
    selectFeed (.uint64 n) = integerFeed n (2^64-1) ∧
    selectFeed (.small k n) = .asDouble ∧ selectFeed (.logical b) = .direct ∧
    selectFeed (.floating k f) = .direct := ⟨rfl,rfl,rfl,rfl,rfl⟩

def joinSigned (hi lo : Int) : Int :=
  let bits := hi * 4294967296 + lo
  if bits < 18446744073709551616 then bits else bits - 36893488147419103232

/-- High 33 bits include sign extension. Both signed and unsigned 64-bit
    domains fit the resulting two's-complement 65-bit integer. -/
theorem split_exact (n : Int) (hl : -9223372036854775808 ≤ n)
    (hu : n < 18446744073709551616) :
    joinSigned ((n / 4294967296) % 8589934592) (n % 4294967296) = n := by
  unfold joinSigned
  dsimp only
  by_cases h : n < 0
  · have he : (n / 4294967296) % 8589934592 = n / 4294967296 + 8589934592 := by omega
    rw [he]
    split <;> omega
  · have he : (n / 4294967296) % 8589934592 = n / 4294967296 := by omega
    rw [he]
    split <;> omega

theorem selected_split_exact (x : Scalar) (hi lo : Int)
    (hl : -9223372036854775808 ≤ (scalarValue x).num)
    (hu : (scalarValue x).num < 18446744073709551616)
    (h : selectFeed x = .split hi lo) :
    (⟨joinSigned hi lo, 1⟩ : Factor) = scalarValue x := by
  cases x <;> simp only [selectFeed, integerFeed, scalarValue] at *
  all_goals try contradiction
  all_goals
    split at h
    · cases h
      rw [split_exact _ hl hu]
    · contradiction

/-- Invalid scalar settings retain their class and identity for cache comparison.
    A missing integer denotes e.g. nonfinite, fractional or nonscalar data. -/
structure Setting where
  kind : String
  number : Option Int
  identity : String := ""
  deriving DecidableEq

structure TapMask where
  factor : Scalar
  addLatency : Setting
  multLatency : Setting
  width : Setting
  bp : Setting

inductive Arg
  | defaults
  | factor (x : Scalar)
  | field (v : Setting)
  | text (x : CoeffText)
  | nan
  deriving DecidableEq

abbrev Arguments := List (String × Arg)

def maskArgs (m : TapMask) : Arguments :=
  [("factor", .factor m.factor), ("add_latency", .field m.addLatency),
   ("mult_latency", .field m.multLatency), ("coeff_bit_width", .field m.width),
   ("coeff_bin_pt", .field m.bp)]

/-- get_var with this initializer's empty defaults. Only odd slots are names. -/
def getVar (key : String) (args : Arguments) : Arg :=
  (args.lookup key).getD .nan

def localReads : List String := ["factor", "coeff_bit_width", "coeff_bin_pt"]

def readLocals (args : Arguments) : List Arg := localReads.map (getVar · args)

theorem lookup_first (key : String) (v : Arg) (xs : Arguments) :
    getVar key ((key,v)::xs) = v := by simp [getVar]

theorem lookup_skip (key k : String) (v : Arg) (xs : Arguments) (h : k ≠ key) :
    getVar key ((k,v)::xs) = getVar key xs := by simp [getVar, List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm h)]

theorem lookup_missing (key : String) : getVar key [] = .nan := rfl

theorem mask_reads (m : TapMask) (extra : Arguments) :
    localReads = ["factor","coeff_bit_width","coeff_bin_pt"] ∧
    readLocals (maskArgs m ++ extra) = [.factor m.factor, .field m.width, .field m.bp] ∧
    getVar "latency" (maskArgs m) = .nan := ⟨rfl,rfl,rfl⟩

inductive Preparation
  | malformed | invalidWidth | invalidPoint | clear | draw (feed : Feed)
  deriving DecidableEq

def validateFeed (feed : Feed) (w bp : Option Int) : Preparation :=
  match feed with
  | .split .. =>
    if !w.any (fun n => 0 < n && n ≤ 4096) then .invalidWidth
    else if bp.isNone then .invalidPoint else .draw feed
  | _ => .draw feed

def prepare (args : Arguments) : Preparation :=
  match readLocals args with
  | [.factor x, .field w, .field bp] =>
      if w.number = some 0 then .clear else validateFeed (selectFeed x) w.number bp.number
  | _ => .malformed

theorem preparation_contract (m : TapMask) :
    prepare (maskArgs m) =
      if m.width.number = some 0 then .clear
      else match selectFeed m.factor with
      | .split hi lo =>
        if m.width.number.any (fun n => 0 < n && n ≤ 4096) then
          if m.bp.number.isNone then .invalidPoint else .draw (.split hi lo)
        else .invalidWidth
      | .direct => .draw .direct
      | .asDouble => .draw .asDouble := by
  unfold prepare
  change (if m.width.number = some 0 then .clear else
    validateFeed (selectFeed m.factor) m.width.number m.bp.number) = _
  split
  · rfl
  · cases selectFeed m.factor <;> simp [validateFeed] <;> split <;> simp_all

theorem malformed_arguments (a : Arguments)
    (h : ∀ x w bp, readLocals a ≠ [.factor x, .field w, .field bp]) :
    prepare a = .malformed := by
  unfold prepare
  split
  · next e => exact (h _ _ _ e).elim
  · rfl

def stateArgs (m : TapMask) : Arguments :=
  ("defaults", .defaults) :: maskArgs m ++
    [("coeff_text", .text (coeffText (m.width.number != some 0) m.factor))]

theorem state_arguments (m : TapMask) :
    stateArgs m = [("defaults", .defaults), ("factor", .factor m.factor),
      ("add_latency", .field m.addLatency), ("mult_latency", .field m.multLatency),
      ("coeff_bit_width", .field m.width), ("coeff_bin_pt", .field m.bp),
      ("coeff_text", .text (if m.width.number = some 0 then .blank else coeffText true m.factor))] := by
  by_cases h : m.width.number = some 0 <;> simp [stateArgs, maskArgs, h, coeffText]

/-- UserData on the scalar struct path. Missing/failed reads miss. The
    legacy hash is arbitrary, so no collision-freedom premise is required. -/
structure Saved where
  version : Option Nat
  state : Option Nat
  snapshot : Option Arguments
  parameters : Option Arguments
  persistent : Bool

abbrev HashFn := Arguments → Nat

def cacheHit (hash : HashFn) (s : Saved) (m : TapMask) : Bool :=
  s.version == some 3 && s.state == some (hash (stateArgs m)) &&
  s.snapshot == some (stateArgs m) &&
  s.parameters.bind (·.lookup "coeff_text") ==
    some (.text (coeffText (m.width.number != some 0) m.factor))

theorem cache_iff (hash : HashFn) (s : Saved) (m : TapMask) :
    cacheHit hash s m = true ↔ s.version = some 3 ∧ s.state = some (hash (stateArgs m)) ∧
      s.snapshot = some (stateArgs m) ∧
      s.parameters.bind (·.lookup "coeff_text") = some (.text
        (if m.width.number = some 0 then .blank else coeffText true m.factor)) := by
  by_cases h : m.width.number = some 0 <;> simp [cacheHit, h, and_assoc, coeffText]

def saveTap (hash : HashFn) (library : Bool) (m : TapMask) : Saved :=
  let key := stateArgs m
  if library then ⟨none,none,none,some key,true⟩
  else ⟨some 3,some (hash key),some key,some key,true⟩

def expire (s : Saved) : Saved :=
  if s.parameters.isSome && s.state.isSome then {s with state := none} else s

theorem save_contract (hash : HashFn) (m : TapMask) :
    saveTap hash false m =
      ⟨some 3, some (hash (stateArgs m)), some (stateArgs m), some (stateArgs m), true⟩ ∧
    saveTap hash true m = ⟨none, none, none, some (stateArgs m), true⟩ ∧
    cacheHit hash (saveTap hash false m) m = true ∧
    cacheHit hash (saveTap hash true m) m = false := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  simp [cacheHit, saveTap]
  rfl

theorem expired_misses (hash : HashFn) (s : Saved) (m : TapMask) :
    cacheHit hash (expire s) m = false ∧ (expire s).parameters = s.parameters ∧
    (expire s).snapshot = s.snapshot ∧ (expire s).version = s.version ∧
    (expire s).state = if s.parameters.isSome then none else s.state := by
  cases s with
  | mk v st snap ps p =>
    cases st <;> cases ps <;> simp [expire, cacheHit]

theorem collision_misses (hash : HashFn) (x y : TapMask) (h : x ≠ y) :
    cacheHit hash (saveTap hash false x) y = false := by
  have ne : stateArgs x ≠ stateArgs y := by
    cases x
    cases y
    simp [stateArgs, maskArgs] at *
    grind
  simp [cacheHit, saveTap, ne]

/-- Empty evaluated field check before hash comparison. -/
inductive Evaluation | ok | emptyAgain | inconsistent | failed
  deriving DecidableEq

def checkEmpty (empty evaluated nonemptyText : Bool) (recheck : Option Bool) : Evaluation :=
  if empty && evaluated && nonemptyText then
    match recheck with
    | none => .failed
    | some true => .emptyAgain
    | some false => .inconsistent
  else .ok

theorem evaluation_contract (e a t : Bool) (r : Option Bool) :
    checkEmpty e a t r = if e ∧ a ∧ t then
      match r with
      | none => .failed
      | some true => .emptyAgain
      | some false => .inconsistent
    else .ok := by cases e <;> cases a <;> cases t <;> rfl

/-- Symbolic latency expressions refer to the enclosing mask workspace. -/
def sourcePlan (m : TapMask) (feed : Feed) (r : Resolution) : Option Plan := do
  let w ← m.width.number
  let bp ← m.bp.number
  let a ← m.addLatency.number
  let b ← m.multLatency.number
  let f := match feed with
    | .split hi lo => (⟨joinSigned hi lo, 1⟩ : Factor)
    | _ => scalarValue m.factor
  let mode := {r with
    coefficientSigned := true, coefficientOverflow := .saturate,
    coefficientQuant := match feed with | .split .. => .roundInf | _ => r.coefficientQuant}
  return resolve ⟨f,a,b,w,bp⟩ mode

theorem source_plan_contract (m : TapMask) (feed : Feed) (r : Resolution) :
    sourcePlan m feed r =
    match m.width.number, m.bp.number, m.addLatency.number, m.multLatency.number with
    | some w, some bp, some a, some b =>
      match feed with
      | .split hi lo => some (resolve ⟨⟨joinSigned hi lo,1⟩,a,b,w,bp⟩
          {r with
            coefficientSigned := true, coefficientQuant := .roundInf,
            coefficientOverflow := .saturate})
      | _ => some (resolve ⟨scalarValue m.factor,a,b,w,bp⟩
          {r with coefficientSigned := true, coefficientOverflow := .saturate})
    | _, _, _, _ => none := by
  unfold sourcePlan
  cases m.width.number <;> cases m.bp.number <;> cases m.addLatency.number <;>
    cases m.multLatency.number <;> cases feed <;> rfl
end Casper.FirDblTap

namespace Casper.FirDblTap
namespace Simulink
open Casper.Simulink

def pin (f : Format) : Casper.HW.Ty :=
  { w := f.width, bp := f.bp, arith := if f.signed then .signed else .unsigned }

def inputs (f : Lane → Format) : Ports := ⟨Lane, fun i => Simulink.pin (f i), true⟩

def outputs (c : Config) (f : Lane → Format) : Ports :=
  let z := fun i => (⟨f i, 0⟩ : Word)
  let result := fun p => mulSpec (multPrecision c.resolution p) (coeff c)
    (addSpec (c.resolution.subtract p) (addPrecision c.resolution p)
      (z (pairLeft p)) (z (pairRight p)))
  let fmt : Port → Format
    | .a_out => f .a
    | .b_out => f .b
    | .c_out => f .c
    | .d_out => f .d
    | .real => (result .real).format
    | .imag => (result .imag).format
  ⟨Port, fun o => Simulink.pin (fmt o), true⟩

variable {f : Lane → Format}

def encode (x : Casper.Simulink.Stream (inputs f)) : Inputs :=
  fun i t => some ⟨f i, ((x t).data i).toNat⟩

/-- The marker follows the paired arithmetic result. Forward pins retain
their independent one-cycle delay. -/
def frame (c : Config) (x : Casper.Simulink.Stream (inputs f))
    (y : Port → Option Token) : PortFrame (outputs c f) :=
  ⟨fun o => BitVec.ofNat _ (((y o).map fun v => v.value.bits).getD 0),
   (((y .real).bind fun v => v.origins.head?).map fun e => (x e.clock).sync).getD false⟩

def block (c : Config) (f : Lane → Format) : SimulinkBlock (inputs f) (outputs c f) :=
  ⟨fun x t => frame c x (fun o => execute c (encode x) o t)⟩

theorem spec (c : Config) (f : Lane → Format) :
    Spec (block c f) (fun x t => frame c x (fun o => specification c (encode x) o t)) := by
  intro x
  funext t
  exact congrArg (frame c x) (funext fun o => complete_contract c (encode x) o t)

theorem sync (c : Config) (f : Lane → Format) : SyncContract (block c f) (totalLatency c) := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  rw [spec c f x]
  funext t
  simp only [pulses, PortFrame.sync, frame, specification, pairSpec, shift]
  repeat (first | split | rfl | omega)

end Simulink
end Casper.FirDblTap
