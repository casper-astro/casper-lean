import Std

/-!
Source identity, resolved configuration, word arithmetic and pipeline primitives
for `casper_library_delays/finedelay_fstop_prog`.  No vendor execution is assumed.
The ROM is an explicit finite, resolved input to the model; its transcendental
generation and unspecified System Generator defaults are external boundaries.
-/
namespace Casper.Blocks.FineDelayFstopProg

def sourceRevision : String := "6989d899ee09873333fdad1b6c182869bcfa027f"
def sourceCatalog : String := "casper_library_delays/finedelay_fstop_prog"

structure RawConfig where
  nInput : Int
  fftLen : Int
  fftBits : Int
  thetaBits : Int
  sineCosBits : Int
  fftCycleBits : Int
  deriving DecidableEq, Repr

def initializerDefaults : RawConfig := ⟨2, 1024, 18, 14, 18, 17⟩
def libraryDefaults : RawConfig := ⟨2, 512, 18, 14, 18, 12⟩

/-- Total arithmetic projection. The initializer rejects nonpositive counts. -/
def laneCount (r : RawConfig) : Nat := r.nInput.toNat

def publicInputs (n : Nat) : Nat := if n = 0 then 1 else 5 + n
def publicOutputs (n : Nat) : Nat := 1 + n
def generatedNodeCount (n : Nat) : Nat := if n = 0 then 3 else 32 * n + 7
def generatedWireCount (n : Nat) : Nat := 48 * n + 2

inductive Resolution where
  | invalidGeometry
  | missingSincosPorts
  | vendorResolution
  | populated
  deriving DecidableEq, Repr

inductive Invalid where
  | lanes | length | cycle | fringeGeometry
  deriving DecidableEq, Repr

/-- Integral image of log2's normalized fraction test, after scalar validation. -/
def binarySize (n : Nat) : Bool := decide (2 ^ n.log2 = n)

theorem binarySize_iff (n : Nat) : binarySize n = true ↔ ∃ k : Nat, n = 2 ^ k := by
  simp only [binarySize, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨n.log2, h.symm⟩
  · rintro ⟨k, rfl⟩
    rw [Nat.log2_two_pow]

/-- The LUT branch of validate_fringe_geometry, after projecting invalid
scalar attributes onto a nonpositive value. Only lanes and FFT have a cap. -/
def validateGeometry (r : RawConfig) : Option Invalid :=
  if r.nInput ≤ 0 ∨ r.nInput > 2^53 then some .lanes
  else if r.fftLen ≤ 0 ∨ r.fftLen > 2^53 then some .length
  else if r.fftCycleBits ≤ 0 then some .cycle
  else if !binarySize r.fftLen.toNat || !binarySize r.nInput.toNat || r.fftLen ≤ r.nInput
    then some .fringeGeometry
  else none

theorem branch_equality {α : Type} (p : Prop) [Decidable p] (a b c : α) :
    ((if p then a else b) = c) ↔ (p ∧ a = c) ∨ (¬ p ∧ b = c) := by
  by_cases h : p <;> simp [h]

theorem geometry_iff (r : RawConfig) :
    validateGeometry r = none ↔
      (0 < r.nInput ∧ r.nInput ≤ 9007199254740992) ∧
      (0 < r.fftLen ∧ r.fftLen ≤ 9007199254740992) ∧
      0 < r.fftCycleBits ∧
      (∃ k : Nat, r.fftLen.toNat = 2^k) ∧ (∃ j : Nat, r.nInput.toNat = 2^j) ∧
      r.nInput < r.fftLen := by
  simp [validateGeometry, branch_equality, binarySize_iff, and_assoc]

theorem validation_order (r : RawConfig) :
    validateGeometry r =
      (if ¬ (0 < r.nInput ∧ r.nInput ≤ 9007199254740992) then some .lanes
       else if ¬ (0 < r.fftLen ∧ r.fftLen ≤ 9007199254740992) then some .length
       else if ¬ 0 < r.fftCycleBits then some .cycle
       else if binarySize r.fftLen.toNat ∧ binarySize r.nInput.toNat ∧ r.nInput < r.fftLen
         then none else some .fringeGeometry) := by
  have h (x : Int) : (¬ (0 < x ∧ x ≤ 9007199254740992)) ↔ x ≤ 0 ∨ 2^53 < x := by omega
  simp only [validateGeometry, h, Int.not_lt, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq]
  split <;> first | rfl | skip
  split <;> first | rfl | skip
  split <;> first | rfl | skip
  split <;> split <;> simp_all <;> omega

def resolution (r : RawConfig) : Resolution :=
  if (validateGeometry r).isSome then .invalidGeometry
  else if r.thetaBits = 0 then .missingSincosPorts
  else if r.fftBits ≤ 0 ∨ r.thetaBits < 0 ∨ r.sineCosBits ≤ 0 then .vendorResolution
  else .populated

theorem configurations_exhaustive (r : RawConfig) :
    resolution r = .invalidGeometry ∨ resolution r = .missingSincosPorts ∨
    resolution r = .vendorResolution ∨ resolution r = .populated := by
  cases resolution r <;> simp

theorem nonpositive_inputs_rejected (r : RawConfig) (h : r.nInput ≤ 0) :
    validateGeometry r = some .lanes ∧ resolution r = .invalidGeometry := by
  simp [resolution, validateGeometry, h]

theorem zero_depth_obstruction (r : RawConfig) (hg : validateGeometry r = none)
    (ht : r.thetaBits = 0) : resolution r = .missingSincosPorts := by
  simp [resolution, hg, ht]

theorem insufficient_frame_rejected (r : RawConfig) (hl : r.fftLen ≤ r.nInput) :
    resolution r = .invalidGeometry := by
  cases h : validateGeometry r with
  | none => exact False.elim ((Int.not_lt.mpr hl) ((geometry_iff r).mp h).2.2.2.2.2)
  | some e => simp [resolution, h]

theorem populated_iff (r : RawConfig) :
    resolution r = .populated ↔ validateGeometry r = none ∧ 0 < r.fftBits ∧
      0 < r.thetaBits ∧ 0 < r.sineCosBits := by
  cases h : validateGeometry r <;> simp [resolution, h, branch_equality] <;> omega

theorem defaults_differ : initializerDefaults ≠ libraryDefaults := by decide
theorem default_resolutions :
    resolution initializerDefaults = .populated ∧
    resolution libraryDefaults = .populated := by decide

theorem geometry_boundary_examples :
    validateGeometry { libraryDefaults with nInput := 3 } = some .fringeGeometry ∧
    validateGeometry { libraryDefaults with fftLen := 6 } = some .fringeGeometry ∧
    validateGeometry { libraryDefaults with fftLen := 2 } = some .fringeGeometry ∧
    validateGeometry { libraryDefaults with nInput := 1, fftLen := 2 } = none ∧
    validateGeometry { libraryDefaults with fftLen := 2^53, fftCycleBits := 2^54 } = none ∧
    validateGeometry { libraryDefaults with fftLen := 2^54 } = some .length ∧
    validateGeometry { libraryDefaults with nInput := 2^54 } = some .lanes ∧
    validateGeometry { libraryDefaults with fftCycleBits := 0 } = some .cycle ∧
    resolution { libraryDefaults with fftBits := 0 } = .vendorResolution := by decide

def fractionMultLatency : Nat := 3
def fringeDelay : Nat := 2
def phaseAddLatency : Nat := 2
def lookupLatency : Nat := 2
def inputDelay : Nat := 7
def complexMultLatency : Nat := 2
def dataLatency : Nat := 9

/-- `ceil(log2(n))` for positive integer `n`, including the zero-bit singleton
case.  A ratio's ceiling is taken before this operation. -/
def ceilLog2 (n : Nat) : Nat := if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

structure Config where
  lanes : Nat
  fftLength : Nat
  fftBits : Nat
  thetaBits : Nat
  sineCosBits : Nat
  fftCycleBits : Nat
  /-- The inherited theta_fract binary point; negative points are allowed. -/
  fractionBinPt : Int := 0
  /-- The inherited fft_fs binary point, used for exact comparisons. -/
  rateBinPt : Int := 0
  /-- Resolved unsigned constant for `(fft_len/n_input)-1`; nonintegral raw
  ratios need vendor constant quantization and are not silently rounded here. -/
  terminal : Nat
  deriving DecidableEq, Repr

def channelBits (c : Config) : Nat := ceilLog2 c.fftLength
def frameBits (c : Config) : Nat := ceilLog2 (ceilDiv c.fftLength c.lanes)

def rawOfConfig (c : Config) : RawConfig :=
  ⟨Int.ofNat c.lanes, Int.ofNat c.fftLength, Int.ofNat c.fftBits,
    Int.ofNat c.thetaBits, Int.ofNat c.sineCosBits, Int.ofNat c.fftCycleBits⟩

/-- A total constructor. Source correspondence requires validated geometry. -/
def integralConfig (lanes frames f t s cycle : Nat) : Config :=
  ⟨lanes, lanes * frames, f, t, s, cycle, 0, 0, frames - 1⟩

theorem integral_configuration_resolves (a b f t s cycle : Nat)
    (hb : 0 < b) (hmax : a + b ≤ 53) (hf : 0 < f) (ht : 0 < t)
    (hs : 0 < s) (hc : 0 < cycle) :
    resolution (rawOfConfig (integralConfig (2^a) (2^b) f t s cycle)) = .populated := by
  have hn := Nat.two_pow_pos a
  have hl := Nat.two_pow_pos (a+b)
  have h1 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mpr (show a ≤ 53 by omega)
  have h2 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mpr hmax
  have h3 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (show a < a+b by omega)
  rw [populated_iff, geometry_iff]
  simp only [rawOfConfig, integralConfig, ← Nat.pow_add, Int.ofNat_eq_natCast, Int.toNat_natCast]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨a+b, rfl⟩, ⟨a, rfl⟩, ?_⟩, ?_, ?_, ?_⟩ <;> omega

theorem ceilLog2_power (a : Nat) : ceilLog2 (2^a) = a := by
  cases a with
  | zero => rfl
  | succ a =>
    have hp := Nat.two_pow_pos a
    rw [Nat.pow_succ, ceilLog2, ite_eq_right (by omega)]
    have h : Nat.log2 (2 ^ a * 2 - 1) = a := by
      rw [Nat.log2_eq_iff (by omega), Nat.pow_succ]
      omega
    rw [h]

theorem exact_counter_widths (a b f t s cycle : Nat) :
    let c := integralConfig (2^a) (2^b) f t s cycle
    channelBits c = a + b ∧ frameBits c = b ∧ c.terminal = 2^b - 1 := by
  have hp := Nat.two_pow_pos a
  have he : ceilDiv (2^a * 2^b) (2^a) = 2^b := by
    unfold ceilDiv
    rw [show 2^a * 2^b + 2^a - 1 = (2^a - 1) + 2^a * 2^b by omega,
        Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  simp only [integralConfig, channelBits, frameBits, ← Nat.pow_add, ceilLog2_power]
  rw [Nat.pow_add, he, ceilLog2_power]
  trivial

theorem integral_configuration_fields (n frames f t s cycle : Nat) :
    (integralConfig n frames f t s cycle).lanes = n ∧
    (integralConfig n frames f t s cycle).fftLength = n * frames ∧
    (integralConfig n frames f t s cycle).fftBits = f ∧
    (integralConfig n frames f t s cycle).thetaBits = t ∧
    (integralConfig n frames f t s cycle).sineCosBits = s ∧
    (integralConfig n frames f t s cycle).fftCycleBits = cycle ∧
    (integralConfig n frames f t s cycle).terminal = frames - 1 := by
  simp [integralConfig]

theorem default_configuration_witnesses :
    rawOfConfig (integralConfig 2 256 18 14 18 12) = libraryDefaults ∧
    rawOfConfig (integralConfig 2 512 18 14 18 17) = initializerDefaults := by decide

def modulus (w : Nat) : Nat := 2 ^ w
theorem modulus_pos (w : Nat) : 0 < modulus w := by
  exact Nat.two_pow_pos w

/-- Canonical unsigned storage, including the total zero-width model. -/
def word (w : Nat) (z : Int) : Nat := (z % (modulus w : Int)).toNat % modulus w

theorem word_bound (w : Nat) (z : Int) : word w z < modulus w := by
  exact Nat.mod_lt _ (modulus_pos w)

def signed (w : Nat) (bits : Nat) : Int :=
  let v := bits % modulus w
  if w = 0 then 0
  else if v < 2 ^ (w - 1) then Int.ofNat v else Int.ofNat v - Int.ofNat (modulus w)

/-- Signed fixed-point truncation is floor division, including negative data;
negative binary points multiply exactly. -/
def rescale (raw : Int) (drop : Int) : Int :=
  if 0 ≤ drop then raw / Int.ofNat (2 ^ drop.toNat)
  else raw * Int.ofNat (2 ^ (-drop).toNat)

structure Complex where
  re : Int
  im : Int
  deriving DecidableEq, Repr

structure ComplexWord where
  re : Nat
  im : Nat
  deriving DecidableEq, Repr

def zeroComplex : Complex := ⟨0, 0⟩
def zeroWord : ComplexWord := ⟨0, 0⟩

def decode (w : Nat) (x : ComplexWord) : Complex := ⟨signed w x.re, signed w x.im⟩
def encode (w : Nat) (x : Complex) : ComplexWord := ⟨word w x.re, word w x.im⟩

/-- CASPER packs real in the high half and imaginary in the low half. -/
def pack (w : Nat) (x : ComplexWord) : Nat :=
  (x.re % modulus w) * modulus w + x.im % modulus w

def unpack (w : Nat) (x : Nat) : ComplexWord :=
  ⟨(x / modulus w) % modulus w, x % modulus w⟩

/-- The source `c_to_ri` slices `componentBits` from each end of its inherited
input word.  Source correspondence requires `componentBits ≤ inputBits`;
the formula remains total below that extraction-width boundary.  The slices
may overlap when `inputBits < 2 * componentBits`, or omit middle bits when
`2 * componentBits < inputBits`. -/
def unpackWithWidth (componentBits inputBits bits : Nat) : ComplexWord :=
  ⟨(bits / modulus (inputBits - componentBits)) % modulus componentBits,
    bits % modulus componentBits⟩

theorem unpackWithWidth_widths (componentBits inputBits bits : Nat) :
    (unpackWithWidth componentBits inputBits bits).re < modulus componentBits ∧
    (unpackWithWidth componentBits inputBits bits).im < modulus componentBits := by
  exact ⟨Nat.mod_lt _ (modulus_pos componentBits),
    Nat.mod_lt _ (modulus_pos componentBits)⟩

theorem unpackWithWidth_uniform (componentBits bits : Nat) :
    unpackWithWidth componentBits (2 * componentBits) bits = unpack componentBits bits := by
  have hwidth : 2 * componentBits - componentBits = componentBits := by omega
  simp only [unpackWithWidth, unpack, hwidth]

/-- A wider inherited input discards the middle bits between the two slices. -/
theorem wide_input_slice_witness :
    unpackWithWidth 4 10 667 = ⟨10, 11⟩ ∧
    unpackWithWidth 4 10 699 = ⟨10, 11⟩ := by decide

/-- An inherited input narrower than two components has overlapping slices;
it is not equivalent to splitting at the component width. -/
theorem overlapping_input_slice_witness :
    unpackWithWidth 4 6 43 = ⟨10, 11⟩ ∧
    unpack 4 43 = ⟨2, 11⟩ := by decide

theorem unpack_pack (w : Nat) (x : ComplexWord) :
    unpack w (pack w x) = ⟨x.re % modulus w, x.im % modulus w⟩ := by
  have hm := modulus_pos w
  have hi : x.im % modulus w < modulus w := Nat.mod_lt _ hm
  have hre : (x.re % modulus w * modulus w + x.im % modulus w) / modulus w =
      x.re % modulus w := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hi, Nat.zero_add]
  have him : (x.re % modulus w * modulus w + x.im % modulus w) % modulus w =
      x.im % modulus w := by
    simp [Nat.add_mod]
  simp only [unpack, pack, hre, him, Nat.mod_mod]

theorem packed_width (w : Nat) (x : ComplexWord) :
    pack w x < modulus (2 * w) := by
  have hm := modulus_pos w
  have hr : x.re % modulus w + 1 ≤ modulus w := Nat.mod_lt _ hm
  have hi : x.im % modulus w < modulus w := Nat.mod_lt _ hm
  have hpow : modulus (2 * w) = modulus w * modulus w := by
    have hw : 2 * w = w + w := by omega
    simp [modulus, hw, Nat.pow_add]
  rw [hpow]
  unfold pack
  calc
    x.re % modulus w * modulus w + x.im % modulus w <
        x.re % modulus w * modulus w + modulus w := Nat.add_lt_add_left hi _
    _ = (x.re % modulus w + 1) * modulus w := by simp [Nat.add_mul]
    _ ≤ modulus w * modulus w := Nat.mul_le_mul_right _ hr

/-- Explicit finite ROM words.  Every possible resolved table is covered. -/
structure Table (thetaBits sineCosBits : Nat) where
  sine : Fin (modulus thetaBits) → Fin (modulus sineCosBits)
  cosine : Fin (modulus thetaBits) → Fin (modulus sineCosBits)
  /-- The ROM arithmetic type is not set by sincos_init; retain the resolved
  choice instead of claiming a vendor default is a source theorem. -/
  signedCoefficients : Bool := true

def decodeCoefficient (w : Nat) (signedness : Bool) (bits : Nat) : Int :=
  if signedness then signed w bits else Int.ofNat (bits % modulus w)

def coefficient {t s : Nat} (table : Table t s) (phase : Nat) : Complex :=
  let address : Fin (modulus t) := ⟨phase % modulus t, Nat.mod_lt _ (modulus_pos t)⟩
  ⟨decodeCoefficient s table.signedCoefficients (table.cosine address).val,
    decodeCoefficient s table.signedCoefficients (table.sine address).val⟩

/-- The four independently named products in the saved cmult_4bit_hdl. -/
structure Products where
  ac : Int
  bd : Int
  ad : Int
  bc : Int
  deriving DecidableEq, Repr

def products (a b : Complex) : Products :=
  ⟨a.re * b.re, a.im * b.im, a.re * b.im, a.im * b.re⟩

def combine (p : Products) : Complex := ⟨p.ac - p.bd, p.ad + p.bc⟩

/-- Independent public arithmetic formula for the positive-sine rotation. -/
def complexProduct (a b : Complex) : Complex :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩

theorem four_product_contract (a b : Complex) :
    combine (products a b) = complexProduct a b := by rfl

def convert (fftBits sineCosBits : Nat) (z : Complex) : ComplexWord :=
  encode fftBits ⟨rescale z.re (Int.ofNat sineCosBits - 1),
    rescale z.im (Int.ofNat sineCosBits - 1)⟩

theorem conversion_width (f s : Nat) (z : Complex) :
    (convert f s z).re < modulus f ∧ (convert f s z).im < modulus f := by
  exact ⟨word_bound _ _, word_bound _ _⟩

/-- Exact integer decomposition: the final conversion drops `s-1` fractional
bits with floor rounding, then wraps into the output word.  The remainder is a
quantified strict error bound in raw product units. -/
theorem truncation_error (z : Int) (shift : Nat) :
    z = (z / Int.ofNat (2 ^ shift)) * Int.ofNat (2 ^ shift) +
      z % Int.ofNat (2 ^ shift) ∧
    0 ≤ z % Int.ofNat (2 ^ shift) ∧
    z % Int.ofNat (2 ^ shift) < Int.ofNat (2 ^ shift) := by
  have hpos : (0 : Int) < Int.ofNat (2 ^ shift) := by
    change (0 : Int) < ((2 ^ shift : Nat) : Int)
    have hp := Nat.two_pow_pos shift
    omega
  constructor
  · simpa only [Int.mul_comm] using (Int.mul_ediv_add_emod z (Int.ofNat (2 ^ shift))).symm
  · exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hpos⟩

/-- A stage bank is a bounded shift register.  Its type stores its length, so
malformed queues cannot make a delay disappear. -/
abbrev Pipe (α : Type) (n : Nat) := Fin n → α

def pipeInit {α : Type} (n : Nat) (v : α) : Pipe α n := fun _ => v

def pipePush {α : Type} {n : Nat} (p : Pipe α n) (v : α) : Pipe α n :=
  fun i => if h : i.val = 0 then v else p ⟨i.val - 1, by omega⟩

def pipeOut {α : Type} {n : Nat} (p : Pipe α (n + 1)) : α := p ⟨n, by omega⟩

def pipeRun {α : Type} (n : Nat) (initial : α) (x : Nat → α) : Nat → Pipe α n
  | 0 => pipeInit n initial
  | t + 1 => pipePush (pipeRun n initial x t) (x t)

/-- Independent clock-indexed delay: startup holds the declared initial word. -/
def delay {α : Type} (n : Nat) (initial : α) (x : Nat → α) (t : Nat) : α :=
  if n ≤ t then x (t - n) else initial

theorem pipeRun_cell {α : Type} (n : Nat) (initial : α) (x : Nat → α)
    (t : Nat) (i : Fin n) :
    pipeRun n initial x t i = delay (i.val + 1) initial x t := by
  induction t generalizing i with
  | zero => simp [pipeRun, pipeInit, delay]
  | succ t ih =>
    by_cases hi : i.val = 0
    · simp [pipeRun, pipePush, hi, delay]
    · simp only [pipeRun, pipePush, hi, ↓reduceDIte]
      rw [ih]
      change delay (i.val - 1 + 1) initial x t = delay (i.val + 1) initial x (t + 1)
      have hback : i.val - 1 + 1 = i.val := by omega
      have hcond : i.val + 1 ≤ t + 1 ↔ i.val ≤ t := by omega
      have hindex : t + 1 - (i.val + 1) = t - i.val := by omega
      simp only [hback, delay, hcond, hindex]

theorem pipeRun_out {α : Type} (n : Nat) (initial : α) (x : Nat → α) (t : Nat) :
    pipeOut (pipeRun (n + 1) initial x t) = delay (n + 1) initial x t := by
  exact pipeRun_cell (n + 1) initial x t ⟨n, by omega⟩

theorem delay_add {α : Type} (m n : Nat) (initial : α) (x : Nat → α) (t : Nat) :
    delay m initial (delay n initial x) t = delay (m + n) initial x t := by
  by_cases hm : m ≤ t
  · by_cases hn : n ≤ t - m
    · have hmn : m + n ≤ t := by omega
      simp [delay, hm, hn, hmn, Nat.sub_sub]
    · have hmn : ¬ m + n ≤ t := by omega
      simp [delay, hm, hn, hmn]
  · have hmn : ¬ m + n ≤ t := by omega
    simp [delay, hm, hmn]

theorem delay_after {α : Type} (n : Nat) (initial : α) (x : Nat → α) (t : Nat) :
    delay n initial x (t + n) = x t := by simp [delay]

theorem delay_startup {α : Type} (n : Nat) (initial : α) (x : Nat → α)
    (t : Nat) (h : t < n) : delay n initial x t = initial := by
  simp [delay, show ¬n ≤ t by omega]

/-! ## Source-generated topology

The 30 internal nodes and two public data ports below are the exact replicated
lane in finedelay_fstop_prog_init.m:48-305,338-351.  The 48 edges are the source
add_line calls at lines 361-436 in their original order.  Geometry and icon data
are intentionally absent.  References denote source nodes, not extra hardware.
-/

inductive LaneNode where
  | fractionReg
  | channelCount
  | resetOr
  | frameCount
  | frameTerminal
  | fractionMult
  | pulseExt
  | resetCast
  | frameEq
  | loadAnd
  | cycleCount
  | rateReg
  | loadDelay
  | syncDelay
  | rateEq
  | phaseAdvanceOr
  | rateEdge
  | zeroRate
  | liveRateNe
  | rateMux
  | fringeCount
  | fringeDelay
  | phaseAdd
  | sincos
  | dataDelay
  | unpack
  | cmult
  | realCast
  | imagCast
  | pack
  | dataIn
  | dataOut
  deriving DecidableEq, Repr

inductive SharedNode where
  | sync | thetaFract | thetaFs | fftFs | enThetaFs | syncDelay | syncOut
  deriving DecidableEq, Repr

inductive DrawingNode where
  | shared (node : SharedNode)
  | lane (index : Nat) (node : LaneNode)
  deriving DecidableEq, Repr

structure DrawingPort where
  node : DrawingNode
  port : Nat
  deriving DecidableEq, Repr

structure DrawingEdge where
  source : DrawingPort
  sink : DrawingPort
  deriving DecidableEq, Repr

def laneSourceName (lanes lane : Nat) : LaneNode → String
  | .fractionReg => "Fract_Theta_Reg" ++ toString (lane + 1)
  | .channelCount => "FFT_Chnl_Cnt" ++ toString (2 * lane + 1)
  | .resetOr => "Logical" ++ toString (lane + 1)
  | .frameCount => "FFT_Chnl_Cnt" ++ toString (2 * lane + 2)
  | .frameTerminal => "FFT_Length" ++ toString (lane + 1)
  | .fractionMult => "Fract_Theta_Mult" ++ toString (lane + 1)
  | .pulseExt => "pulse_ext" ++ toString (lane + 1)
  | .resetCast => "Convert" ++ toString (3 * lane + 1)
  | .frameEq => "Relational" ++ toString (2 * lane + 1)
  | .loadAnd => "Logical" ++ toString (lane + 1 + lanes)
  | .cycleCount => "FFT_Cycle_Cnt" ++ toString (lane + 1)
  | .rateReg => "Fringe_Rate_Reg" ++ toString (lane + 1)
  | .loadDelay => "Delay" ++ toString (lane + 1)
  | .syncDelay => "Delay" ++ toString (lane + 1 + lanes)
  | .rateEq => "Relational" ++ toString (2 * lane + 2)
  | .phaseAdvanceOr => "Logical" ++ toString (lane + 1 + 2 * lanes)
  | .rateEdge => "posedge" ++ toString (lane + 1)
  | .zeroRate => "fstop_sel" ++ toString (lane + 1)
  | .liveRateNe => "Relational_sel" ++ toString (lane + 1)
  | .rateMux => "fstop_mux" ++ toString (lane + 1)
  | .fringeCount => "Fringe_Theta_Cnt" ++ toString (lane + 1)
  | .fringeDelay => "Delay" ++ toString (lane + 1 + 2 * lanes)
  | .phaseAdd => "Fract_Fringe_Adder" ++ toString (lane + 1)
  | .sincos => "SineCosine" ++ toString (lane + 1)
  | .dataDelay => "Input_Del" ++ toString (lane + 1)
  | .unpack => "c_to_ri" ++ toString (lane + 1)
  | .cmult => "cmult" ++ toString (lane + 1)
  | .realCast => "Convert" ++ toString (3 * lane + 2)
  | .imagCast => "Convert" ++ toString (3 * lane + 3)
  | .pack => "ri_to_c" ++ toString (lane + 1)
  | .dataIn => "pol" ++ toString (lane) ++ "_in"
  | .dataOut => "out" ++ toString (lane)

def laneSourceBlock : LaneNode → String
  | .fractionReg => "xbsIndex_r4/Register"
  | .channelCount => "xbsIndex_r4/Counter"
  | .resetOr => "xbsIndex_r4/Logical"
  | .frameCount => "xbsIndex_r4/Counter"
  | .frameTerminal => "xbsIndex_r4/Constant"
  | .fractionMult => "xbsIndex_r4/Mult"
  | .pulseExt => "casper_library_misc/pulse_ext"
  | .resetCast => "xbsIndex_r4/Convert"
  | .frameEq => "xbsIndex_r4/Relational"
  | .loadAnd => "xbsIndex_r4/Logical"
  | .cycleCount => "xbsIndex_r4/Counter"
  | .rateReg => "xbsIndex_r4/Register"
  | .loadDelay => "xbsIndex_r4/Delay"
  | .syncDelay => "xbsIndex_r4/Delay"
  | .rateEq => "xbsIndex_r4/Relational"
  | .phaseAdvanceOr => "xbsIndex_r4/Logical"
  | .rateEdge => "casper_library_misc/posedge"
  | .zeroRate => "xbsIndex_r4/Constant"
  | .liveRateNe => "xbsIndex_r4/Relational"
  | .rateMux => "xbsIndex_r4/Mux"
  | .fringeCount => "xbsIndex_r4/Counter"
  | .fringeDelay => "xbsIndex_r4/Delay"
  | .phaseAdd => "xbsIndex_r4/AddSub"
  | .sincos => "casper_library_downconverter/sincos"
  | .dataDelay => "xbsIndex_r4/Delay"
  | .unpack => "casper_library_misc/c_to_ri"
  | .cmult => "casper_library_multipliers/cmult_4bit_hdl"
  | .realCast => "xbsIndex_r4/Convert"
  | .imagCast => "xbsIndex_r4/Convert"
  | .pack => "casper_library_misc/ri_to_c"
  | .dataIn => "built-in/Inport"
  | .dataOut => "built-in/Outport"

def laneNodes : List LaneNode :=
  [.fractionReg, .channelCount, .resetOr, .frameCount, .frameTerminal, .fractionMult, .pulseExt, .resetCast, .frameEq, .loadAnd, .cycleCount, .rateReg, .loadDelay, .syncDelay, .rateEq, .phaseAdvanceOr, .rateEdge, .zeroRate, .liveRateNe, .rateMux, .fringeCount, .fringeDelay, .phaseAdd, .sincos, .dataDelay, .unpack, .cmult, .realCast, .imagCast, .pack, .dataIn, .dataOut]

theorem lane_node_count : laneNodes.length = 32 := rfl

def sharedPort (node : SharedNode) (port : Nat) : DrawingPort :=
  ⟨.shared node, port⟩

def lanePort (lane : Nat) (node : LaneNode) (port : Nat) : DrawingPort :=
  ⟨.lane lane node, port⟩

def laneEdges (lane : Nat) : List DrawingEdge :=
  [
    ⟨sharedPort .sync 1, lanePort lane .fractionReg 2⟩,
    ⟨sharedPort .sync 1, lanePort lane .channelCount 1⟩,
    ⟨sharedPort .sync 1, lanePort lane .loadAnd 1⟩,
    ⟨sharedPort .sync 1, lanePort lane .resetOr 2⟩,
    ⟨sharedPort .sync 1, lanePort lane .frameCount 1⟩,
    ⟨sharedPort .sync 1, lanePort lane .rateReg 2⟩,
    ⟨sharedPort .sync 1, lanePort lane .syncDelay 1⟩,
    ⟨sharedPort .thetaFract 1, lanePort lane .fractionReg 1⟩,
    ⟨lanePort lane .fractionReg 1, lanePort lane .fractionMult 1⟩,
    ⟨lanePort lane .channelCount 1, lanePort lane .fractionMult 2⟩,
    ⟨sharedPort .enThetaFs 1, lanePort lane .pulseExt 1⟩,
    ⟨lanePort lane .rateEdge 1, lanePort lane .resetOr 1⟩,
    ⟨lanePort lane .resetOr 1, lanePort lane .resetCast 1⟩,
    ⟨lanePort lane .frameCount 1, lanePort lane .frameEq 1⟩,
    ⟨lanePort lane .frameTerminal 1, lanePort lane .frameEq 2⟩,
    ⟨lanePort lane .resetCast 1, lanePort lane .cycleCount 1⟩,
    ⟨lanePort lane .frameEq 1, lanePort lane .cycleCount 2⟩,
    ⟨sharedPort .fftFs 1, lanePort lane .rateReg 1⟩,
    ⟨lanePort lane .cycleCount 1, lanePort lane .rateEq 1⟩,
    ⟨lanePort lane .rateReg 1, lanePort lane .rateEq 2⟩,
    ⟨lanePort lane .rateEq 1, lanePort lane .rateEdge 1⟩,
    ⟨lanePort lane .pulseExt 1, lanePort lane .loadAnd 2⟩,
    ⟨lanePort lane .loadAnd 1, lanePort lane .loadDelay 1⟩,
    ⟨lanePort lane .loadDelay 1, lanePort lane .fringeCount 1⟩,
    ⟨sharedPort .thetaFs 1, lanePort lane .fringeCount 2⟩,
    ⟨lanePort lane .syncDelay 1, lanePort lane .phaseAdvanceOr 1⟩,
    ⟨lanePort lane .rateEdge 1, lanePort lane .phaseAdvanceOr 2⟩,
    ⟨lanePort lane .zeroRate 1, lanePort lane .liveRateNe 1⟩,
    ⟨sharedPort .fftFs 1, lanePort lane .liveRateNe 2⟩,
    ⟨lanePort lane .liveRateNe 1, lanePort lane .rateMux 1⟩,
    ⟨lanePort lane .loadDelay 1, lanePort lane .rateMux 2⟩,
    ⟨lanePort lane .phaseAdvanceOr 1, lanePort lane .rateMux 3⟩,
    ⟨lanePort lane .rateMux 1, lanePort lane .fringeCount 3⟩,
    ⟨lanePort lane .fractionMult 1, lanePort lane .phaseAdd 1⟩,
    ⟨lanePort lane .fringeCount 1, lanePort lane .fringeDelay 1⟩,
    ⟨lanePort lane .fringeDelay 1, lanePort lane .phaseAdd 2⟩,
    ⟨lanePort lane .phaseAdd 1, lanePort lane .sincos 1⟩,
    ⟨lanePort lane .dataIn 1, lanePort lane .dataDelay 1⟩,
    ⟨lanePort lane .dataDelay 1, lanePort lane .unpack 1⟩,
    ⟨lanePort lane .unpack 1, lanePort lane .cmult 1⟩,
    ⟨lanePort lane .unpack 2, lanePort lane .cmult 2⟩,
    ⟨lanePort lane .sincos 2, lanePort lane .cmult 3⟩,
    ⟨lanePort lane .sincos 1, lanePort lane .cmult 4⟩,
    ⟨lanePort lane .cmult 1, lanePort lane .realCast 1⟩,
    ⟨lanePort lane .cmult 2, lanePort lane .imagCast 1⟩,
    ⟨lanePort lane .realCast 1, lanePort lane .pack 1⟩,
    ⟨lanePort lane .imagCast 1, lanePort lane .pack 2⟩,
    ⟨lanePort lane .pack 1, lanePort lane .dataOut 1⟩
  ]

theorem lane_edge_count (lane : Nat) : (laneEdges lane).length = 48 := rfl

def syncEdges : List DrawingEdge :=
  [⟨sharedPort .sync 1, sharedPort .syncDelay 1⟩,
   ⟨sharedPort .syncDelay 1, sharedPort .syncOut 1⟩]

def drawingEdges (lanes : Nat) : List DrawingEdge :=
  syncEdges ++ (List.range lanes).flatMap laneEdges

theorem lane_edges_flat_count (indices : List Nat) :
    (indices.flatMap laneEdges).length = 48 * indices.length := by
  induction indices with
  | nil => rfl
  | cons i indices ih =>
    change (laneEdges i ++ indices.flatMap laneEdges).length = _
    rw [List.length_append, lane_edge_count, ih]
    simp only [List.length_cons]
    omega

theorem drawing_edge_count (lanes : Nat) :
    (drawingEdges lanes).length = generatedWireCount lanes := by
  unfold drawingEdges generatedWireCount
  rw [List.length_append, lane_edges_flat_count]
  simp [syncEdges]
  omega

def drawnLaneNodes (lane : Nat) : List DrawingNode :=
  laneNodes.map (DrawingNode.lane lane)

def activeSharedNodes : List DrawingNode :=
  [.shared .sync, .shared .thetaFract, .shared .thetaFs, .shared .fftFs,
   .shared .enThetaFs, .shared .syncDelay, .shared .syncOut]

def drawingNodes (lanes : Nat) : List DrawingNode :=
  if lanes = 0 then [.shared .sync, .shared .syncDelay, .shared .syncOut]
  else activeSharedNodes ++ (List.range lanes).flatMap drawnLaneNodes

theorem lane_nodes_flat_count (indices : List Nat) :
    (indices.flatMap drawnLaneNodes).length = 32 * indices.length := by
  induction indices with
  | nil => rfl
  | cons i indices ih =>
    change (drawnLaneNodes i ++ indices.flatMap drawnLaneNodes).length = _
    rw [List.length_append, ih]
    simp only [drawnLaneNodes, List.length_map, lane_node_count, List.length_cons]
    omega

theorem drawing_node_count (lanes : Nat) :
    (drawingNodes lanes).length = generatedNodeCount lanes := by
  by_cases h : lanes = 0
  · simp [drawingNodes, generatedNodeCount, h]
  · simp only [drawingNodes, generatedNodeCount, h, ↓reduceIte, List.length_append]
    rw [lane_nodes_flat_count]
    simp [activeSharedNodes]
    omega

def sourceInputNodes (lanes : Nat) : List DrawingNode :=
  if lanes = 0 then [.shared .sync]
  else [.shared .sync, .shared .thetaFract, .shared .thetaFs, .shared .fftFs,
    .shared .enThetaFs] ++ (List.range lanes).map (fun i => .lane i .dataIn)

def sourceOutputNodes (lanes : Nat) : List DrawingNode :=
  .shared .syncOut :: (List.range lanes).map (fun i => .lane i .dataOut)

theorem source_input_count (lanes : Nat) :
    (sourceInputNodes lanes).length = publicInputs lanes := by
  by_cases h : lanes = 0 <;> simp [sourceInputNodes, publicInputs, h] <;> omega

theorem source_output_count (lanes : Nat) :
    (sourceOutputNodes lanes).length = publicOutputs lanes := by
  simp [sourceOutputNodes, publicOutputs]
  omega

def sourceInputPort : DrawingNode → Option Nat
  | .shared .sync => some 1
  | .shared .thetaFract => some 2
  | .shared .thetaFs => some 3
  | .shared .fftFs => some 4
  | .shared .enThetaFs => some 5
  | .lane lane .dataIn => some (lane + 6)
  | _ => none

def sourceOutputPort : DrawingNode → Option Nat
  | .shared .syncOut => some 1
  | .lane lane .dataOut => some (lane + 2)
  | _ => none

theorem lane_public_port_numbers (lane : Nat) :
    sourceInputPort (.lane lane .dataIn) = some (lane + 6) ∧
    sourceOutputPort (.lane lane .dataOut) = some (lane + 2) := ⟨rfl, rfl⟩

def accessibleToLane (lane : Nat) : DrawingNode → Bool
  | .shared _ => true
  | .lane index _ => decide (index = lane)

def belongsToLane (lane : Nat) : DrawingNode → Bool
  | .shared _ => false
  | .lane index _ => decide (index = lane)

/-- Every replicated wire reads a shared source or its own lane and writes only
its own lane.  No other lane can supply or receive its data. -/
theorem lane_edges_isolated (lane : Nat) :
    (laneEdges lane).all (fun e =>
      accessibleToLane lane e.source.node && belongsToLane lane e.sink.node) = true := by
  simp [laneEdges, sharedPort, lanePort, accessibleToLane, belongsToLane]

theorem positive_sine_wiring (lane : Nat) :
    ⟨lanePort lane .sincos 2, lanePort lane .cmult 3⟩ ∈ laneEdges lane ∧
    ⟨lanePort lane .sincos 1, lanePort lane .cmult 4⟩ ∈ laneEdges lane := by
  simp [laneEdges]

theorem live_theta_load_wiring (lane : Nat) :
    ⟨sharedPort .thetaFs 1, lanePort lane .fringeCount 2⟩ ∈ laneEdges lane := by
  simp [laneEdges]

theorem live_rate_selector_wiring (lane : Nat) :
    ⟨sharedPort .fftFs 1, lanePort lane .liveRateNe 2⟩ ∈ laneEdges lane ∧
    ⟨sharedPort .fftFs 1, lanePort lane .rateReg 1⟩ ∈ laneEdges lane := by
  simp [laneEdges]

theorem default_name_witness :
    laneSourceName 2 0 .loadAnd = "Logical3" ∧
    laneSourceName 2 1 .phaseAdvanceOr = "Logical6" ∧
    laneSourceName 2 1 .fringeDelay = "Delay6" ∧
    laneSourceName 2 1 .imagCast = "Convert6" ∧
    laneSourceName 2 1 .dataIn = "pol1_in" := by decide

theorem logical_groups_disjoint (lanes i j : Nat) (hi : i < lanes) (hj : j < lanes) :
    i + 1 ≠ j + 1 + lanes ∧ i + 1 + lanes ≠ j + 1 + 2 * lanes ∧
    i + 1 ≠ j + 1 + 2 * lanes := by
  have := hj
  omega

/-! Signed input decoding and full-precision child headroom, including either
resolved signedness of the otherwise unspecified ROM default. -/

def SignedWordRange (width : Nat) (value : Int) : Prop :=
  -(modulus (width - 1) : Int) ≤ value ∧ value < (modulus (width - 1) : Int)

theorem signed_word_range (width bits : Nat) : SignedWordRange width (signed width bits) := by
  cases width with
  | zero => simp [signed, SignedWordRange, modulus]
  | succ w =>
    have hb := Nat.mod_lt bits (modulus_pos (w + 1))
    have hp := modulus_pos w
    simp only [signed, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    unfold SignedWordRange
    simp only [Nat.add_sub_cancel]
    split <;> simp only [modulus, Nat.pow_succ, Int.ofNat_eq_natCast] at * <;> omega

theorem natAbs_of_signed_range (width : Nat) (value : Int)
    (h : SignedWordRange width value) : value.natAbs ≤ modulus (width - 1) := by
  have he := Int.natAbs_eq value
  unfold SignedWordRange at h
  rcases he with he | he <;> omega

theorem signed_range_of_natAbs (width : Nat) (value : Int)
    (h : value.natAbs < modulus (width - 1)) : SignedWordRange width value := by
  have he := Int.natAbs_eq value
  unfold SignedWordRange
  rcases he with he | he <;> constructor <;> omega

theorem coefficient_decode_abs (width : Nat) (signedness : Bool) (bits : Nat) :
    (decodeCoefficient width signedness bits).natAbs < modulus width := by
  cases signedness with
  | false =>
    change (Int.ofNat (bits % modulus width)).natAbs < modulus width
    change bits % modulus width < modulus width
    exact Nat.mod_lt bits (modulus_pos width)
  | true =>
    have hb := natAbs_of_signed_range width (signed width bits) (signed_word_range width bits)
    cases width with
    | zero => simp [decodeCoefficient, signed, modulus]
    | succ w =>
      have hp := modulus_pos w
      simp only [Nat.add_sub_cancel] at hb
      have hm : modulus (w + 1) = 2 * modulus w := by
        simp [modulus, Nat.pow_succ, Nat.mul_comm]
      change (signed (w + 1) bits).natAbs < modulus (w + 1)
      omega

theorem coefficient_abs_bounds {t s : Nat} (table : Table t s) (phase : Nat) :
    (coefficient table phase).re.natAbs < modulus s ∧
    (coefficient table phase).im.natAbs < modulus s := by
  exact ⟨coefficient_decode_abs _ _ _, coefficient_decode_abs _ _ _⟩

theorem scalar_product_abs (f s : Nat) (x y : Int)
    (hx : SignedWordRange f x) (hy : y.natAbs < modulus s) :
    (x * y).natAbs < modulus (f - 1 + s) := by
  have ha := natAbs_of_signed_range f x hx
  have hfirst := Nat.mul_le_mul_right y.natAbs ha
  have hsecond := Nat.mul_lt_mul_of_pos_left hy (modulus_pos (f - 1))
  rw [Int.natAbs_mul]
  have hm : modulus (f - 1 + s) = modulus (f - 1) * modulus s := by
    simp [modulus, Nat.pow_add]
  rw [hm]
  exact Nat.lt_of_le_of_lt hfirst hsecond

theorem scalar_product_headroom (f s : Nat) (x y : Int) (hf : 0 < f)
    (hx : SignedWordRange f x) (hy : y.natAbs < modulus s) :
    SignedWordRange (f + s) (x * y) := by
  apply signed_range_of_natAbs
  have he : f + s - 1 = f - 1 + s := by omega
  rw [he]
  exact scalar_product_abs f s x y hx hy

/-- Each product fits the signed full multiplier width, for signed data and
signed or unsigned resolved table coefficients.  No intermediate product wraps. -/
theorem four_products_headroom (f s t : Nat) (table : Table t s) (phase : Nat)
    (x : ComplexWord) (hf : 0 < f) :
    SignedWordRange (f + s) (products (decode f x) (coefficient table phase)).ac ∧
    SignedWordRange (f + s) (products (decode f x) (coefficient table phase)).bd ∧
    SignedWordRange (f + s) (products (decode f x) (coefficient table phase)).ad ∧
    SignedWordRange (f + s) (products (decode f x) (coefficient table phase)).bc := by
  have hb := coefficient_abs_bounds table phase
  have hre := signed_word_range f x.re
  have him := signed_word_range f x.im
  exact ⟨scalar_product_headroom f s _ _ hf hre hb.1,
    scalar_product_headroom f s _ _ hf him hb.2,
    scalar_product_headroom f s _ _ hf hre hb.2,
    scalar_product_headroom f s _ _ hf him hb.1⟩

/-- One addition headroom bit is enough for the two full-precision complex
outputs before the explicit truncating/wrapping output converters. -/
theorem full_precision_headroom (f s t : Nat) (table : Table t s) (phase : Nat)
    (x : ComplexWord) (hf : 0 < f) :
    SignedWordRange (f + s + 1) (complexProduct (decode f x) (coefficient table phase)).re ∧
    SignedWordRange (f + s + 1) (complexProduct (decode f x) (coefficient table phase)).im := by
  have hb := coefficient_abs_bounds table phase
  have hre := signed_word_range f x.re
  have him := signed_word_range f x.im
  have hac := scalar_product_abs f s _ _ hre hb.1
  have hbd := scalar_product_abs f s _ _ him hb.2
  have had := scalar_product_abs f s _ _ hre hb.2
  have hbc := scalar_product_abs f s _ _ him hb.1
  have hr := Int.natAbs_sub_le ((decode f x).re * (coefficient table phase).re)
    ((decode f x).im * (coefficient table phase).im)
  have hi := Int.natAbs_add_le ((decode f x).re * (coefficient table phase).im)
    ((decode f x).im * (coefficient table phase).re)
  simp only [decode] at hr hi
  have hp : modulus (f + s) = modulus (f - 1 + s) + modulus (f - 1 + s) := by
    have he : f + s = (f - 1 + s) + 1 := by omega
    rw [he]
    simp [modulus, Nat.pow_succ, Nat.mul_two]
  constructor
  · apply signed_range_of_natAbs
    simp only [complexProduct, decode, Nat.add_sub_cancel]
    omega
  · apply signed_range_of_natAbs
    simp only [complexProduct, decode, Nat.add_sub_cancel]
    omega

end Casper.Blocks.FineDelayFstopProg
