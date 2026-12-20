import Std

/-!
Executable gateway-level semantics for the pinned raw_axi_register initializer.
The integer words here are already resolved stored-integer primitive inputs.
Vendor real-world conversion, omitted vendor defaults and AXI/backend behavior
are deliberately separate correspondence boundaries; see the family contract.
-/
namespace Casper.Blocks.RawAxiRegister

inductive Kind where
  | unsigned | signed | boolean
  deriving DecidableEq

structure Format where
  name : String
  width : Nat
  binPt : Int
  kind : Kind
  deriving DecidableEq

structure Lane where
  format : Format
  bits : Nat
  deriving DecidableEq

def modulus (width : Nat) : Nat := 2 ^ width

def widthSum (lanes : List Lane) : Nat :=
  (lanes.map (fun lane => lane.format.width)).sum

def legalLane (lane : Lane) : Prop :=
  0 < lane.format.width ∧ lane.bits < modulus lane.format.width ∧
  (lane.format.kind = .boolean → lane.format.width = 1)

def legalFrame (lanes : List Lane) : Prop :=
  lanes ≠ [] ∧ widthSum lanes ≤ 32 ∧ ∀ lane ∈ lanes, legalLane lane

/- A sequential list of Concat input pins, in the initializer's pindex order. -/
def concatStep (acc : Nat) (lane : Lane) : Nat :=
  acc * modulus lane.format.width + lane.bits

def concatEval (lanes : List Lane) : Nat := lanes.foldl concatStep 0

/- Public bit-layout specification: first field occupies the most significant
   occupied bits; any unused upper register bits are zero. No fold evaluator is
   called by this independent arithmetic specification. -/
def packedSpec : List Lane → Nat
  | [] => 0
  | lane :: rest => lane.bits * modulus (widthSum rest) + packedSpec rest

def cast32 (word : Nat) : Nat := word % modulus 32

/- Executable Slice chain uses the source's running-total decrement. -/
def slice (word width offset : Nat) : Nat :=
  (word / modulus offset) % modulus width

def sliceEval (word : Nat) : Nat → List Format → List Nat
  | _, [] => []
  | total, field :: fields =>
      slice word field.width (total - field.width) ::
      sliceEval word (total - field.width) fields

def formatWidth (fields : List Format) : Nat := (fields.map Format.width).sum

/- Independent decoding uses suffix widths, rather than mutable total width. -/
def slicedSpec (word : Nat) : List Format → List Nat
  | [] => []
  | field :: fields =>
      ((word / modulus (formatWidth fields)) % modulus field.width) ::
      slicedSpec word fields

structure Dyadic where
  storedInteger : Int
  binaryPoint : Int
  deriving DecidableEq

def signedInteger (width bits : Nat) : Int :=
  if width = 0 then 0
  else if bits % modulus width < modulus (width - 1) then
    Int.ofNat (bits % modulus width)
  else Int.ofNat (bits % modulus width) - Int.ofNat (modulus width)

/- The dyadic pair denotes storedInteger * 2^(-binaryPoint), exactly.
   Boolean Slice output has binary point zero; the configured binPt is bypassed.
   The fixed initializer requests valid signed/unsigned popup strings. Vendor
   primitive execution and RWV conversion remain external correspondence steps. -/
def interpret (field : Format) (bits : Nat) : Dyadic :=
  match field.kind with
  | .unsigned => ⟨Int.ofNat (bits % modulus field.width), field.binPt⟩
  | .signed => ⟨signedInteger field.width bits, field.binPt⟩
  | .boolean => ⟨Int.ofNat (bits % 2), 0⟩

def decodeEval (word : Nat) (fields : List Format) : List Dyadic :=
  List.zipWith interpret fields (sliceEval word (formatWidth fields) fields)

def decodeSpec (word : Nat) (fields : List Format) : List Dyadic :=
  List.zipWith interpret fields (slicedSpec word fields)

abbrev Trace (α : Type) := Nat → Option α

structure Event (α : Type) where
  origin : Nat
  value : α
  deriving DecidableEq

/- A modeled register stores exactly its previous optional input. None at time
   zero means formal absence, not physical X, reset, or a hardware validity bit. -/
def registerStep (state input : Option α) : Option α × Option α := (input, state)

def register (input : Trace α) : Trace α
  | 0 => none
  | n + 1 => (registerStep (input n) (input (n + 1))).2

def delayEval : Nat → Trace α → Trace α
  | 0, input => input
  | d + 1, input => register (delayEval d input)

def historySpec (latency : Nat) (input : Nat → α) (time : Nat) : Option (Event α) :=
  if latency ≤ time then some ⟨time - latency, input (time - latency)⟩ else none

def tagInput (input : Nat → α) : Trace (Event α) :=
  fun time => some ⟨time, input time⟩

def mapTrace (f : α → β) (input : Trace α) : Trace β :=
  fun time => (input time).map f

structure ToState where
  ioDelay : Nat
  castLatency : Nat
  simPort : Bool

/- Composition of explicit reinterpret/concat, IO delay and unsigned32 cast.
   castLatency is a resolved primitive parameter, not an initializer-set fact. -/
def toGateway (cfg : ToState) (input : Nat → List Lane) : Trace (Event Nat) :=
  delayEval cfg.castLatency
    (mapTrace (fun e => ⟨e.origin, cast32 e.value⟩)
      (delayEval cfg.ioDelay
        (tagInput (fun time => concatEval (input time)))))

def toSimulation (cfg : ToState) (input : Nat → List Lane) : Trace (Event (List Lane)) :=
  if cfg.simPort then delayEval (cfg.ioDelay + 1) (tagInput input)
  else fun _ => none

/- From-processor hardware view begins at the unsigned32 Gateway In. -/
def fromGateway (ioDelay : Nat) (fields : List Format) (input : Nat → Nat) :
    Trace (Event (List Dyadic)) :=
  mapTrace (fun e => ⟨e.origin, decodeEval e.value fields⟩)
    (delayEval ioDelay (tagInput (fun time => cast32 (input time))))

/- Simulation begins after vendor RWV/SI conversion has resolved each lane's
   unsigned stored integer. Multiplication and addition model Gain and Add.
   With sim_port off, the resolved packed init word supplies the field slices. -/
def zeroLane (lane : Lane) : Lane := { lane with bits := 0 }

def gainAddStep (lane : Lane) (suffix : Nat × Nat) : Nat × Nat :=
  (lane.format.width + suffix.1, lane.bits * modulus suffix.1 + suffix.2)

def gainAddState (lanes : List Lane) : Nat × Nat :=
  lanes.foldr gainAddStep (0, 0)

def gainAddEval (lanes : List Lane) : Nat := (gainAddState lanes).2

def simulationWord (enabled : Bool) (lanes : List Lane) (initWord : Nat) : Nat :=
  cast32 (if enabled then gainAddEval lanes else initWord)

def fromSimulation (ioDelay : Nat) (enabled : Bool) (fields : List Format)
    (convertedInput : Nat → List Lane) (initWord : Nat) : Trace (Event (List Dyadic)) :=
  fromGateway ioDelay fields (fun time => simulationWord enabled (convertedInput time) initWord)

theorem modulus_pos (width : Nat) : 0 < modulus width := by
  exact Nat.pow_pos (by decide)

theorem widthSum_cons (lane : Lane) (rest : List Lane) :
    widthSum (lane :: rest) = lane.format.width + widthSum rest := by
  simp [widthSum]

theorem concat_accumulator (lanes : List Lane) (acc : Nat) :
    lanes.foldl concatStep acc = acc * modulus (widthSum lanes) + packedSpec lanes := by
  induction lanes generalizing acc with
  | nil => simp [widthSum, modulus, packedSpec]
  | cons lane rest ih =>
      simp only [List.foldl_cons, ih, widthSum_cons, packedSpec, concatStep]
      simp [modulus, Nat.pow_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

theorem concat_correct (lanes : List Lane) : concatEval lanes = packedSpec lanes := by
  simpa [concatEval] using concat_accumulator lanes 0

theorem gain_add_state_correct (lanes : List Lane) :
    gainAddState lanes = (widthSum lanes, packedSpec lanes) := by
  induction lanes with
  | nil => rfl
  | cons lane rest ih =>
      simp only [gainAddState, List.foldr_cons] at *
      rw [ih]
      rfl

theorem gain_add_correct (lanes : List Lane) : gainAddEval lanes = packedSpec lanes := by
  simp [gainAddEval, gain_add_state_correct]

theorem packed_bound (lanes : List Lane)
    (h : ∀ lane ∈ lanes, lane.bits < modulus lane.format.width) :
    packedSpec lanes < modulus (widthSum lanes) := by
  induction lanes with
  | nil => simp [packedSpec, widthSum, modulus]
  | cons lane rest ih =>
      have hl := h lane (by simp)
      have hr : ∀ other ∈ rest, other.bits < modulus other.format.width := by
        intro other hm; exact h other (by simp [hm])
      have ht := ih hr
      rw [packedSpec, widthSum_cons]
      calc
        lane.bits * modulus (widthSum rest) + packedSpec rest <
            lane.bits * modulus (widthSum rest) + modulus (widthSum rest) :=
          Nat.add_lt_add_left ht _
        _ = (lane.bits + 1) * modulus (widthSum rest) := by simp [Nat.add_mul]
        _ ≤ modulus lane.format.width * modulus (widthSum rest) :=
          Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hl)
        _ = modulus (lane.format.width + widthSum rest) := by simp [modulus, Nat.pow_add]

theorem cast32_bound (word : Nat) : cast32 word < modulus 32 :=
  Nat.mod_lt _ (modulus_pos _)

theorem cast32_idempotent (word : Nat) : cast32 (cast32 word) = cast32 word := by
  simp [cast32]

theorem cast32_exact (lanes : List Lane) (h : legalFrame lanes) :
    cast32 (concatEval lanes) = packedSpec lanes := by
  rw [concat_correct]
  apply Nat.mod_eq_of_lt
  have hb := packed_bound lanes (fun lane hm => (h.2.2 lane hm).2.1)
  exact Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) h.2.1)

theorem slices_correct (word : Nat) (fields : List Format) :
    sliceEval word (formatWidth fields) fields = slicedSpec word fields := by
  induction fields with
  | nil => rfl
  | cons field fields ih =>
      simp only [formatWidth] at ih
      simp [formatWidth, sliceEval, slicedSpec, slice, ih]

theorem slices_length (word : Nat) (fields : List Format) :
    (slicedSpec word fields).length = fields.length := by
  induction fields with
  | nil => rfl
  | cons field fields ih => simp [slicedSpec, ih]

theorem decode_correct (word : Nat) (fields : List Format) :
    decodeEval word fields = decodeSpec word fields := by
  simp [decodeEval, decodeSpec, slices_correct]

theorem decode_length (word : Nat) (fields : List Format) :
    (decodeEval word fields).length = fields.length := by
  simp [decodeEval, slices_correct, slices_length]

theorem slice_bound (word width offset : Nat) :
    slice word width offset < modulus width := Nat.mod_lt _ (modulus_pos _)

theorem unsigned_value (name : String) (width : Nat) (bp : Int) (word : Nat) :
    interpret ⟨name, width, bp, .unsigned⟩ word = ⟨Int.ofNat (word % modulus width), bp⟩ := rfl

theorem signed_value (name : String) (width : Nat) (bp : Int) (word : Nat) :
    interpret ⟨name, width, bp, .signed⟩ word = ⟨signedInteger width word, bp⟩ := rfl

theorem boolean_value (name : String) (width : Nat) (bp : Int) (word : Nat) :
    interpret ⟨name, width, bp, .boolean⟩ word = ⟨Int.ofNat (word % 2), 0⟩ := rfl

theorem register_initial (input : Trace α) : register input 0 = none := rfl

theorem register_transition (input : Trace α) (time : Nat) :
    register input (time + 1) = input time := rfl

theorem delay_at (latency time : Nat) (input : Trace α) :
    delayEval latency input time = if latency ≤ time then input (time - latency) else none := by
  induction latency generalizing time with
  | zero => simp [delayEval]
  | succ latency ih =>
      cases time with
      | zero => simp [delayEval, register]
      | succ time => simpa [delayEval, register, registerStep, Nat.succ_le_succ_iff] using ih time

theorem delay_map (latency : Nat) (f : α → β) (input : Trace α) :
    delayEval latency (mapTrace f input) = mapTrace f (delayEval latency input) := by
  funext time
  simp only [delay_at, mapTrace]
  split <;> simp_all

theorem delay_compose (a b : Nat) (input : Trace α) :
    delayEval a (delayEval b input) = delayEval (a + b) input := by
  funext time
  simp only [delay_at]
  by_cases ha : a ≤ time
  · by_cases hb : b ≤ time - a
    · have hab : a + b ≤ time := by omega
      simp [ha, hb, hab, Nat.sub_sub, Nat.add_comm]
    · have hab : ¬a + b ≤ time := by omega
      simp [ha, hb, hab]
  · have hab : ¬a + b ≤ time := by omega
    simp [ha, hab]

theorem delay_tagged (latency : Nat) (input : Nat → α) (time : Nat) :
    delayEval latency (tagInput input) time = historySpec latency input time := by
  simp [delay_at, tagInput, historySpec]

theorem packed_zero (lanes : List Lane) : packedSpec (lanes.map zeroLane) = 0 := by
  induction lanes with
  | nil => rfl
  | cons lane rest ih => simp [packedSpec, zeroLane, ih]

theorem simulation_disabled (lanes : List Lane) (initWord : Nat) :
    simulationWord false lanes initWord = cast32 initWord := rfl

theorem simulation_enabled_value (lanes : List Lane) (initWord : Nat) :
    simulationWord true lanes initWord = cast32 (packedSpec lanes) := by
  simp [simulationWord, gain_add_correct]

theorem signed_msb_witness : signedInteger 8 255 = -1 := by decide

theorem unsigned_msb_witness : interpret ⟨"signed_simulation_conversion", 8, 0, .unsigned⟩ 255 = ⟨255, 0⟩ := by decide

end Casper.Blocks.RawAxiRegister
