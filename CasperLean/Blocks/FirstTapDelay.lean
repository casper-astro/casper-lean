import CasperLean.Blocks.LastTapReal
import CasperLean.Blocks.FirstTapConfig

/-!
# `first_tap`'s synchronous BRAM child

The pinned `delay_bram_init.m` uses a count-limited write/read address with
`count_to = DelayLen-bram_latency-1`, a zero-initialized read-before-write RAM,
and the configured RAM output latency.  Here `R = DelayLen-bram_latency` is the
number of logical storage cells, and `L = bram_latency` is the output latency.

`State.memory` is the canonical rotated view of those cells: age zero is the
newest cell and age `R-1` is the cell at the current physical pointer.  The
`physicalCell`/`physical_write` bridge proves that its transition is exactly one
write at that physical pointer, with all other addresses unchanged.  The read
uses the old cell before that write.  The separate RAM output pipeline is also
executed recursively.  Neither the memory law nor a child delay contract is a
hypothesis of the public result.

`none` tracks absence of an input event during fill; `physical` separately maps
it to the RAM's initial zero value.  It is not a hardware valid signal.  This is
an interpreter for the represented ring RAM, not `Netlist.run`, MATLAB, or a
vendor RAM implementation.  The source-to-model correspondence of vendor clock
and address registers remains an explicitly reviewed external boundary.
-/

namespace Casper.FirstTap.BramDelay

universe u


/-- Memory and the RAM's separately configured output registers. -/
structure State (R L : Nat) (α : Type u) where
  memory : CasperLean.LastTapReal.Pipeline.Registers R α
  outputPipe : CasperLean.LastTapReal.Pipeline.Registers L (Option α)
  pointer : Nat

def initialState (R L : Nat) : State R L α :=
  ⟨CasperLean.LastTapReal.Pipeline.initial, CasperLean.LastTapReal.Pipeline.initial, 0⟩

/-- One physical clock: read old data, write current input, then advance address. -/
def transition (R L : Nat) (s : State R L α) (x : α) : State R L α :=
  ⟨CasperLean.LastTapReal.Pipeline.shift s.memory x,
   CasperLean.LastTapReal.Pipeline.shift s.outputPipe
     (CasperLean.LastTapReal.Pipeline.read s.memory x),
   (s.pointer + 1) % R⟩

/-- Raw old-cell reads, before the RAM output registers. -/
def memoryRead (R : Nat) (input : Nat → α) (t : Nat) : Option α :=
  CasperLean.LastTapReal.Pipeline.read (CasperLean.LastTapReal.Pipeline.states R input t) (input t)

/-- Executable state of the memory, RAM registers, and count-limited address. -/
def stateAfter (R L : Nat) (input : Nat → α) (t : Nat) : State R L α :=
  ⟨CasperLean.LastTapReal.Pipeline.states R input t,
   CasperLean.LastTapReal.Pipeline.states L (memoryRead R input) t,
   t % R⟩

def flatten : Option (Option α) → Option α
  | none => none
  | some x => x

/-- `L=0` reads the old memory combinationally; positive `L` reads its last register. -/
def observe (s : State R L α) (current : α) : Option α :=
  flatten (CasperLean.LastTapReal.Pipeline.read s.outputPipe
    (CasperLean.LastTapReal.Pipeline.read s.memory current))

def run (R L : Nat) (input : Nat → α) (t : Nat) : Option α :=
  observe (stateAfter R L input t) (input t)

/-- Physical zero initialization is separate from event provenance. -/
def physical (R L : Nat) (zero : α) (input : Nat → α) (t : Nat) : α :=
  (run R L input t).getD zero

theorem stateAfter_zero (R L : Nat) (input : Nat → α) :
    stateAfter R L input 0 = initialState R L := by
  simp [stateAfter, initialState, CasperLean.LastTapReal.Pipeline.states]

theorem stateAfter_succ (R L : Nat) (input : Nat → α) (t : Nat) :
    stateAfter R L input (t + 1) =
      transition R L (stateAfter R L input t) (input t) := by
  simp [stateAfter, transition, memoryRead, CasperLean.LastTapReal.Pipeline.states, Nat.add_mod]

/-- Every live storage cell is identified by its exact contributing input clock. -/
theorem memory_cells (R L : Nat) (input : Nat → α) (t : Nat) (i : Fin R) :
    (stateAfter R L input t).memory i =
      if i.val < t then some (input (t - 1 - i.val)) else none := by
  exact CasperLean.LastTapReal.Pipeline.states_closed R input t i

/-- The full RAM output-register state includes both register and memory fill. -/
theorem output_cells (R L : Nat) (input : Nat → α) (t : Nat) (i : Fin L) :
    (stateAfter R L input t).outputPipe i =
      if i.val < t then
        some (if R ≤ t - 1 - i.val then some (input (t - 1 - i.val - R)) else none)
      else none := by
  change CasperLean.LastTapReal.Pipeline.states L (memoryRead R input) t i = _
  rw [CasperLean.LastTapReal.Pipeline.states_closed]
  unfold memoryRead
  simp only [CasperLean.LastTapReal.Pipeline.read_states]

theorem pointer_closed (R L : Nat) (input : Nat → α) (t : Nat) :
    (stateAfter R L input t).pointer = t % R := rfl

theorem pointer_in_range (R L : Nat) (hR : 0 < R) (input : Nat → α) (t : Nat) :
    (stateAfter R L input t).pointer < R := Nat.mod_lt t hR

/-- The source's inclusive `count_to=R-1` gives exactly this wrap rule. -/
theorem pointer_wrap (R p : Nat) (hR : 0 < R) (hp : p < R) :
    (p + 1) % R = if p = R - 1 then 0 else p + 1 := by
  by_cases h : p = R - 1
  · have heq : p + 1 = R := by omega
    rw [heq, Nat.mod_self]
    simp [h]
  · have hlt : p + 1 < R := by omega
    simp [h, Nat.mod_eq_of_lt hlt]

/-- Physical address of the next read/write, expressed as a bounded counter. -/
def advance (p : Fin R) : Fin R :=
  if h : p.val + 1 < R then ⟨p.val + 1, h⟩ else ⟨0, by omega⟩

theorem advance_mod (p : Fin R) : (advance p).val = (p.val + 1) % R := by
  unfold advance
  split
  · rename_i h
    exact (Nat.mod_eq_of_lt h).symm
  · rename_i h
    have heq : p.val + 1 = R := by omega
    simp [heq]

/-- Convert a physical address to its age in the canonical rotated RAM view. -/
def physicalAge (p address : Fin R) : Nat :=
  if address.val < p.val then p.val - 1 - address.val
  else p.val + R - 1 - address.val

theorem physicalAge_lt (p address : Fin R) : physicalAge p address < R := by
  unfold physicalAge
  split <;> omega

def physicalCell (memory : CasperLean.LastTapReal.Pipeline.Registers R α) (p address : Fin R) :
    Option α :=
  memory ⟨physicalAge p address, physicalAge_lt p address⟩

theorem physicalAge_head (p : Fin R) : physicalAge p p = R - 1 := by
  simp only [physicalAge, Nat.lt_irrefl, ↓reduceIte]
  omega

theorem physicalAge_advanced_head (p : Fin R) : physicalAge (advance p) p = 0 := by
  unfold advance
  split
  · rename_i h
    simp only [physicalAge]
    have hp : p.val < p.val + 1 := by omega
    simp [hp]
  · rename_i h
    simp only [physicalAge, Nat.not_lt_zero, ↓reduceIte]
    omega

theorem physicalAge_advanced_other (p address : Fin R) (h : address ≠ p) :
    physicalAge (advance p) address = physicalAge p address + 1 := by
  have hne : address.val ≠ p.val := fun hv => h (Fin.ext hv)
  unfold advance
  split
  · rename_i hp
    by_cases ha : address.val < p.val
    · have ha' : address.val < p.val + 1 := by omega
      simp only [physicalAge, ha, ha', ↓reduceIte]
      omega
    · have ha' : ¬address.val < p.val + 1 := by omega
      simp only [physicalAge, ha, ha', ↓reduceIte]
      omega
  · rename_i hp
    have ha : address.val < p.val := by omega
    simp only [physicalAge, Nat.not_lt_zero, ha, ↓reduceIte]
    omega

/-- One shift in age coordinates is exactly one write in physical RAM coordinates. -/
theorem physical_write (memory : CasperLean.LastTapReal.Pipeline.Registers R α) (p address : Fin R)
    (x : α) :
    physicalCell (CasperLean.LastTapReal.Pipeline.shift memory x) (advance p) address =
      if address = p then some x else physicalCell memory p address := by
  by_cases h : address = p
  · subst address
    simp [physicalCell, CasperLean.LastTapReal.Pipeline.shift,
      physicalAge_advanced_head]
  · simp [physicalCell, CasperLean.LastTapReal.Pipeline.shift,
      h, physicalAge_advanced_other p address h]

/-- The oldest logical cell is the old contents of the source's current address. -/
theorem read_before_write (memory : CasperLean.LastTapReal.Pipeline.Registers R α) (p : Fin R)
    (x : α) :
    CasperLean.LastTapReal.Pipeline.read memory x = physicalCell memory p p := by
  have hR : R ≠ 0 := by have := p.isLt; omega
  simp [CasperLean.LastTapReal.Pipeline.read, hR,
    physicalCell, physicalAge_head]

theorem physical_initial (p address : Fin R) :
    physicalCell (CasperLean.LastTapReal.Pipeline.initial : CasperLean.LastTapReal.Pipeline.Registers R α) p address =
      none := rfl

/-- Extend the active ring to every address of the larger allocated vendor RAM. -/
def paddedCell (memory : CasperLean.LastTapReal.Pipeline.Registers R α) (p : Fin R) (address : Nat) :
    Option α :=
  if h : address < R then physicalCell memory p ⟨address, h⟩ else none

/-- Addresses outside the count-limited range retain initialization forever. -/
theorem padded_unvisited (memory : CasperLean.LastTapReal.Pipeline.Registers R α) (p : Fin R)
    (address : Nat)
    (h : R ≤ address) : paddedCell memory p address = none := by
  simp [paddedCell, Nat.not_lt.mpr h]

theorem padded_initial (p : Fin R) (address : Nat) :
    paddedCell (CasperLean.LastTapReal.Pipeline.initial : CasperLean.LastTapReal.Pipeline.Registers R α) p address =
      none := by
  unfold paddedCell
  split
  · rfl
  · rfl

/-- The physical update law includes all unused allocated addresses. -/
theorem padded_write (memory : CasperLean.LastTapReal.Pipeline.Registers R α) (p : Fin R)
    (address : Nat) (x : α) :
    paddedCell (CasperLean.LastTapReal.Pipeline.shift memory x) (advance p) address =
      if address = p.val then some x else paddedCell memory p address := by
  by_cases h : address < R
  · simp only [paddedCell, h, ↓reduceDIte]
    rw [physical_write]
    by_cases ha : address = p.val
    · simp [ha]
    · have hne : (⟨address, h⟩ : Fin R) ≠ p := by
        intro heq
        exact ha (congrArg Fin.val heq)
      simp [ha, hne]
  · have ha : address ≠ p.val := by omega
    simp [paddedCell, h, ha]

/-- Independent direct-clock contract for the composed memory and RAM latency. -/
theorem run_closed (R L : Nat) (input : Nat → α) (t : Nat) :
    run R L input t =
      if R + L ≤ t then some (input (t - (R + L))) else none := by
  change flatten
    (CasperLean.LastTapReal.Pipeline.read
      (CasperLean.LastTapReal.Pipeline.states L (memoryRead R input) t)
      (memoryRead R input t)) = _
  rw [CasperLean.LastTapReal.Pipeline.read_states]
  by_cases hL : L ≤ t
  · simp only [hL, ↓reduceIte, flatten]
    unfold memoryRead
    rw [CasperLean.LastTapReal.Pipeline.read_states]
    have htest : R ≤ t - L ↔ R + L ≤ t := by omega
    have hindex : t - L - R = t - (R + L) := by omega
    simp only [htest, hindex]
  · have hsum : ¬R + L ≤ t := by omega
    simp [hL, hsum, flatten]

/-- All supported first_tap BRAM configurations have total delay exactly `D`. -/
theorem configured_closed (D L : Nat) (hlegal : L + 1 < D)
    (input : Nat → α) (t : Nat) :
    run (D - L) L input t = if D ≤ t then some (input (t - D)) else none := by
  rw [run_closed]
  have hsum : D - L + L = D := by omega
  rw [hsum]

theorem startup (R L : Nat) (input : Nat → α) (t : Nat) (h : t < R + L) :
    run R L input t = none := by
  rw [run_closed]
  simp [Nat.not_le.mpr h]

theorem filled (R L : Nat) (input : Nat → α) (t : Nat) (h : R + L ≤ t) :
    run R L input t = some (input (t - (R + L))) := by
  rw [run_closed]
  simp [h]

theorem physical_closed (R L : Nat) (zero : α) (input : Nat → α) (t : Nat) :
    physical R L zero input t =
      if R + L ≤ t then input (t - (R + L)) else zero := by
  unfold physical
  rw [run_closed]
  split <;> rfl

/-- Unconditional useful operation: every input is delivered after the exact latency. -/
theorem delivery (R L : Nat) (input : Nat → α) (n : Nat) :
    run R L input (n + (R + L)) = some (input n) := by
  rw [run_closed]
  simp

/-- Ghost clock tags make loss/duplication/order claims independent of payload equality. -/
def tagged (R L : Nat) (input : Nat → α) (t : Nat) : Option (Nat × α) :=
  run R L (fun n => (n, input n)) t

theorem tagged_closed (R L : Nat) (input : Nat → α) (t : Nat) :
    tagged R L input t =
      if R + L ≤ t then some (t - (R + L), input (t - (R + L))) else none :=
  run_closed R L (fun n => (n, input n)) t

theorem tagged_delivery (R L : Nat) (input : Nat → α) (n : Nat) :
    tagged R L input (n + (R + L)) = some (n, input n) :=
  delivery R L (fun n => (n, input n)) n

/-- A tag occurs at exactly one output clock, including identical-valued inputs. -/
theorem event_time (R L : Nat) (input : Nat → α) (t n : Nat) :
    (tagged R L input t).map Prod.fst = some n ↔ t = n + (R + L) := by
  rw [tagged_closed]
  by_cases h : R + L ≤ t
  · simp only [h, ↓reduceIte, Option.map_some, Option.some.injEq]
    omega
  · have hne : t ≠ n + (R + L) := by omega
    simp [h, hne]

theorem no_duplication (R L : Nat) (input : Nat → α) (a b n : Nat)
    (ha : (tagged R L input a).map Prod.fst = some n)
    (hb : (tagged R L input b).map Prod.fst = some n) : a = b := by
  rw [event_time] at ha hb
  omega

theorem no_reordering (R L : Nat) (input : Nat → α) (a b m n : Nat)
    (ha : (tagged R L input a).map Prod.fst = some m)
    (hb : (tagged R L input b).map Prod.fst = some n) (hab : a < b) : m < n := by
  rw [event_time] at ha hb
  omega

/-- Complete drain under continued clocks and an explicitly idle input suffix. -/
theorem drain (R L : Nat) (input : Nat → α) (idle : α) (cutoff t : Nat)
    (hinput : ∀ n, cutoff ≤ n → input n = idle)
    (ht : cutoff + (R + L) ≤ t) : run R L input t = some idle := by
  rw [filled R L input t (by omega), hinput (t - (R + L)) (by omega)]

/-- No observation depends on a future input, for arbitrary finite prefixes. -/
theorem causal (R L : Nat) (a b : Nat → α) (t : Nat)
    (h : ∀ n, n ≤ t → a n = b n) : run R L a t = run R L b t := by
  rw [run_closed, run_closed]
  split
  · rw [h (t - (R + L)) (by omega)]
  · rfl

/-- All internal state is consistent between matching finite input prefixes. -/
theorem state_prefix (R L : Nat) (a b : Nat → α) (t : Nat)
    (h : ∀ n, n < t → a n = b n) : stateAfter R L a t = stateAfter R L b t := by
  have hm := CasperLean.LastTapReal.Pipeline.states_prefix R a b t h
  have hp := CasperLean.LastTapReal.Pipeline.states_prefix L
    (memoryRead R a) (memoryRead R b) t (by
      intro n hn
      unfold memoryRead
      rw [CasperLean.LastTapReal.Pipeline.read_states,
        CasperLean.LastTapReal.Pipeline.read_states]
      split
      · rw [h (n - R) (by omega)]
      · rfl)
  unfold stateAfter
  rw [hm, hp]

end Casper.FirstTap.BramDelay

namespace Casper.FirstTap.Mask

inductive Attribute where
  | numeric | scalar | real | finite | integer | nonnegative | positive | flintmax
  deriving DecidableEq, Repr

inductive Diagnostic where
  | invalid (caller field : String) (failure : Attribute)
  | geometry (message : String)
  deriving DecidableEq, Repr

inductive Validation where
  | reject (reason : Diagnostic)
  | bypass
  | draw (depth latency : Nat)
  deriving DecidableEq, Repr

/-- islogical inputs undergo double conversion before validateattributes.
The original classes remain available to exact_bram_timing. -/
def checkScalar : Value → Except Attribute Nat
  | .cell .. => .error .numeric
  | .array c dims z xs =>
    if c = .char then .error .numeric
    else if dims ≠ [1,1] then .error .scalar
    else if z then .error .real
    else match xs with
    | [⟨.finite q, _⟩] =>
      if q.den ≠ 1 then .error .integer
      else if q.num < 0 then .error .nonnegative
      else .ok q.num.toNat
    | [_] => .error .finite
    | _ => .error .scalar

def diagnostic (d l : Nat) : String :=
  "delay_bram_init: delay value (" ++ toString d ++ ") must exceed BRAM latency (" ++
  toString l ++ ") by at least two clocks."

def addressCount (d l : Nat) := if l < 1 ∨ d - l < 2 then 0 else d - l

def validateDelay (depth latency : Value) : Validation :=
  match checkScalar depth with
  | .error e => .reject (.invalid "delay_bram_init" "DelayLen" e)
  | .ok d =>
    if d > 2^53 then .reject (.invalid "delay_bram_init" "DelayLen" .flintmax)
    else if d = 0 then .bypass
    else match checkScalar latency with
    | .error e => .reject (.invalid "delay_bram_address_count" "bram_latency" e)
    | .ok l =>
      let count := addressCount d l
      if l = 0 then .reject (.invalid "delay_bram_init" "bram_latency" .positive)
      else if l > 2^53 then .reject (.invalid "delay_bram_init" "bram_latency" .flintmax)
      else if count = 0 then .reject (.geometry (diagnostic d l))
      else .draw d l

theorem scalar_checks (c : Class) (s : List Nat) (z : Bool) (xs : List Number) :
    checkScalar (.array c s z xs) =
      if c = .char then .error .numeric
      else if s ≠ [1,1] then .error .scalar
      else if z then .error .real
      else match xs with
      | [⟨.finite q, _⟩] =>
        if q.den ≠ 1 then .error .integer
        else if q.num < 0 then .error .nonnegative
        else .ok q.num.toNat
      | [_] => .error .finite
      | _ => .error .scalar := rfl

theorem scalar_nat (n : Nat) : checkScalar (num n) = .ok n := by
  simp only [num, scalar, integer, checkScalar]
  change (if (1 : Nat) ≠ 1 then Except.error Attribute.integer else
    if (n : Int) < 0 then .error .nonnegative else .ok (n : Int).toNat) = _
  simp

theorem invalid_depth_first (depth latency : Value) (e : Attribute)
    (h : checkScalar depth = .error e) :
    validateDelay depth latency = .reject (.invalid "delay_bram_init" "DelayLen" e) := by
  rw [validateDelay, h]

theorem zero_skips_latency (latency : Value) : validateDelay (num 0) latency = .bypass := by
  rfl

theorem invalid_latency_caller (d : Nat) (hd : 0 < d) (hb : d ≤ 2^53)
    (latency : Value) (e : Attribute) (h : checkScalar latency = .error e) :
    validateDelay (num d) latency =
      .reject (.invalid "delay_bram_address_count" "bram_latency" e) := by
  simp [validateDelay, scalar_nat, Nat.not_lt.mpr hb, Nat.ne_of_gt hd, h]

/-- Full nonnegative input partition. This specification uses addition
rather than the implementation's truncated difference and sentinel. -/
theorem validation_partition (d l : Nat) :
    validateDelay (num d) (num l) =
      if 2^53 < d then .reject (.invalid "delay_bram_init" "DelayLen" .flintmax)
      else if d = 0 then .bypass
      else if l = 0 then .reject (.invalid "delay_bram_init" "bram_latency" .positive)
      else if 2^53 < l then .reject (.invalid "delay_bram_init" "bram_latency" .flintmax)
      else if d ≤ l + 1 then .reject (.geometry
        ("delay_bram_init: delay value (" ++ toString d ++ ") must exceed BRAM latency (" ++
          toString l ++ ") by at least two clocks."))
      else .draw d l := by
  simp only [validateDelay, scalar_nat, addressCount, diagnostic, gt_iff_lt]
  repeat' first | rfl | split | omega

theorem validated_config (c : Config) :
    validateDelay (num c.D) (num c.L) = .draw c.D c.L := by
  rw [validation_partition]
  have := c.L_pos
  have := c.delay_gt_latency
  have := c.D_bounded
  repeat' first | rfl | split | omega

theorem typed_failures :
    validateDelay (text "1") missing = .reject (.invalid "delay_bram_init" "DelayLen" .numeric) ∧
    validateDelay (.array .double [0,2] false []) missing =
      .reject (.invalid "delay_bram_init" "DelayLen" .scalar) ∧
    validateDelay (.array .double [1,1] true [integer 1]) missing =
      .reject (.invalid "delay_bram_init" "DelayLen" .real) ∧
    validateDelay (flag true) missing =
      .reject (.invalid "delay_bram_address_count" "bram_latency" .finite) ∧
    validateDelay (.array .single [1,1] false [⟨.finite (1/2),.finite 0⟩]) missing =
      .reject (.invalid "delay_bram_init" "DelayLen" .integer) ∧
    validateDelay (num 4) (num (-1)) =
      .reject (.invalid "delay_bram_address_count" "bram_latency" .nonnegative) ∧
    validateDelay (num 2) (flag true) = .reject (.geometry
      "delay_bram_init: delay value (2) must exceed BRAM latency (1) by at least two clocks.") ∧
    validateDelay (num 4) (flag false) =
      .reject (.invalid "delay_bram_init" "bram_latency" .positive) ∧
    validateDelay (num 4) (flag true) = .draw 4 1 := by decide +kernel

end Casper.FirstTap.Mask
