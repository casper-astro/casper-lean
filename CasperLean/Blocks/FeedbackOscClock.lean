import CasperLean.Blocks.FeedbackOscArithmetic

/-!
Clocked interpreter of the generated feedback_osc datapath.  Histories are
register banks, newest sample first.  They advance on every clock.  RAM uses
read-before-write; only the counter and delayed RAM write are enable gated.
The public specification below uses time-indexed signal equations and the last
write event, independently of these register lists and of `step`/`run`.
-/
namespace Casper.FeedbackOsc

structure ClockConfig where
  nBits : Nat
  rotationBits : Nat
  phaseBits : Nat
  refBits : Nat
  addressBits : Nat
  bramLatency : Nat
  workingLatency : Nat
  multLatency : Nat
  addLatency : Nat
  convLatency : Nat
  muxLatency : Nat
  rounding : Rounding
  rotation : ComplexCode
  references : Nat → ComplexCode

def ClockConfig.multiplyLatency (c : ClockConfig) : Nat :=
  1 + c.multLatency + c.addLatency + c.convLatency

def ClockConfig.loopLatency (c : ClockConfig) : Nat :=
  1 + c.workingLatency + c.multiplyLatency + c.muxLatency

def ClockConfig.outputLatency (c : ClockConfig) : Nat := c.loopLatency + 1

def ClockConfig.depth (c : ClockConfig) : Nat := 2 ^ c.addressBits

def ClockConfig.offset (c : ClockConfig) (count : Nat) : Nat := count % c.depth

def ClockConfig.segment (c : ClockConfig) (count : Nat) : Nat :=
  count / 2 ^ (c.phaseBits - c.refBits) % 2 ^ c.refBits

def ClockConfig.referenceAddress (c : ClockConfig) (count : Nat) : Nat :=
  c.segment count * c.depth + c.offset count

def ClockConfig.useFeedback (c : ClockConfig) (count : Nat) : Bool :=
  count / c.depth % 2 ^ (c.phaseBits - c.refBits - c.addressBits) != 0

/-- The segment is the upper slice of the phase counter. -/
theorem segment_bits (c : ClockConfig) (count : Nat) :
    c.segment count = count / 2 ^ (c.phaseBits - c.refBits) % 2 ^ c.refBits := rfl

/-- Concatenation places the upper slice above all the low address bits. -/
theorem reference_address_bits (c : ClockConfig) (count : Nat) :
    c.referenceAddress count =
      (count / 2 ^ (c.phaseBits - c.refBits) % 2 ^ c.refBits) * 2 ^ c.addressBits +
        count % 2 ^ c.addressBits := rfl

/-- Only the slice between the segment and the offset drives the comparison. -/
theorem feedback_middle_bits (c : ClockConfig) (count : Nat) :
    c.useFeedback count =
      (count / 2 ^ c.addressBits % 2 ^ (c.phaseBits - c.refBits - c.addressBits) != 0) := rfl

structure ClockInput where
  sync : Bool := false
  enable : Bool := false
  misc : Int := 0
  deriving Repr, DecidableEq, Inhabited

structure ClockFrame where
  input : ClockInput := default
  count : Nat := 0
  concat : Nat := 0
  choice : Bool := false
  select1 : Bool := false
  dselect : Bool := false
  selectBus : Bool := false
  romAddress : Nat := 0
  romRaw : ComplexCode := zeroCode
  romOut : ComplexCode := zeroCode
  readAddress : Nat := 0
  writeAddress : Nat := 0
  writeEnable : Bool := false
  rawRead : ComplexCode := zeroCode
  ramOut : ComplexCode := zeroCode
  productRaw : ComplexCode := zeroCode
  product : ComplexCode := zeroCode
  muxInput : ComplexCode := zeroCode
  busOut : ComplexCode := zeroCode
  coeff : ComplexCode := zeroCode
  syncOut : Bool := false
  valid : Bool := false
  miscOut : Int := 0
  deriving Repr, DecidableEq, Inhabited

structure ClockState where
  count : Nat
  memory : Nat → ComplexCode
  registers : List ClockFrame

def initialState : ClockState := ⟨0, fun _ => zeroCode, []⟩

/-- A real clocked register bank, including the zero-latency wire case. -/
def reg {α : Type} (zero : α) (delay : Nat) (history : List ClockFrame)
    (field : ClockFrame → α) (current : α) : α :=
  match delay with
  | 0 => current
  | k + 1 => ((history[k]?).map field).getD zero

/-- Evaluate all represented source nodes in topological order at one clock. -/
def evaluate (c : ClockConfig) (u : ClockInput) (s : ClockState) : ClockFrame :=
  let concat := c.referenceAddress s.count
  let choice := c.useFeedback s.count
  let select1 := reg false 1 s.registers (·.choice) choice
  let dselect := reg false (c.loopLatency - 2 - c.muxLatency)
    s.registers (·.select1) select1
  let selectBus := reg false 1 s.registers (·.dselect) dselect
  let romAddress := reg 0 (c.loopLatency - c.bramLatency - c.muxLatency)
    s.registers (·.concat) concat
  let romRaw := c.references romAddress
  let romOut := reg zeroCode c.bramLatency s.registers (·.romRaw) romRaw
  let readAddress := reg 0 1 s.registers (fun f => c.offset f.count) (c.offset s.count)
  let writeAddress := reg 0 c.loopLatency s.registers
    (fun f => c.offset f.count) (c.offset s.count)
  let writeEnable := reg false c.loopLatency s.registers (·.input.enable) u.enable
  let rawRead := s.memory readAddress
  let ramOut := reg zeroCode c.workingLatency s.registers (·.rawRead) rawRead
  let productRaw := complexMultiply c.nBits c.rotationBits c.rounding ramOut c.rotation
  let product := reg zeroCode c.multiplyLatency s.registers (·.productRaw) productRaw
  let muxInput := if selectBus then product else romOut
  let busOut := reg zeroCode c.muxLatency s.registers (·.muxInput) muxInput
  let coeff := reg zeroCode 1 s.registers (·.busOut) busOut
  let syncOut := reg false c.outputLatency s.registers (·.input.sync) u.sync
  let valid := reg false c.outputLatency s.registers (·.input.enable) u.enable
  let miscOut := reg 0 c.outputLatency s.registers (·.input.misc) u.misc
  { input := u
    count := s.count
    concat := concat
    choice := choice
    select1 := select1
    dselect := dselect
    selectBus := selectBus
    romAddress := romAddress
    romRaw := romRaw
    romOut := romOut
    readAddress := readAddress
    writeAddress := writeAddress
    writeEnable := writeEnable
    rawRead := rawRead
    ramOut := ramOut
    productRaw := productRaw
    product := product
    muxInput := muxInput
    busOut := busOut
    coeff := coeff
    syncOut := syncOut
    valid := valid
    miscOut := miscOut }

def step (c : ClockConfig) (u : ClockInput) (s : ClockState) : ClockState :=
  let f := evaluate c u s
  { count := if u.sync then 0 else if u.enable then (s.count + 1) % 2 ^ c.phaseBits else s.count
    memory := fun a => if f.writeEnable && a == f.writeAddress then f.busOut else s.memory a
    registers := f :: s.registers }

def run (c : ClockConfig) (input : Nat → ClockInput) : Nat → ClockState
  | 0 => initialState
  | n + 1 => step c (input n) (run c input n)

def clockTrace (c : ClockConfig) (input : Nat → ClockInput) (n : Nat) : ClockFrame :=
  evaluate c (input n) (run c input n)

def counterSpec (phaseBits : Nat) (input : Nat → ClockInput) : Nat → Nat
  | 0 => 0
  | t + 1 => if (input t).sync then 0
    else if (input t).enable then (counterSpec phaseBits input t + 1) % 2 ^ phaseBits
    else counterSpec phaseBits input t

/-- Mathematical time delay; no register-list or interpreter call. -/
def delaySpec {α : Type} (zero : α) (d : Nat) (signal : Nat → α) (t : Nat) : α :=
  if d ≤ t then signal (t - d) else zero

/-- The identity of the most recent committed write strictly before time t. -/
def lastWrite (trace : Nat → ClockFrame) (address : Nat) : Nat → Option Nat
  | 0 => none
  | t + 1 => if (trace t).writeEnable && address == (trace t).writeAddress
    then some t else lastWrite trace address t

def memorySpec (trace : Nat → ClockFrame) (address t : Nat) : ComplexCode :=
  match lastWrite trace address t with
  | none => zeroCode
  | some writer => (trace writer).busOut

/-- Every field is constrained by a public temporal equation.  This definition
    contains no call to evaluate, step, run, reg, or clockTrace. -/
structure ClockContract (c : ClockConfig) (input : Nat → ClockInput)
    (trace : Nat → ClockFrame) : Prop where
  input_exact : ∀ t, (trace t).input = input t
  counter : ∀ t, (trace t).count = counterSpec c.phaseBits input t
  concat : ∀ t, let n := counterSpec c.phaseBits input t
    (trace t).concat =
      (n / 2 ^ (c.phaseBits - c.refBits) % 2 ^ c.refBits) * 2 ^ c.addressBits +
        n % 2 ^ c.addressBits
  choice : ∀ t, let n := counterSpec c.phaseBits input t
    (trace t).choice =
      (n / 2 ^ c.addressBits % 2 ^ (c.phaseBits - c.refBits - c.addressBits) != 0)
  select1 : ∀ t, (trace t).select1 = delaySpec false 1 (fun k => (trace k).choice) t
  dselect : ∀ t, (trace t).dselect = delaySpec false (c.loopLatency - 2 - c.muxLatency)
    (fun k => (trace k).select1) t
  selectBus : ∀ t, (trace t).selectBus = delaySpec false 1 (fun k => (trace k).dselect) t
  romAddress : ∀ t, (trace t).romAddress = delaySpec 0
    (c.loopLatency - c.bramLatency - c.muxLatency) (fun k => (trace k).concat) t
  romRaw : ∀ t, (trace t).romRaw = c.references (trace t).romAddress
  romOut : ∀ t, (trace t).romOut = delaySpec zeroCode c.bramLatency (fun k => (trace k).romRaw) t
  readAddress : ∀ t, (trace t).readAddress = delaySpec 0 1
    (fun k => c.offset (counterSpec c.phaseBits input k)) t
  writeAddress : ∀ t, (trace t).writeAddress = delaySpec 0 c.loopLatency
    (fun k => c.offset (counterSpec c.phaseBits input k)) t
  writeEnable : ∀ t, (trace t).writeEnable = delaySpec false c.loopLatency (fun k => (input k).enable) t
  read_first : ∀ t, (trace t).rawRead = memorySpec trace (trace t).readAddress t
  ramOut : ∀ t, (trace t).ramOut = delaySpec zeroCode c.workingLatency (fun k => (trace k).rawRead) t
  productRaw : ∀ t, (trace t).productRaw = complexMultiply c.nBits c.rotationBits c.rounding
    (trace t).ramOut c.rotation
  product_numeric : ∀ t, ComplexMultiplySpec c.nBits c.rotationBits c.rounding
    (trace t).ramOut c.rotation (trace t).productRaw
  product : ∀ t, (trace t).product = delaySpec zeroCode c.multiplyLatency (fun k => (trace k).productRaw) t
  muxInput : ∀ t, (trace t).muxInput = if (trace t).selectBus then (trace t).product else (trace t).romOut
  busOut : ∀ t, (trace t).busOut = delaySpec zeroCode c.muxLatency (fun k => (trace k).muxInput) t
  coeff : ∀ t, (trace t).coeff = delaySpec zeroCode 1 (fun k => (trace k).busOut) t
  syncOut : ∀ t, (trace t).syncOut = delaySpec false c.outputLatency (fun k => (input k).sync) t
  valid : ∀ t, (trace t).valid = delaySpec false c.outputLatency (fun k => (input k).enable) t
  miscOut : ∀ t, (trace t).miscOut = delaySpec 0 c.outputLatency (fun k => (input k).misc) t

theorem run_registers_length (c : ClockConfig) (input : Nat → ClockInput) (t : Nat) :
    (run c input t).registers.length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [run, step, ih]

theorem run_registers_get (c : ClockConfig) (input : Nat → ClockInput) (t k : Nat) :
    (run c input t).registers[k]? =
      if k < t then some (clockTrace c input (t - 1 - k)) else none := by
  induction t generalizing k with
  | zero => simp [run, initialState]
  | succ t ih =>
    cases k with
    | zero => simp [run, step, clockTrace]
    | succ k =>
      simp only [run, step, List.getElem?_cons_succ]
      rw [ih]
      have heq : t - 1 - k = t - (k + 1) := by omega
      simp [heq]

theorem reg_time {α : Type} (c : ClockConfig) (input : Nat → ClockInput)
    (zero : α) (d t : Nat) (field : ClockFrame → α) (current : α)
    (now : current = field (clockTrace c input t)) :
    reg zero d (run c input t).registers field current =
      delaySpec zero d (fun k => field (clockTrace c input k)) t := by
  cases d with
  | zero => simp [reg, delaySpec, now]
  | succ d =>
    rw [reg, run_registers_get]
    by_cases h : d < t
    · have h' : d + 1 ≤ t := by omega
      have heq : t - 1 - d = t - (d + 1) := by omega
      simp [h, delaySpec, h', heq]
    · have h' : ¬ d + 1 ≤ t := by omega
      simp [h, delaySpec, h']

theorem run_count (c : ClockConfig) (input : Nat → ClockInput) (t : Nat) :
    (run c input t).count = counterSpec c.phaseBits input t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [run, step, counterSpec, ih]

theorem trace_input (c : ClockConfig) (input : Nat → ClockInput) (t : Nat) :
    (clockTrace c input t).input = input t := by rfl

theorem trace_count (c : ClockConfig) (input : Nat → ClockInput) (t : Nat) :
    (clockTrace c input t).count = counterSpec c.phaseBits input t := run_count c input t

theorem run_memory (c : ClockConfig) (input : Nat → ClockInput) (t a : Nat) :
    (run c input t).memory a = memorySpec (clockTrace c input) a t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [run, step]
    change (if (clockTrace c input t).writeEnable && a == (clockTrace c input t).writeAddress
      then (clockTrace c input t).busOut else (run c input t).memory a) = _
    rw [ih]
    simp only [memorySpec, lastWrite]
    split <;> rfl

theorem clock_contract (c : ClockConfig) (input : Nat → ClockInput) :
    ClockContract c input (clockTrace c input) := by
  constructor
  · exact trace_input c input
  · exact trace_count c input
  · intro t
    change c.referenceAddress (run c input t).count = _
    rw [run_count, reference_address_bits]
  · intro t
    change c.useFeedback (run c input t).count = _
    rw [run_count, feedback_middle_bits]
  · intro t; exact reg_time c input false 1 t (·.choice) _ rfl
  · intro t; exact reg_time c input false _ t (·.select1) _ rfl
  · intro t; exact reg_time c input false 1 t (·.dselect) _ rfl
  · intro t; exact reg_time c input 0 _ t (·.concat) _ rfl
  · intro t; rfl
  · intro t; exact reg_time c input zeroCode _ t (·.romRaw) _ rfl
  · intro t
    have h := reg_time c input 0 1 t (fun f => c.offset f.count) (c.offset (run c input t).count) rfl
    simpa only [clockTrace, evaluate, run_count] using h
  · intro t
    have h := reg_time c input 0 c.loopLatency t (fun f => c.offset f.count) (c.offset (run c input t).count) rfl
    simpa only [clockTrace, evaluate, run_count] using h
  · intro t
    have h := reg_time c input false c.loopLatency t (·.input.enable) (input t).enable rfl
    simpa only [clockTrace, evaluate] using h
  · intro t; exact run_memory c input t _
  · intro t; exact reg_time c input zeroCode _ t (·.rawRead) _ rfl
  · intro t; rfl
  · intro t; exact complexMultiply_contract _ _ _ _ _
  · intro t; exact reg_time c input zeroCode _ t (·.productRaw) _ rfl
  · intro t; rfl
  · intro t; exact reg_time c input zeroCode _ t (·.muxInput) _ rfl
  · intro t; exact reg_time c input zeroCode 1 t (·.busOut) _ rfl
  · intro t
    have h := reg_time c input false c.outputLatency t (·.input.sync) (input t).sync rfl
    simpa only [clockTrace, evaluate] using h
  · intro t
    have h := reg_time c input false c.outputLatency t (·.input.enable) (input t).enable rfl
    simpa only [clockTrace, evaluate] using h
  · intro t
    have h := reg_time c input 0 c.outputLatency t (·.input.misc) (input t).misc rfl
    simpa only [clockTrace, evaluate] using h

theorem lastWrite_before (trace : Nat → ClockFrame) (a t writer : Nat)
    (h : lastWrite trace a t = some writer) : writer < t := by
  induction t with
  | zero => simp [lastWrite] at h
  | succ t ih =>
    simp only [lastWrite] at h
    split at h
    · cases h; omega
    · have := ih h; omega

theorem lastWrite_exact (trace : Nat → ClockFrame) (a t writer : Nat)
    (h : lastWrite trace a t = some writer) :
    (trace writer).writeEnable = true ∧ a = (trace writer).writeAddress := by
  induction t with
  | zero => simp [lastWrite] at h
  | succ t ih =>
    simp only [lastWrite] at h
    split at h
    next condition =>
      cases h
      simpa using condition
    next => exact ih h

theorem lastWrite_latest (trace : Nat → ClockFrame) (a t writer : Nat)
    (h : lastWrite trace a t = some writer) :
    ∀ k, writer < k → k < t → ¬ ((trace k).writeEnable = true ∧ a = (trace k).writeAddress) := by
  induction t with
  | zero => simp [lastWrite] at h
  | succ t ih =>
    simp only [lastWrite] at h
    split at h
    next => cases h; intro k h₁ h₂; omega
    next condition =>
      intro k h₁ h₂
      by_cases hk : k = t
      · subst k; simpa using condition
      · exact ih h k h₁ (by omega)

theorem counter_reset_priority (bits : Nat) (input : Nat → ClockInput) (t : Nat)
    (sync : (input t).sync = true) : counterSpec bits input (t + 1) = 0 := by
  simp [counterSpec, sync]

theorem counter_stall (bits : Nat) (input : Nat → ClockInput) (t : Nat)
    (sync : (input t).sync = false) (en : (input t).enable = false) :
    counterSpec bits input (t + 1) = counterSpec bits input t := by
  simp [counterSpec, sync, en]

theorem counter_bounded (bits : Nat) (input : Nat → ClockInput) (t : Nat) :
    counterSpec bits input t < 2 ^ bits := by
  have hp : 0 < 2 ^ bits := Nat.pow_pos (by decide)
  induction t with
  | zero => simpa [counterSpec] using hp
  | succ t ih =>
    simp only [counterSpec]
    split
    · exact hp
    · split
      · exact Nat.mod_lt _ hp
      · exact ih

theorem delaySpec_delivery {α : Type} (z : α) (d : Nat) (s : Nat → α) (t : Nat) :
    delaySpec z d s (t + d) = s t := by simp [delaySpec]

theorem delaySpec_startup {α : Type} (z : α) (d : Nat) (s : Nat → α) (t : Nat)
    (h : t < d) : delaySpec z d s t = z := by simp [delaySpec, Nat.not_le.mpr h]

theorem delaySpec_compose {α : Type} (z : α) (a b : Nat) (s : Nat → α) (t : Nat) :
    delaySpec z a (delaySpec z b s) t = delaySpec z (a + b) s t := by
  unfold delaySpec
  by_cases h : a ≤ t
  · by_cases h₂ : b ≤ t - a
    · have h₃ : a + b ≤ t := by omega
      have hs : t - a - b = t - (a + b) := by omega
      simp [h, h₂, h₃, hs]
    · have h₃ : ¬ a + b ≤ t := by omega
      simp [h, h₂, h₃]
  · have h₃ : ¬ a + b ≤ t := by omega
    simp [h, h₃]

def eventOrigin (c : ClockConfig) (input : Nat → ClockInput) (t : Nat) : Option Nat :=
  if c.outputLatency ≤ t ∧ (input (t - c.outputLatency)).enable = true
  then some (t - c.outputLatency) else none

theorem public_delivery (c : ClockConfig) (input : Nat → ClockInput) (event : Nat) :
    (clockTrace c input (event + c.outputLatency)).valid = (input event).enable ∧
    (clockTrace c input (event + c.outputLatency)).syncOut = (input event).sync ∧
    (clockTrace c input (event + c.outputLatency)).miscOut = (input event).misc := by
  have h := clock_contract c input
  rw [h.valid, h.syncOut, h.miscOut]
  simp [delaySpec_delivery]

theorem public_startup (c : ClockConfig) (input : Nat → ClockInput) (t : Nat)
    (h : t < c.outputLatency) :
    (clockTrace c input t).valid = false ∧
    (clockTrace c input t).syncOut = false ∧
    (clockTrace c input t).miscOut = 0 := by
  have hc := clock_contract c input
  rw [hc.valid, hc.syncOut, hc.miscOut]
  simp [delaySpec_startup, h]

theorem event_identity (c : ClockConfig) (input : Nat → ClockInput) (t event : Nat) :
    eventOrigin c input t = some event ↔
      t = event + c.outputLatency ∧ (input event).enable = true := by
  constructor
  · intro h
    unfold eventOrigin at h
    split at h
    next valid =>
      have he : t - c.outputLatency = event := Option.some.inj h
      constructor
      · omega
      · simpa [he] using valid.2
    next => contradiction
  · rintro ⟨rfl, hen⟩
    simp [eventOrigin, hen]

theorem every_enabled_event_delivered (c : ClockConfig) (input : Nat → ClockInput)
    (event : Nat) (h : (input event).enable = true) :
    eventOrigin c input (event + c.outputLatency) = some event ∧
    (clockTrace c input (event + c.outputLatency)).valid = true := by
  constructor
  · exact (event_identity c input _ _).mpr ⟨rfl, h⟩
  · rw [(public_delivery c input event).1, h]

theorem no_duplicate_event (c : ClockConfig) (input : Nat → ClockInput)
    (t₁ t₂ event : Nat) (h₁ : eventOrigin c input t₁ = some event)
    (h₂ : eventOrigin c input t₂ = some event) : t₁ = t₂ := by
  have h₁ := (event_identity c input _ _).mp h₁
  have h₂ := (event_identity c input _ _).mp h₂
  omega

theorem event_order (c : ClockConfig) (input : Nat → ClockInput)
    (t₁ t₂ e₁ e₂ : Nat) (h₁ : eventOrigin c input t₁ = some e₁)
    (h₂ : eventOrigin c input t₂ = some e₂) : t₁ < t₂ ↔ e₁ < e₂ := by
  have h₁ := (event_identity c input _ _).mp h₁
  have h₂ := (event_identity c input _ _).mp h₂
  omega

theorem productive_every_config (c : ClockConfig) (t : Nat) :
    (clockTrace c (fun _ => { enable := true }) (t + c.outputLatency)).valid = true := by
  exact (public_delivery c (fun _ => { enable := true }) t).1

theorem run_prefix (c : ClockConfig) (a b : Nat → ClockInput) (t : Nat)
    (h : ∀ k, k < t → a k = b k) : run c a t = run c b t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run, run, ih (fun k hk => h k (by omega)), h t (by omega)]

theorem trace_prefix (c : ClockConfig) (a b : Nat → ClockInput) (t : Nat)
    (h : ∀ k, k ≤ t → a k = b k) : clockTrace c a t = clockTrace c b t := by
  unfold clockTrace
  rw [run_prefix c a b t (fun k hk => h k (by omega)), h t (by omega)]

end Casper.FeedbackOsc
