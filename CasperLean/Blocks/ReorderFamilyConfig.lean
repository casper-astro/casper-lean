import Std

/-!
Signed, scalar-integer configuration resolution for the pinned m2025a reorder
initializer. `RawPlan` retains the source's integer expressions; `Boundary`
separates unresolved MATLAB/vendor interpretation from explicit source errors.
The executable circuit lives in the other family modules. No physical vendor
default or MATLAB evaluation claim follows from successful Lean resolution.
-/

namespace Casper.ReorderFamily

inductive Mode where
  | identity
  | inplaceTwo
  | inplaceGeneral
  | doubleBuffer
  deriving DecidableEq, BEq, Repr

theorem mode_beq_eq_decide (left right : Mode) :
    (left == right) = decide (left = right) := by
  cases left <;> cases right <;> rfl

structure RawConfig where
  map : List Int := []
  nBits : Int := 0
  mapLatency : Int := 1
  bramLatency : Int := 1
  fanoutLatency : Int := 0
  nInputs : Int := 1
  doubleBuffer : Int := 0
  softwareControlled : Bool := false
  bramMap : Bool := false
  deriving DecidableEq, BEq, Repr

def maskDefaults : RawConfig := {}

def initializerDefaults : RawConfig :=
  { map := [0, 7, 1, 3, 2, 5, 6, 4], mapLatency := 2, bramMap := true }

def effectiveDoubleBuffer (raw : RawConfig) : Int :=
  if raw.softwareControlled then 1 else raw.doubleBuffer

def ceilBits (n : Nat) : Nat :=
  if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

def isPowerTwo (n : Nat) : Bool :=
  n != 0 && 2 ^ Nat.log2 n == n

/-- Internal failure is defensively bounded. Only validated permutations enter the walk.
Repeated visits to an already counted cycle do not change its LCM. -/
inductive OrderResult where
  | found (order : Nat)
  | indexError (index : Int)
  | invalid
  deriving DecidableEq, BEq, Repr

def cycleWalk (values : List Int) (start : Nat) : Nat → Int → Nat → OrderResult
  | 0, _, _ => .invalid
  | fuel + 1, current, count =>
      if current == (Int.ofNat start) then .found count
      else if current < 0 then .invalid
      else if values.length ≤ current.toNat then .indexError current
      else cycleWalk values start fuel (values.getD current.toNat (-1)) (count + 1)

def cycleOrder (values : List Int) (start : Nat) : OrderResult :=
  cycleWalk values start (values.length + 1) (values.getD start (-1)) 1

def orderFold (values : List Int) : List Nat → Nat → OrderResult
  | [], accumulated => .found accumulated
  | start :: rest, accumulated =>
      match cycleOrder values start with
      | .found n => orderFold values rest (Nat.lcm accumulated n)
      | .indexError i => .indexError i
      | .invalid => .invalid

def permutation (values : List Int) : Bool :=
  (List.range values.length).all fun i => values.contains (Int.ofNat i)

def computeOrder (values : List Int) : OrderResult :=
  if permutation values then orderFold values (List.range values.length) 1 else .invalid

theorem invalid_permutation_rejected (values : List Int) (bad : permutation values = false) :
    computeOrder values = .invalid := by simp [computeOrder, bad]

/-- Memory type selection from reorder_init.m (zero-latency BRAM falls back to distributed). -/
def mapMemoryType (bramMap : Bool) (mapLatency : Nat) : String :=
  if bramMap && 0 < mapLatency then "Block RAM" else "Distributed memory"

def mapOptimize (bramMap : Bool) (mapLatency : Nat) : String :=
  if mapMemoryType bramMap mapLatency == "Block RAM" then "Speed" else "Area"

def bufferMemoryType (bramLatency : Nat) : String :=
  if bramLatency == 0 then "Distributed memory" else "Block RAM"

def combinedMemoryType (bufferDelay : Nat) : String :=
  if bufferDelay == 0 then "Distributed memory" else "Block RAM"

/-- Bounded higher-order update ROM latency and write pipeline (reorder_init.m lines 404-405). -/
def updateLatency (mapLength mapLatency : Nat) : Nat :=
  min mapLatency (mapLength - 2)

def writePipeline (mapLength mapLatency : Nat) : Nat :=
  updateLatency mapLength mapLatency + 2

/-- Software-controlled shared_bram output registers (reorder_init.m lines 114-117). -/
def sharedBramRegPrim (mapLatency : Nat) : Bool := decide (2 ≤ mapLatency)

def sharedBramRegCore (mapLatency : Nat) : Bool := mapLatency == 3

/-- Signed two's-complement initializer entry for current_map (reorder_init.m line 409). -/
def signedInitialMapEntry (frameLen address : Nat) : Int :=
  if address < frameLen / 2 then (address : Int)
  else (address : Int) - (frameLen : Int)

/-- Signed fixed-point packing (bin_pt = 0) of doubles2unsigned.m into width unsigned bits. -/
def signedPackBits (width : Nat) (value : Int) : Nat :=
  if width == 0 then 0
  else
    let half : Nat := 2 ^ (width - 1)
    if (half : Int) ≤ value then half - 1
    else if value < -(half : Int) then half
    else if 0 ≤ value then value.toNat
    else (((2 ^ width : Nat) : Int) + value).toNat

theorem signed_initial_map_exact (bits address : Nat) (pos : 0 < bits) (lt : address < 2 ^ bits) :
    signedPackBits bits (signedInitialMapEntry (2 ^ bits) address) = address := by
  have powEq : 2 ^ bits = 2 * 2 ^ (bits - 1) := by
    cases bits with
    | zero => omega
    | succ k => simp [Nat.pow_succ, Nat.mul_comm]
  have halfEq : 2 ^ bits / 2 = 2 ^ (bits - 1) := by omega
  have bitsNe : (bits == 0) = false := by
    simp only [beq_eq_false_iff_ne]; omega
  unfold signedPackBits signedInitialMapEntry
  simp only [bitsNe, Bool.false_eq_true, ite_false, halfEq]
  split
  next hlow =>
    have h1 : ¬ (((2 ^ (bits - 1) : Nat) : Int) ≤ (address : Int)) := by omega
    have h2 : ¬ ((address : Int) < -((2 ^ (bits - 1) : Nat) : Int)) := by omega
    have h3 : (0 : Int) ≤ (address : Int) := by omega
    simp only [h1, ite_false, h2, h3, ite_true]
    omega
  next hhigh =>
    have h1 : ¬ (((2 ^ (bits - 1) : Nat) : Int) ≤ (address : Int) - ((2 ^ bits : Nat) : Int)) := by omega
    have h2 : ¬ ((address : Int) - ((2 ^ bits : Nat) : Int) < -((2 ^ (bits - 1) : Nat) : Int)) := by omega
    have h3 : ¬ ((0 : Int) ≤ (address : Int) - ((2 ^ bits : Nat) : Int)) := by omega
    simp only [h1, ite_false, h2, h3]
    omega

inductive SourceError where
  | badMapLatency | badBramLatency | badFanoutLatency | badInputs
  | softwareLatency | doubleBufferOutsideRange | mapLengthNotPowerTwo
  | invalidPermutation | pipelineOverflow | zeroAddressWidth
  | packedLayout | mapLayout
  deriving DecidableEq, BEq, Repr

def modeOf (db : Int) (order : Nat) : Mode :=
  if order == 1 then .identity
  else if db == 0 then
    if order == 2 then .inplaceTwo else .inplaceGeneral
  else .doubleBuffer

structure RawPlan where
  raw : RawConfig
  effectiveDoubleBuffer : Int
  order : Nat
  mode : Mode
  mapBits : Nat
  deriving DecidableEq, BEq, Repr

def makeRawPlan (raw : RawConfig) (order : Nat) : RawPlan :=
  { raw := raw, effectiveDoubleBuffer := effectiveDoubleBuffer raw,
    order := order, mode := modeOf (effectiveDoubleBuffer raw) order,
    mapBits := ceilBits raw.map.length }

def RawPlan.wide (p : RawPlan) : Bool :=
  (p.mode == .inplaceTwo || p.mode == .inplaceGeneral) && 0 < p.raw.nBits

def RawPlan.preDelayExpr (p : RawPlan) : Int :=
  if p.effectiveDoubleBuffer == 0 then
    if p.order == 2 then p.raw.mapLatency + 1 else p.raw.mapLatency + 2
  else p.raw.mapLatency

def RawPlan.sidebandDelayExpr (p : RawPlan) : Int :=
  p.raw.bramLatency + p.raw.fanoutLatency +
    if p.effectiveDoubleBuffer == 1 then 2 else 0

def RawPlan.readLatencyExpr (p : RawPlan) : Int :=
  if p.wide then p.raw.bramLatency else p.raw.bramLatency + p.raw.fanoutLatency

def RawPlan.writeFanLatencyExpr (p : RawPlan) : Int :=
  if p.wide then p.raw.fanoutLatency else 0

inductive RawOutcome where
  | empty
  | sourceError (error : SourceError)
  | emitted (plan : RawPlan)
  deriving DecidableEq, BEq, Repr

def maxDelay : Nat := 2147483647

def latencyOK (n : Int) : Bool := 0 ≤ n && n ≤ maxDelay

def afterOrder (raw : RawConfig) (order : Nat) : RawOutcome :=
  let p := makeRawPlan raw order
  if p.sidebandDelayExpr > maxDelay ∨
      p.preDelayExpr + (ceilBits raw.nInputs.toNat : Int) > maxDelay then
    .sourceError .pipelineOverflow
  else .emitted p

def chooseOrder (raw : RawConfig) : RawOutcome :=
  if effectiveDoubleBuffer raw == 1 then afterOrder raw 2
  else
    match computeOrder raw.map with
    | .found n => afterOrder raw n
    | _ => .sourceError .invalidPermutation

def planRaw (raw : RawConfig) : RawOutcome :=
  if raw.map.isEmpty then .empty
  else if !latencyOK raw.mapLatency then .sourceError .badMapLatency
  else if !latencyOK raw.bramLatency then .sourceError .badBramLatency
  else if !latencyOK raw.fanoutLatency then .sourceError .badFanoutLatency
  else if raw.nInputs ≤ 0 then .sourceError .badInputs
  else if 2 ^ ceilBits raw.map.length ≠ raw.map.length then .sourceError .mapLengthNotPowerTwo
  else if raw.softwareControlled && (raw.mapLatency < 1 || 3 < raw.mapLatency) then
    .sourceError .softwareLatency
  else if effectiveDoubleBuffer raw ≠ 0 ∧ effectiveDoubleBuffer raw ≠ 1 then
    .sourceError .doubleBufferOutsideRange
  else chooseOrder raw

inductive Boundary where
  | negativePackedWidth | unsignedRomInitializer
  deriving DecidableEq, BEq, Repr

/-- The generator initially describes full 64-bit columns and a final remainder.
The child then repacks their aggregate width, rather than keeping these columns
as separate physical memories. -/
def dataWidthChunks (width : Nat) : List Nat :=
  List.replicate (width / 64) 64 ++
    if width % 64 == 0 then [] else [width % 64]

def sumChunks : List Nat → Nat
  | [] => 0
  | width :: rest => width + sumChunks rest

def packedColumns (width wordWidth : Nat) : Nat :=
  (width + wordWidth - 1) / wordWidth

structure Resolved where
  raw : RawConfig
  mode : Mode
  mapWords : List Nat
  mapBits : Nat
  order : Nat
  lanes : Nat
  repLatency : Nat
  preDelay : Nat
  mapLatency : Nat
  readLatency : Nat
  writeFanLatency : Nat
  deriving DecidableEq, BEq, Repr

def frameLength (c : Resolved) : Nat := c.mapWords.length

def inputDelay (c : Resolved) : Nat := c.preDelay + c.repLatency

def doubleExtra (c : Resolved) : Nat := if c.mode == .doubleBuffer then 2 else 0

def postDelay (c : Resolved) : Nat := c.writeFanLatency + c.readLatency + doubleExtra c

def outputDelay (c : Resolved) : Nat := inputDelay c + postDelay c

def mapAt (c : Resolved) (address : Nat) : Nat :=
  c.mapWords.getD (address % frameLength c) 0

def isWide (c : Resolved) : Bool :=
  (c.mode == .inplaceTwo || c.mode == .inplaceGeneral) && 0 < c.raw.nBits

def resolveEmission (p : RawPlan) : Resolved :=
  { raw := p.raw, mode := p.mode, mapWords := p.raw.map.map Int.toNat,
    mapBits := p.mapBits, order := p.order, lanes := p.raw.nInputs.toNat,
    repLatency := ceilBits p.raw.nInputs.toNat,
    preDelay := p.preDelayExpr.toNat, mapLatency := p.raw.mapLatency.toNat,
    readLatency := p.readLatencyExpr.toNat,
    writeFanLatency := p.writeFanLatencyExpr.toNat }

def rawRomWordsInRange (raw : RawConfig) : Bool :=
  raw.map.all fun value => 0 ≤ value && value < Int.ofNat raw.map.length

/-- Speed policy at ratio 1 and fanout 1. A deep single-port memory delegates
to the dual-port generator with B idle. -/
def tileMinimum (dual : Bool) (rows : Nat) : Nat :=
  let scale := if dual then 2 else 1
  if rows ≥ 16384 * scale then 1 else if rows ≥ 8192 * scale then 2
  else if rows ≥ 4096 * scale then 4 else if rows ≥ 2048 * scale then 9
  else if rows ≥ 1024 * scale then 18 else 36

def dualFits (banks count : Nat) : Bool :=
  let spacing := min 10 (max 1 (4096 / (8 * count)))
  let height := 20 + max (400 + spacing * (8 * count))
    (max (40 + 95 * min 128 count) (2 * (10 * count + 40)))
  let width := 560 + 220 * ((count - 1) / 128)
  count * 55 ≤ 32768 && banks ≤ (24767 / height) * (32317 / width)

def layout (dual block : Bool) (rows bits : Nat) : Option Nat :=
  let limit := if block then 131072 else 65536
  let banked := dual || rows > limit
  let lower := tileMinimum banked (min rows limit)
  [1, 2, 4, 9, 18, 36].find? fun w =>
    w ≥ lower && (if banked then dualFits (packedColumns rows limit) (packedColumns bits w)
                  else decide (packedColumns bits w * 40 ≤ 8192))

def mapBlock (p : RawPlan) := p.raw.bramMap && 0 < p.raw.mapLatency

def packedTile (p : RawPlan) :=
  layout false (0 < p.raw.bramLatency) p.raw.map.length p.raw.nBits.toNat

def mapTile (p : RawPlan) := layout true (mapBlock p) p.raw.map.length p.mapBits

inductive Resolution where
  | empty
  | sourceError (error : SourceError)
  | boundary (reason : Boundary) (plan : RawPlan)
  | ready (config : Resolved)
  deriving DecidableEq, BEq, Repr

def resolvePlan (p : RawPlan) : Resolution :=
  if p.mode ≠ .identity ∧ p.mapBits = 0 then .sourceError .zeroAddressWidth
  else if (p.mode = .inplaceTwo ∨ p.mode = .inplaceGeneral) ∧ p.raw.nBits < 0 then
    .boundary .negativePackedWidth p
  else if p.wide ∧ packedTile p = none then .sourceError .packedLayout
  else if p.mode = .inplaceGeneral ∧ mapTile p = none then .sourceError .mapLayout
  else if !rawRomWordsInRange p.raw then .boundary .unsignedRomInitializer p
  else .ready (resolveEmission p)

def resolve (raw : RawConfig) : Resolution :=
  match planRaw raw with
  | .empty => .empty
  | .sourceError error => .sourceError error
  | .emitted p => resolvePlan p

/-- Structural configuration conditions only: this does not assume a circuit
output, permutation result, memory correctness, or refinement theorem. -/
def WellFormed (c : Resolved) : Prop :=
  0 < frameLength c ∧
  2 ^ c.mapBits = frameLength c ∧
  0 < c.lanes ∧
  c.repLatency = ceilBits c.lanes ∧
  c.mapWords = c.raw.map.map Int.toNat ∧
  rawRomWordsInRange c.raw = true ∧
  c.mode = modeOf (effectiveDoubleBuffer c.raw) c.order ∧
  c.mapBits = ceilBits c.raw.map.length ∧
  c.lanes = c.raw.nInputs.toNat ∧
  0 < c.order ∧
  (effectiveDoubleBuffer c.raw = 0 ∨ effectiveDoubleBuffer c.raw = 1) ∧
  (c.mode = .identity ∨ 0 < c.mapBits) ∧
  (c.mode ≠ .doubleBuffer ∨ c.order = 2) ∧
  (isWide c = false ∨ packedTile (makeRawPlan c.raw c.order) ≠ none) ∧
  (c.mode ≠ .inplaceGeneral ∨ mapTile (makeRawPlan c.raw c.order) ≠ none) ∧
  Int.ofNat c.preDelay = (makeRawPlan c.raw c.order).preDelayExpr ∧
  c.mapLatency = c.raw.mapLatency.toNat ∧
  Int.ofNat c.readLatency = (makeRawPlan c.raw c.order).readLatencyExpr ∧
  Int.ofNat c.writeFanLatency = (makeRawPlan c.raw c.order).writeFanLatencyExpr ∧
  (c.mode = .identity ∨ 0 ≤ c.raw.mapLatency) ∧
  inputDelay c ≤ maxDelay ∧ postDelay c ≤ maxDelay

theorem cycleWalk_found_pos (values : List Int) (start fuel : Nat) :
    ∀ (current : Int) (count n : Nat), 0 < count →
      cycleWalk values start fuel current count = .found n → 0 < n := by
  induction fuel with
  | zero => intro current count n _ h; simp [cycleWalk] at h
  | succ fuel ih =>
      intro current count n positive h
      simp only [cycleWalk] at h
      split at h
      next => cases h; exact positive
      next =>
        split at h
        next => cases h
        next =>
          split at h
          next => cases h
          next => exact ih _ (count + 1) n (Nat.succ_pos count) h

theorem orderFold_found_pos (values : List Int) (starts : List Nat) :
    ∀ (accumulated n : Nat), 0 < accumulated →
      orderFold values starts accumulated = .found n → 0 < n := by
  induction starts with
  | nil => intro accumulated n positive h; simp only [orderFold] at h; cases h; exact positive
  | cons start rest ih =>
      intro accumulated n positive h
      simp only [orderFold] at h
      cases hc : cycleOrder values start with
      | found k =>
          simp only [hc] at h
          have hk : 0 < k := cycleWalk_found_pos values start _ _ 1 k (by decide) hc
          exact ih _ n (Nat.lcm_pos positive hk) h
      | indexError index => simp [hc] at h
      | invalid => simp [hc] at h

theorem computeOrder_found_pos (values : List Int) (n : Nat)
    (h : computeOrder values = .found n) : 0 < n := by
  unfold computeOrder at h
  split at h
  · exact orderFold_found_pos values _ 1 n (by decide) h
  · cases h

theorem resolvePlan_emission (p : RawPlan) (c : Resolved)
    (ready : resolvePlan p = .ready c) :
    c = resolveEmission p ∧ (p.mode = .identity ∨ 0 < p.mapBits) ∧
    (p.wide = false ∨ packedTile p ≠ none) ∧
    (p.mode ≠ .inplaceGeneral ∨ mapTile p ≠ none) ∧ rawRomWordsInRange p.raw = true := by
  unfold resolvePlan at ready
  split at ready <;> try cases ready
  split at ready <;> try cases ready
  split at ready <;> try cases ready
  split at ready <;> try cases ready
  split at ready <;> try cases ready
  grind

theorem afterOrder_plan (raw : RawConfig) (order : Nat) (p : RawPlan)
    (h : afterOrder raw order = .emitted p) :
    p = makeRawPlan raw order ∧ p.sidebandDelayExpr ≤ maxDelay ∧
    p.preDelayExpr + (ceilBits raw.nInputs.toNat : Int) ≤ maxDelay := by
  simp only [afterOrder] at h
  split at h
  · cases h
  · cases h
    exact ⟨rfl, by omega, by omega⟩

theorem chooseOrder_plan (raw : RawConfig) (p : RawPlan)
    (h : chooseOrder raw = .emitted p) :
    ∃ order, 0 < order ∧ afterOrder raw order = .emitted p ∧
      ((effectiveDoubleBuffer raw = 1 ∧ order = 2) ∨
       (effectiveDoubleBuffer raw ≠ 1 ∧ computeOrder raw.map = .found order)) := by
  unfold chooseOrder at h
  split at h
  next hd => exact ⟨2, by decide, h, Or.inl ⟨by simpa using hd, rfl⟩⟩
  next hd =>
    cases ho : computeOrder raw.map with
    | found n =>
      simp only [ho] at h
      exact ⟨n, computeOrder_found_pos _ _ ho, h, Or.inr ⟨by simpa using hd, rfl⟩⟩
    | indexError _ => simp only [ho] at h; cases h
    | invalid => simp only [ho] at h; cases h

theorem planRaw_emitted (raw : RawConfig) (p : RawPlan)
    (h : planRaw raw = .emitted p) :
    0 < raw.map.length ∧ 0 ≤ raw.mapLatency ∧ 0 ≤ raw.bramLatency ∧
    0 ≤ raw.fanoutLatency ∧ 0 < raw.nInputs ∧ 2 ^ ceilBits raw.map.length = raw.map.length ∧
    (effectiveDoubleBuffer raw = 0 ∨ effectiveDoubleBuffer raw = 1) ∧
    chooseOrder raw = .emitted p := by
  unfold planRaw at h
  repeat' first | split at h | cases h
  simp_all [latencyOK]
  all_goals grind

theorem resolved_plan (raw : RawConfig) (c : Resolved) (h : resolve raw = .ready c) :
    ∃ p, planRaw raw = .emitted p ∧ resolvePlan p = .ready c := by
  unfold resolve at h
  cases he : planRaw raw with
  | emitted p => simp only [he] at h; exact ⟨p, rfl, h⟩
  | empty => simp only [he] at h; cases h
  | sourceError _ => simp only [he] at h; cases h

theorem resolve_wellFormed (raw : RawConfig) (c : Resolved)
    (h : resolve raw = .ready c) : WellFormed c ∧ c.repLatency = ceilBits c.lanes := by
  obtain ⟨p, emitted, ready⟩ := resolved_plan _ _ h
  obtain ⟨length, ml, bl, fl, lanes, power, db, choose⟩ := planRaw_emitted _ _ emitted
  obtain ⟨order, positive, after, source⟩ := chooseOrder_plan _ _ choose
  obtain ⟨rfl, post, pre⟩ := afterOrder_plan _ _ _ after
  obtain ⟨rfl, addr, packed, mapped, rom⟩ := resolvePlan_emission _ _ ready
  have hn : 0 ≤ (makeRawPlan raw order).preDelayExpr := by
    unfold RawPlan.preDelayExpr makeRawPlan
    dsimp only
    split
    · split <;> omega
    · omega
  have hr : 0 ≤ (makeRawPlan raw order).readLatencyExpr := by
    unfold RawPlan.readLatencyExpr makeRawPlan
    dsimp only
    split <;> omega
  have hf : 0 ≤ (makeRawPlan raw order).writeFanLatencyExpr := by
    unfold RawPlan.writeFanLatencyExpr makeRawPlan
    dsimp only
    split <;> omega
  have md : (makeRawPlan raw order).mode = .doubleBuffer ↔ effectiveDoubleBuffer raw = 1 := by
    change modeOf _ _ = .doubleBuffer ↔ _
    unfold modeOf
    split <;> try split
    all_goals grind
  have buffer : (makeRawPlan raw order).writeFanLatencyExpr + (makeRawPlan raw order).readLatencyExpr +
      (if (makeRawPlan raw order).mode == .doubleBuffer then 2 else 0) =
      (makeRawPlan raw order).sidebandDelayExpr := by
    simp only [RawPlan.writeFanLatencyExpr, RawPlan.readLatencyExpr, RawPlan.sidebandDelayExpr,
      mode_beq_eq_decide, decide_eq_true_eq, md, beq_iff_eq]
    change (if (makeRawPlan raw order).wide then raw.fanoutLatency else 0) +
      (if (makeRawPlan raw order).wide then raw.bramLatency else raw.bramLatency + raw.fanoutLatency) +
      (if effectiveDoubleBuffer raw = 1 then 2 else 0) =
      raw.bramLatency + raw.fanoutLatency + (if effectiveDoubleBuffer raw = 1 then 2 else 0)
    split <;> omega
  refine ⟨⟨?_, ?_, ?_, rfl, rfl, rom, rfl, rfl, rfl, positive, db, addr, ?_, packed,
    mapped, Int.toNat_of_nonneg hn, rfl, Int.toNat_of_nonneg hr,
    Int.toNat_of_nonneg hf, Or.inr ml, ?_, ?_⟩, rfl⟩
  · simpa [frameLength, resolveEmission, makeRawPlan] using length
  · simpa [frameLength, resolveEmission, makeRawPlan] using power
  · show 0 < raw.nInputs.toNat
    omega
  · change (makeRawPlan raw order).mode ≠ .doubleBuffer ∨ order = 2
    grind
  · change (makeRawPlan raw order).preDelayExpr.toNat + ceilBits raw.nInputs.toNat ≤ maxDelay
    change (makeRawPlan raw order).preDelayExpr + (ceilBits raw.nInputs.toNat : Int) ≤ maxDelay at pre
    omega
  · change (makeRawPlan raw order).writeFanLatencyExpr.toNat + (makeRawPlan raw order).readLatencyExpr.toNat +
      (if (makeRawPlan raw order).mode == .doubleBuffer then 2 else 0) ≤ maxDelay
    have hpost : (makeRawPlan raw order).sidebandDelayExpr ≤ (maxDelay : Int) := post
    have hsum : ((makeRawPlan raw order).writeFanLatencyExpr.toNat : Int) +
        ((makeRawPlan raw order).readLatencyExpr.toNat : Int) +
        ((if (makeRawPlan raw order).mode == .doubleBuffer then 2 else 0 : Nat) : Int) =
        (makeRawPlan raw order).sidebandDelayExpr := by
      rw [Int.toNat_of_nonneg hf, Int.toNat_of_nonneg hr]
      cases hm : ((makeRawPlan raw order).mode == .doubleBuffer) <;> simpa [hm] using buffer
    omega

theorem resolved_nonwide_fan_zero (raw : RawConfig) (c : Resolved)
    (resolved : resolve raw = .ready c) (nonwide : isWide c = false) :
    c.writeFanLatency = 0 := by
  rcases (resolve_wellFormed raw c resolved).1 with
    ⟨_, _, _, _, _, _, modeEq, _, _, _, _, _, _, _, _, _, _, _, fanEq, _⟩
  have planMode : (makeRawPlan c.raw c.order).mode = c.mode := modeEq.symm
  have planWide : (makeRawPlan c.raw c.order).wide = false := by
    unfold RawPlan.wide
    rw [planMode]
    change isWide c = false
    exact nonwide
  have zeroLatency : Int.ofNat c.writeFanLatency = 0 := by
    simpa [RawPlan.writeFanLatencyExpr, planWide] using fanEq
  change (c.writeFanLatency : Int) = 0 at zeroLatency
  omega

theorem resolved_identity_fan_zero (raw : RawConfig) (c : Resolved)
    (resolved : resolve raw = .ready c) (mode : c.mode = .identity) :
    c.writeFanLatency = 0 := by
  apply resolved_nonwide_fan_zero raw c resolved
  simp [isWide, mode, mode_beq_eq_decide]

theorem resolved_double_fan_zero (raw : RawConfig) (c : Resolved)
    (resolved : resolve raw = .ready c) (mode : c.mode = .doubleBuffer) :
    c.writeFanLatency = 0 := by
  apply resolved_nonwide_fan_zero raw c resolved
  simp [isWide, mode, mode_beq_eq_decide]

theorem mode_partition (mode : Mode) :
    mode = .identity ∨ mode = .inplaceTwo ∨ mode = .inplaceGeneral ∨
      mode = .doubleBuffer := by
  cases mode <;> simp

theorem configurations_exhaustive (raw : RawConfig) :
    resolve raw = .empty ∨
    (∃ error, resolve raw = .sourceError error) ∨
    (∃ reason plan, resolve raw = .boundary reason plan) ∨
    (∃ c, resolve raw = .ready c ∧ WellFormed c) := by
  cases hr : resolve raw with
  | empty => exact Or.inl rfl
  | sourceError error => exact Or.inr (Or.inl ⟨error, rfl⟩)
  | boundary reason plan => exact Or.inr (Or.inr (Or.inl ⟨reason, plan, rfl⟩))
  | ready c => exact Or.inr (Or.inr (Or.inr ⟨c, rfl, (resolve_wellFormed raw c hr).1⟩))

theorem empty_map_ignores_parameters (raw : RawConfig) (h : raw.map = []) :
    resolve raw = .empty := by
  simp [resolve, planRaw, h]

theorem software_forces_double (raw : RawConfig) (h : raw.softwareControlled = true) :
    effectiveDoubleBuffer raw = 1 := by
  simp [effectiveDoubleBuffer, h]

theorem defaults_are_distinct : maskDefaults ≠ initializerDefaults := by decide

theorem mask_default_is_empty : resolve maskDefaults = .empty := by decide

theorem fallback_general_order : computeOrder initializerDefaults.map = .found 4 := by decide

def identityWitness : RawConfig :=
  { map := [0], nBits := -7, mapLatency := 0, bramLatency := 0 }

def involutionWitness : RawConfig := { map := [1, 0], nInputs := 2 }

def generalWitness : RawConfig := { map := [1, 2, 0, 3] }

def wideWitness : RawConfig := { map := [1, 0], nBits := 65, fanoutLatency := 2 }

def doubleWitness : RawConfig :=
  { map := [1, 2, 0, 3], doubleBuffer := 1,
    nBits := -9, bramLatency := 0, fanoutLatency := 1 }

theorem identity_zero_buffer_resolves :
    resolve identityWitness = .ready (resolveEmission (makeRawPlan identityWitness 1)) := by decide

theorem involution_multilane_resolves :
    resolve involutionWitness = .ready (resolveEmission (makeRawPlan involutionWitness 2)) := by
  decide

theorem general_order_resolves :
    resolve generalWitness = .ready (resolveEmission (makeRawPlan generalWitness 3)) := by
  decide

theorem wide_memory_resolves :
    resolve wideWitness = .ready (resolveEmission (makeRawPlan wideWitness 2)) := by decide

theorem double_ignores_width_and_sums_nominals :
    resolve doubleWitness = .ready (resolveEmission (makeRawPlan doubleWitness 2)) := by decide

theorem duplicate_double_map_resolves :
    resolve { map := [0, 0], doubleBuffer := 1 } =
      .ready (resolveEmission (makeRawPlan { map := [0, 0], doubleBuffer := 1 } 2)) := by
  decide

theorem validation_precedence :
    resolve { map := [0, 0], doubleBuffer := -1 } = .sourceError .doubleBufferOutsideRange ∧
    resolve { map := [0, 0, 99] } = .sourceError .mapLengthNotPowerTwo ∧
    resolve { map := [0, 0] } = .sourceError .invalidPermutation ∧
    resolve { map := [-1, 0] } = .sourceError .invalidPermutation ∧
    resolve { map := [2, 0] } = .sourceError .invalidPermutation ∧
    resolve { map := [0], doubleBuffer := 1 } = .sourceError .zeroAddressWidth := by decide

theorem software_stock_mask_ready :
    let r : RawConfig := { map := [1, 0], softwareControlled := true }
    resolve r = .ready (resolveEmission (makeRawPlan r 2)) := by decide

theorem three_lanes_ready :
    let r : RawConfig := { map := [1, 0], nInputs := 3 }
    resolve r = .ready (resolveEmission (makeRawPlan r 2)) ∧
    (resolveEmission (makeRawPlan r 2)).repLatency = 2 := by decide

theorem delay_rejections :
    planRaw {map := [0], fanoutLatency := 9007199254740992} = .sourceError .badFanoutLatency ∧
    planRaw {map := [0], mapLatency := 2147483646} = .sourceError .pipelineOverflow ∧
    planRaw {map := [1,0], doubleBuffer := 1, bramLatency := 2147483646} =
      .sourceError .pipelineOverflow := by decide

theorem wide_word_chunks_boundary :
    wideWitness.nBits / 64 = 1 ∧ wideWitness.nBits % 64 = 1 := by decide

theorem sumChunks_append (left right : List Nat) :
    sumChunks (left ++ right) = sumChunks left + sumChunks right := by
  induction left with
  | nil => simp [sumChunks]
  | cons width rest ih => simp [sumChunks, ih, Nat.add_assoc]

theorem sumChunks_replicate (count width : Nat) :
    sumChunks (List.replicate count width) = count * width := by
  induction count with
  | zero => simp [sumChunks]
  | succ count ih =>
      simp [List.replicate_succ, sumChunks, ih, Nat.succ_mul, Nat.add_comm]

theorem dataWidthChunks_total (width : Nat) : sumChunks (dataWidthChunks width) = width := by
  unfold dataWidthChunks
  rw [sumChunks_append, sumChunks_replicate]
  split
  next h =>
    simp only [sumChunks, Nat.add_zero]
    have hz : width % 64 = 0 := by simpa using h
    omega
  next =>
    simp only [sumChunks, Nat.add_zero]
    omega

theorem packed_layout_threshold (width : Nat) :
    packedColumns width 36 * 40 ≤ 8192 ↔ width ≤ 7344 := by
  unfold packedColumns
  omega

theorem map_layout_threshold (width : Nat) :
    packedColumns width 36 * 55 ≤ 32768 ↔ width ≤ 21420 := by
  unfold packedColumns
  omega

theorem layout_search (dual block : Bool) (rows bits : Nat) :
    layout dual block rows bits = none ↔
      ∀ w ∈ [1,2,4,9,18,36],
        ¬ (w ≥ tileMinimum (dual || rows > (if block then 131072 else 65536))
            (min rows (if block then 131072 else 65536)) ∧
          (if dual || rows > (if block then 131072 else 65536) then
            dualFits (packedColumns rows (if block then 131072 else 65536)) (packedColumns bits w)
           else decide (packedColumns bits w * 40 ≤ 8192)) = true) := by
  simp only [layout, List.find?_eq_none, Bool.and_eq_true, decide_eq_true_eq]

theorem oversized_packed_memory_error :
    resolve { map := [1, 0], nBits := 7345 } = .sourceError .packedLayout ∧
    layout true true 4 21421 = none ∧ layout true true 4 21420 = some 36 ∧
    layout false true 2 7344 = some 36 ∧ layout false true 262144 7345 = some 18 := by decide

theorem oversized_width_ignored_by_double :
    resolve { map := [1, 0], nBits := 7345, doubleBuffer := 1 } =
      .ready (resolveEmission
        (makeRawPlan { map := [1, 0], nBits := 7345, doubleBuffer := 1 } 2)) := by decide

theorem software_latency_bounds (raw : RawConfig) (nonempty : raw.map.isEmpty = false)
    (latM : latencyOK raw.mapLatency = true) (latB : latencyOK raw.bramLatency = true)
    (latF : latencyOK raw.fanoutLatency = true) (posIn : 0 < raw.nInputs)
    (pow2 : 2 ^ ceilBits raw.map.length = raw.map.length)
    (sw : raw.softwareControlled = true) :
    (raw.mapLatency < 1 ∨ 3 < raw.mapLatency) → planRaw raw = .sourceError .softwareLatency := by
  intro bad
  unfold planRaw
  simp only [nonempty, Bool.false_eq_true, ite_false, latM, Bool.not_true, latB, latF,
    show ¬ (raw.nInputs ≤ 0) by omega, show ¬ (2 ^ ceilBits raw.map.length ≠ raw.map.length) by omega,
    sw, Bool.true_and]
  have hcond : (decide (raw.mapLatency < 1) || decide (3 < raw.mapLatency)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact bad
  simp [hcond]

theorem resolved_delays_within_max (raw : RawConfig) (c : Resolved)
    (h : resolve raw = .ready c) :
    inputDelay c ≤ maxDelay ∧ postDelay c ≤ maxDelay := by
  have wf := (resolve_wellFormed raw c h).1
  exact ⟨wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

theorem positive_lanes_rep_latency (raw : RawConfig) (c : Resolved)
    (h : resolve raw = .ready c) :
    0 < c.lanes ∧ c.repLatency = ceilBits c.lanes := by
  have wf := (resolve_wellFormed raw c h).1
  exact ⟨wf.2.2.1, wf.2.2.2.1⟩

theorem double_buffer_checked_before_order (raw : RawConfig)
    (nonempty : raw.map.isEmpty = false)
    (latM : latencyOK raw.mapLatency = true) (latB : latencyOK raw.bramLatency = true)
    (latF : latencyOK raw.fanoutLatency = true) (posIn : 0 < raw.nInputs)
    (pow2 : 2 ^ ceilBits raw.map.length = raw.map.length)
    (notSw : raw.softwareControlled = false)
    (badDb : raw.doubleBuffer ≠ 0 ∧ raw.doubleBuffer ≠ 1) :
    resolve raw = .sourceError .doubleBufferOutsideRange := by
  unfold resolve planRaw
  have eff : effectiveDoubleBuffer raw = raw.doubleBuffer := by simp [effectiveDoubleBuffer, notSw]
  simp [nonempty, latM, latB, latF, show ¬ (raw.nInputs ≤ 0) by omega,
    show ¬ (2 ^ ceilBits raw.map.length ≠ raw.map.length) by omega, notSw, eff, badDb.1, badDb.2]

theorem zero_latency_memory_fallback :
    mapMemoryType true 0 = "Distributed memory" ∧
    mapMemoryType true 1 = "Block RAM" ∧
    mapOptimize true 0 = "Area" ∧
    mapOptimize true 1 = "Speed" ∧
    bufferMemoryType 0 = "Distributed memory" ∧
    bufferMemoryType 1 = "Block RAM" ∧
    combinedMemoryType 0 = "Distributed memory" ∧
    combinedMemoryType 1 = "Block RAM" ∧
    sharedBramRegPrim 1 = false ∧ sharedBramRegCore 1 = false ∧
    sharedBramRegPrim 2 = true ∧ sharedBramRegCore 2 = false ∧
    sharedBramRegPrim 3 = true ∧ sharedBramRegCore 3 = true := by decide

theorem update_latency_bounded (mapLen mapLat : Nat) (h : 4 ≤ mapLen) :
    updateLatency mapLen mapLat + 2 ≤ mapLen ∧
    writePipeline mapLen mapLat ≤ mapLen ∧
    updateLatency mapLen mapLat ≤ mapLat := by
  unfold writePipeline updateLatency
  omega

end Casper.ReorderFamily
