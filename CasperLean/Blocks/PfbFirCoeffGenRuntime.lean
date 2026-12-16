import CasperLean.Blocks.PfbFirCoeffGenSource

/-!
Executable specialization of the generated Counter / `phase_zero` / address
replication / read-only banked RAM (with aligned bank-selector delay) /
conditional `munge` + `concat` (folded) or direct full-table Port A (unfolded) /
public Delay circuit at `xzackli/mlib_devel@6989d899ee09873333fdad1b6c182869bcfa027f`.

This interpreter is not `Netlist.run`. Its public specification below uses
unbounded event counts and closed clock indices, and never calls this
interpreter or its state/delay primitives. Both unset Counter reset-versus-enable
policies are represented explicitly. Startup data is an explicit input.
-/
namespace Casper.PfbFirCoeffGen

abbrev delay {α : Type u} (initial : α) (n : Nat) (input : Nat → α) (t : Nat) : α :=
  Casper.PfbCoeffGen.Runtime.delay initial n input t
abbrev packWords (width : Nat) (words : List (BitVec width)) :=
  Casper.PfbCoeffGen.Runtime.packWords width words
abbrev unpackWords (width count word : Nat) :=
  Casper.PfbCoeffGen.Runtime.unpackWords width count word

inductive ResetPolicy where
  | resetFirst | enableFirst
  deriving DecidableEq, Repr

def enabled (c : Config) (en : Nat → Bool) (t : Nat) : Bool := !c.async || en t
def resets (policy : ResetPolicy) (c : Config) (sync en : Nat → Bool) (t : Nat) : Bool :=
  sync t && (policy == .resetFirst || enabled c en t)

def counter (policy : ResetPolicy) (c : Config) (sync en : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => if resets policy c sync en t then 0
    else if enabled c en t then (counter policy c sync en t + 1) % c.depth
    else counter policy c sync en t

/-- Independent unbounded count of input-side service events since the last
effective reset; modular reduction is applied only in the public specification. -/
def eventCount (policy : ResetPolicy) (c : Config) (sync en : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => if resets policy c sync en t then 0
    else eventCount policy c sync en t + if enabled c en t then 1 else 0

def phaseSpec (policy : ResetPolicy) (c : Config) (sync en : Nat → Bool) (t : Nat) :=
  eventCount policy c sync en t % c.depth

theorem counter_history (policy : ResetPolicy) (c : Config) (sync en : Nat → Bool) (t : Nat) :
    counter policy c sync en t = phaseSpec policy c sync en t := by
  induction t with
  | zero => simp [counter, phaseSpec, eventCount]
  | succ t ih =>
    simp only [counter, phaseSpec, eventCount]
    cases hr : resets policy c sync en t <;> cases he : enabled c en t <;>
      simp [ih, phaseSpec, Nat.add_mod]

theorem counter_in_range (policy : ResetPolicy) (c : Config) (sync en : Nat → Bool) (t : Nat) :
    counter policy c sync en t < c.depth := by
  rw [counter_history]
  exact Nat.mod_lt _ c.depth_pos

theorem counter_control (policy : ResetPolicy) (c : Config) (sync en : Nat → Bool) (t : Nat) :
    (resets policy c sync en t = true → counter policy c sync en (t + 1) = 0) ∧
    (resets policy c sync en t = false → enabled c en t = false →
      counter policy c sync en (t + 1) = counter policy c sync en t) ∧
    (resets policy c sync en t = false → enabled c en t = true →
      counter policy c sync en (t + 1) = (counter policy c sync en t + 1) % c.depth) := by
  constructor
  · intro h; simp [counter, h]
  constructor <;> intro hr he <;> simp [counter, hr, he]

theorem all_service_count (policy : ResetPolicy) (c : Config) (t : Nat) :
    eventCount policy c (fun _ => false) (fun _ => true) t = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [eventCount, resets, enabled, ih]

theorem free_running_counter (policy : ResetPolicy) (c : Config) (t : Nat) :
    counter policy c (fun _ => false) (fun _ => true) t = t % c.depth := by
  simp [counter_history, phaseSpec, all_service_count]

abbrev ROM (c : Config) := Nat → Nat → BitVec c.width
abbrev Coefficients := Nat → Int × Nat

def resolveROM (c : Config) (coefficients : Coefficients) : ROM c := fun column address =>
  quantize c.width (coefficients (columnIndex c column address)).1
    (coefficients (columnIndex c column address)).2

def address (policy : ResetPolicy) (c : Config) (sync en : Nat → Bool) (portB : Bool) (t : Nat) :=
  if c.phaseBits = 0 then 0
  else if portB then c.depth - 1 - counter policy c sync en t
  else counter policy c sync en t

def addressSpec (policy : ResetPolicy) (c : Config) (sync en : Nat → Bool) (portB : Bool) (t : Nat) :=
  if portB then c.depth - 1 - phaseSpec policy c sync en t else phaseSpec policy c sync en t

/-- CASPER-188: when `phaseBits = 0` (`nInputs = pfbSize`, `depth = 1`),
`phase_zero` (`Constant 0`) agrees identically with the modular `phaseSpec` on
both forward and reversed addresses. -/
theorem phase_zero_counter_eq (policy : ResetPolicy) (c : Config)
    (h : c.nInputs = c.pfbSize) (sync en : Nat → Bool) (portB : Bool) (t : Nat) :
    c.depth = 1 ∧ counter policy c sync en t = 0 ∧
    address policy c sync en portB t = 0 ∧ addressSpec policy c sync en portB t = 0 := by
  have hz := zero_address_width c h
  have hc : counter policy c sync en t = 0 := by
    rw [counter_history]
    simp [phaseSpec, hz.1, Nat.mod_one]
  have hs : phaseSpec policy c sync en t = 0 := by
    simp [phaseSpec, hz.1, Nat.mod_one]
  refine ⟨hz.1, hc, by simp [address, hz.2.1], ?_⟩
  cases portB <;> simp [addressSpec, hz.1, hs]

theorem address_refinement (policy : ResetPolicy) (c : Config) (sync en : Nat → Bool)
    (portB : Bool) (t : Nat) :
    address policy c sync en portB t = addressSpec policy c sync en portB t := by
  by_cases hp : c.phaseBits = 0
  · have hd : c.depth = 1 := by simp [Config.depth, hp]
    have hs : phaseSpec policy c sync en t = 0 := by simp [phaseSpec, hd, Nat.mod_one]
    cases portB <;> simp [address, addressSpec, hp, hd, hs]
  · simp [address, addressSpec, hp, counter_history]

/-- One physical bank's memory is immutable because both WE constants are false. -/
def memoryStep (memory : Nat → α) (we : Bool) (addr : Nat) (value : α) : Nat → α :=
  if we then fun i => if i = addr then value else memory i else memory

def memoryRun (memory : Nat → α) : Nat → Nat → α
  | 0 => memory
  | t + 1 => memoryStep (memoryRun memory t) false 0 (memory 0)

theorem readonly_memory (memory : Nat → α) (t : Nat) : memoryRun memory t = memory := by
  induction t with
  | zero => rfl
  | succ t ih => simp [memoryRun, memoryStep, ih]

/-- Each bank's low address traverses `fan` address replication registers before
`bram` RAM pipeline stages. -/
def bankWord (c : Config) (rom : ROM c) (addr : Nat → Nat) (column bank : Nat) : Nat → BitVec c.width :=
  delay 0 c.bram (fun t => rom column
    (bank * bankSize + delay 0 c.fan (fun u => addr u % bankSize) t))

/-- CASPER-013 fixed at `6989d899`: `bus_dual_port_ram_init.m:397-406` delays
both `bank_a` and `bank_b` by `addra_latency = addrb_latency = fan_latency`
before `damsbs`/`dbmsbs` (`bram_latency`), aligning bank selection with low-bit
address replication on both ports. -/
def portWord (c : Config) (rom : ROM c) (addr : Nat → Nat) (column t : Nat) : BitVec c.width :=
  if c.depth ≤ bankSize then
    delay 0 c.bram (fun u => rom column (delay 0 c.fan addr u)) t
  else
    bankWord c rom addr column
      (delay 0 c.bram (delay 0 c.fan (fun u => addr u / bankSize)) t) t

/-- Unified closed effective address for BOTH shallow and deep banks (zero
bank-selector/row-offset skew). -/
def effectiveAddress (c : Config) (addr : Nat → Nat) (t : Nat) : Nat :=
  if t < c.latency then 0 else addr (t - c.latency)

def portSpec (c : Config) (rom : ROM c) (addr : Nat → Nat) (column t : Nat) : BitVec c.width :=
  if t < c.bram then 0 else rom column (effectiveAddress c addr t)

/-- CASPER-013: both shallow and deep banked ROM reads refine the exact unified
delayed address `effectiveAddress c addr t` with zero bank-boundary skew. -/
theorem port_refinement (c : Config) (rom : ROM c) (addr : Nat → Nat) (column t : Nat) :
    portWord c rom addr column t = portSpec c rom addr column t := by
  have hs : t - c.bram - c.fan = t - c.latency := by
    simp [Config.latency, Nat.sub_sub, Nat.add_comm]
  by_cases hb : t < c.bram
  · simp [portWord, portSpec, bankWord, Casper.PfbCoeffGen.Runtime.delay_closed, hb]
  · have ht : (t - c.bram < c.fan) ↔ t < c.latency := by
      simp only [Config.latency]
      omega
    by_cases hd : c.depth ≤ bankSize
    · simp [portWord, portSpec, effectiveAddress,
        Casper.PfbCoeffGen.Runtime.delay_closed, hb, ht, hs, hd]
    · by_cases hl : t < c.latency
      · have htf : t - c.bram < c.fan := ht.mpr hl
        simp [portWord, portSpec, bankWord, effectiveAddress,
          Casper.PfbCoeffGen.Runtime.delay_closed, hb, htf, hl, hd]
      · have htf : ¬t - c.bram < c.fan := fun h => hl (ht.mp h)
        have hrecomb :
            addr (t - c.latency) / bankSize * bankSize + addr (t - c.latency) % bankSize =
              addr (t - c.latency) := by
          simpa [Nat.mul_comm] using Nat.div_add_mod (addr (t - c.latency)) bankSize
        simp [portWord, portSpec, bankWord, effectiveAddress,
          Casper.PfbCoeffGen.Runtime.delay_closed, hb, htf, hl, hs, hd, hrecomb]

/-- CASPER-028 fixed at `6989d899`: folded mode concatenates Port A (first half)
with `munge`-reversed Port B (inverted address); unfolded mode emits all `count`
coefficients directly from Port A (`rom/1 -> coeffs/1`). -/
def coefficientWords (policy : ResetPolicy) (c : Config) (rom : ROM c)
    (sync en : Nat → Bool) (t : Nat) : List (BitVec c.width) :=
  if c.folded then
    (List.range c.half).map (fun j => portWord c rom (address policy c sync en false) j t) ++
    (List.range c.half).map (fun j => portWord c rom (address policy c sync en true) (c.half - 1 - j) t)
  else
    (List.range c.count).map (fun j => portWord c rom (address policy c sync en false) j t)

def coefficientSpec (policy : ResetPolicy) (c : Config) (rom : ROM c)
    (sync en : Nat → Bool) (t : Nat) : List (BitVec c.width) :=
  if c.folded then
    (List.range c.half).map (fun j => portSpec c rom (addressSpec policy c sync en false) j t) ++
    (List.range c.half).map (fun j => portSpec c rom (addressSpec policy c sync en true) (c.half - 1 - j) t)
  else
    (List.range c.count).map (fun j => portSpec c rom (addressSpec policy c sync en false) j t)

theorem coefficients_refinement (policy : ResetPolicy) (c : Config) (rom : ROM c)
    (sync en : Nat → Bool) (t : Nat) :
    coefficientWords policy c rom sync en t = coefficientSpec policy c rom sync en t := by
  have ha : ∀ b, address policy c sync en b = addressSpec policy c sync en b := by
    intro b; funext u; exact address_refinement policy c sync en b u
  cases hf : c.folded <;>
    simp only [coefficientWords, coefficientSpec, hf, port_refinement, ha]

theorem coefficient_shape (policy : ResetPolicy) (c : Config) (rom : ROM c)
    (sync en : Nat → Bool) (t : Nat) :
    (coefficientWords policy c rom sync en t).length = c.count := by
  cases hf : c.folded <;> simp [coefficientWords, hf, Config.count, Nat.two_mul]

def packed (c : Config) (words : List (BitVec c.width)) : BitVec c.packedWidth :=
  BitVec.ofNat c.packedWidth (packWords c.width words)

theorem packed_roundtrip (c : Config) (words : List (BitVec c.width))
    (h : words.length = c.count) :
    unpackWords c.width c.count (packed c words).toNat = words := by
  have hb := Casper.PfbCoeffGen.Runtime.packWords_bound c.width words
  have hb' : packWords c.width words < 2 ^ c.packedWidth := by
    rw [Config.packedWidth, Nat.mul_comm c.count c.width, Nat.pow_mul]
    simpa only [h] using hb
  simp only [packed, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb']
  rw [← h]
  exact Casper.PfbCoeffGen.Runtime.unpack_pack c.width words

structure Output (c : Config) (α : Type) where
  sync : Bool
  data : α
  coefficients : BitVec c.packedWidth
  valid : Option Bool
  origin : Option Nat
  deriving Repr

/-- `origin` is a proof instrument identifying payload clocks; it is not a port. -/
def run (policy : ResetPolicy) (c : Config) (rom : ROM c) (initialData : α)
    (data : Nat → α) (sync en : Nat → Bool) (t : Nat) : Output c α :=
  { sync := delay false c.latency sync t
    data := delay initialData c.latency data t
    coefficients := packed c (coefficientWords policy c rom sync en t)
    valid := if c.async then some (delay false c.latency en t) else none
    origin := delay none c.latency (fun u => some u) t }

/-- Public closed specification: independent unbounded event counts, clock
indices, explicit startup values, and aligned shallow/deep ROM reads. -/
def specification (policy : ResetPolicy) (c : Config) (rom : ROM c) (initialData : α)
    (data : Nat → α) (sync en : Nat → Bool) (t : Nat) : Output c α :=
  { sync := if t < c.latency then false else sync (t - c.latency)
    data := if t < c.latency then initialData else data (t - c.latency)
    coefficients := packed c (coefficientSpec policy c rom sync en t)
    valid := if c.async then some (if t < c.latency then false else en (t - c.latency)) else none
    origin := if t < c.latency then none else some (t - c.latency) }

theorem run_contract (policy : ResetPolicy) (c : Config) (rom : ROM c) (initialData : α)
    (data : Nat → α) (sync en : Nat → Bool) (t : Nat) :
    run policy c rom initialData data sync en t =
      specification policy c rom initialData data sync en t := by
  simp [run, specification, coefficients_refinement, Casper.PfbCoeffGen.Runtime.delay_closed]

theorem pipeline_alignment (policy : ResetPolicy) (c : Config) (rom : ROM c) (initialData : α)
    (data : Nat → α) (sync en : Nat → Bool) (u : Nat) :
    (run policy c rom initialData data sync en (u + c.latency)).data = data u ∧
    (run policy c rom initialData data sync en (u + c.latency)).sync = sync u ∧
    (run policy c rom initialData data sync en (u + c.latency)).origin = some u ∧
    (run policy c rom initialData data sync en (u + c.latency)).valid =
      if c.async then some (en u) else none := by
  rw [run_contract]
  have hlt : ¬u + c.latency < c.latency := by omega
  simp [specification, hlt]

theorem event_identity_injective (c : Config) (u v : Nat)
    (h : u + c.latency = v + c.latency) : u = v := by omega

theorem event_order (c : Config) (u v : Nat) :
    u + c.latency < v + c.latency ↔ u < v := by omega

theorem productive_delivery (policy : ResetPolicy) (c : Config) (rom : ROM c) (initialData : α)
    (data : Nat → α) (sync en : Nat → Bool) (u : Nat)
    (ha : c.async = true) (he : en u = true) :
    ∃ t, t = u + c.latency ∧
      (run policy c rom initialData data sync en t).valid = some true ∧
      (run policy c rom initialData data sync en t).data = data u ∧
      (run policy c rom initialData data sync en t).origin = some u := by
  refine ⟨u + c.latency, rfl, ?_⟩
  have h := pipeline_alignment policy c rom initialData data sync en u
  exact ⟨by simpa [ha, he] using h.2.2.2, h.1, h.2.2.1⟩

theorem unbounded_progress (policy : ResetPolicy) (c : Config) (rom : ROM c) (initialData : α)
    (data : Nat → α) (sync en : Nat → Bool)
    (ha : c.async = true) (service : ∀ n, ∃ u, n ≤ u ∧ en u = true) :
    ∀ n, ∃ t, n ≤ t ∧ (run policy c rom initialData data sync en t).valid = some true := by
  intro n
  obtain ⟨u, hu, he⟩ := service n
  obtain ⟨t, ht, hv, _⟩ := productive_delivery policy c rom initialData data sync en u ha he
  exact ⟨t, by omega, hv⟩

theorem startup_contract (policy : ResetPolicy) (c : Config) (rom : ROM c) (initialData : α)
    (data : Nat → α) (sync en : Nat → Bool) (t : Nat) (h : t < c.latency) :
    (run policy c rom initialData data sync en t).data = initialData ∧
    (run policy c rom initialData data sync en t).sync = false ∧
    (run policy c rom initialData data sync en t).origin = none := by
  rw [run_contract]
  simp [specification, h]

theorem zero_latency_bypass (policy : ResetPolicy) (c : Config) (rom : ROM c) (initialData : α)
    (data : Nat → α) (sync en : Nat → Bool) (t : Nat) (h : c.latency = 0) :
    (run policy c rom initialData data sync en t).data = data t ∧
    (run policy c rom initialData data sync en t).origin = some t := by
  rw [run_contract]
  simp [specification, h]

/-- Finite-prefix consistency of state: no later input can change a past phase. -/
theorem event_count_prefix (policy : ResetPolicy) (c : Config)
    (sync en sync' en' : Nat → Bool) (t : Nat)
    (hs : ∀ u, u < t → sync u = sync' u)
    (he : ∀ u, u < t → en u = en' u) :
    eventCount policy c sync en t = eventCount policy c sync' en' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hs0 := hs t (by omega)
    have he0 := he t (by omega)
    have hp := ih (fun u hu => hs u (by omega)) (fun u hu => he u (by omega))
    simp [eventCount, resets, enabled, hs0, he0, hp]

theorem resolved_coefficients_contract (policy : ResetPolicy) (c : Config)
    (coefficients : Coefficients) (initialData : α) (data : Nat → α)
    (sync en : Nat → Bool) (t : Nat) :
    run policy c (resolveROM c coefficients) initialData data sync en t =
      specification policy c (resolveROM c coefficients) initialData data sync en t :=
  run_contract policy c (resolveROM c coefficients) initialData data sync en t

theorem resolved_packed_values (policy : ResetPolicy) (c : Config)
    (coefficients : Coefficients) (initialData : α) (data : Nat → α)
    (sync en : Nat → Bool) (t : Nat) :
    unpackWords c.width c.count
      (run policy c (resolveROM c coefficients) initialData data sync en t).coefficients.toNat =
    if c.folded then
      (List.range c.half).map (fun j => if t < c.bram then 0 else
        quantize c.width
          (coefficients (columnIndex c j
            (effectiveAddress c (addressSpec policy c sync en false) t))).1
          (coefficients (columnIndex c j
            (effectiveAddress c (addressSpec policy c sync en false) t))).2) ++
      (List.range c.half).map (fun j => if t < c.bram then 0 else
        quantize c.width
          (coefficients (columnIndex c (c.half - 1 - j)
            (effectiveAddress c (addressSpec policy c sync en true) t))).1
          (coefficients (columnIndex c (c.half - 1 - j)
            (effectiveAddress c (addressSpec policy c sync en true) t))).2)
    else
      (List.range c.count).map (fun j => if t < c.bram then 0 else
        quantize c.width
          (coefficients (columnIndex c j
            (effectiveAddress c (addressSpec policy c sync en false) t))).1
          (coefficients (columnIndex c j
            (effectiveAddress c (addressSpec policy c sync en false) t))).2) := by
  change unpackWords c.width c.count
    (packed c (coefficientWords policy c (resolveROM c coefficients) sync en t)).toNat = _
  rw [packed_roundtrip c _ (coefficient_shape policy c (resolveROM c coefficients) sync en t)]
  rw [coefficients_refinement]
  cases hf : c.folded <;> simp [coefficientSpec, hf, portSpec, resolveROM]

/-- CASPER-028 positive end-to-end contract: when `c.folded = computeFolded c coefficients`
(the exact symmetry check in `pfb_fir_coeff_gen_init.m:158`), BOTH symmetric
(folded) and asymmetric (unfolded) windows emit the exact direct quantized
coefficients for every tap and lane at every post-fill clock `t ≥ c.latency`. -/
theorem direct_coefficients_both_modes (policy : ResetPolicy) (c : Config)
    (hv : c.Valid) (coefficients : Coefficients)
    (hmode : c.folded = computeFolded c coefficients)
    (initialData : α) (data : Nat → α) (sync en : Nat → Bool)
    (t : Nat) (ht : c.latency ≤ t) :
    unpackWords c.width c.count
      (run policy c (resolveROM c coefficients) initialData data sync en t).coefficients.toNat =
    (List.range c.count).map (fun j =>
      quantize c.width
        (coefficients (columnIndex c j (phaseSpec policy c sync en (t - c.latency)))).1
        (coefficients (columnIndex c j (phaseSpec policy c sync en (t - c.latency)))).2) := by
  have hnb : ¬t < c.bram := by simp only [Config.latency] at ht; omega
  have hnl : ¬t < c.latency := by omega
  have heffF : effectiveAddress c (addressSpec policy c sync en false) t =
      phaseSpec policy c sync en (t - c.latency) := by
    simp [effectiveAddress, addressSpec, hnl]
  have heffB : effectiveAddress c (addressSpec policy c sync en true) t =
      c.depth - 1 - phaseSpec policy c sync en (t - c.latency) := by
    simp [effectiveAddress, addressSpec, hnl]
  rw [resolved_packed_values]
  cases hf : c.folded with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, hnb, heffF]
  | true =>
    have hfold : computeFolded c coefficients = true := by rw [← hmode, hf]
    have hrange : List.range c.count =
        List.range c.half ++ (List.range c.half).map (fun j => c.half + j) := by
      rw [Config.count, Nat.two_mul, List.range_add]
    simp only [↓reduceIte, hnb, heffF, heffB, hrange, List.map_append, List.map_map]
    congr 1
    apply List.map_congr_left
    intro j hj
    have hjlt : j < c.half := List.mem_range.mp hj
    have ha : phaseSpec policy c sync en (t - c.latency) < c.depth :=
      Nat.mod_lt _ c.depth_pos
    exact folded_quantize_eq_direct c coefficients hv.1 hv.2.2.1 hfold j _ hjlt ha

theorem bank_readonly_composition (c : Config) (rom : ROM c) (addr : Nat → Nat)
    (column bank t : Nat) :
    bankWord c rom addr column bank t =
      delay 0 c.bram (fun u => memoryRun (rom column) u
        (bank * bankSize + delay 0 c.fan (fun v => addr v % bankSize) u)) t := by
  simp [bankWord, readonly_memory]

/-! ## Concrete witnesses for aligned deep banking, asymmetric unfolding, and reset policies -/

def witnessConfig (addressBits laneBits tapPairsPred widthPred fan bram : Nat)
    (async area folded : Bool) : Config :=
  { pfbSize := addressBits + laneBits, nInputs := laneBits, taps := 2 * (tapPairsPred + 2)
    width := widthPred + 1, fan := fan, bram := bram, async := async, area := area
    maxFanout := 1, addLatency := 1, window := "userwindow"
    fwidthNumerator := 1, fwidthDenominator := 1, folded := folded }

theorem runtime_witness_valid (a l pairs w f b : Nat) (async area folded : Bool) :
    (witnessConfig a l pairs w f b async area folded).Valid := by
  simp [witnessConfig, Config.Valid, Nat.mul_add, Nat.add_mod]

def smallConfig : Config := witnessConfig 1 0 0 3 1 1 true true true
def smallUnfoldedConfig : Config := witnessConfig 1 0 0 3 1 1 true true false
def deepConfig : Config := witnessConfig 18 0 0 3 1 1 true true true

/-- CASPER-013 positive witness: at depth `2^18`, `fan = 1`, `bram = 1`, clock
131073 crosses the `2^17` bank boundary with exact aligned effective address
`131071` on Port A and `131072` on Port B (zero mixed-age skew). -/
theorem deep_bank_aligned :
    effectiveAddress deepConfig (fun t => t % deepConfig.depth) 131073 = 131071 ∧
    (131073 - deepConfig.latency) % deepConfig.depth = 131071 ∧
    effectiveAddress deepConfig (fun t => deepConfig.depth - 1 - t % deepConfig.depth) 131073 = 131072 ∧
    deepConfig.depth - 1 - (131073 - deepConfig.latency) % deepConfig.depth = 131072 := by
  decide

/-- CASPER-028 positive witness: an asymmetric `userwindow` (`coeff 4 = 1/2`,
all other samples `0`) yields `computeFolded = false`, selects the unfolded full
ROM, and outputs the exact direct coefficient `BitVec.ofNat 4 4` at slot 2
(index 4) rather than the mirrored index 3 value `0`. -/
theorem asymmetric_window_exact_unfolded :
    let coeffs : Coefficients := fun k => if k = 4 then (1, 2) else (0, 1)
    computeFolded smallUnfoldedConfig coeffs = false ∧
    unpackWords smallUnfoldedConfig.width smallUnfoldedConfig.count
      (run .resetFirst smallUnfoldedConfig (resolveROM smallUnfoldedConfig coeffs)
        (0 : Nat) (fun _ => 0) (fun _ => false) (fun _ => true) 2).coefficients.toNat =
      [BitVec.ofNat 4 0, BitVec.ofNat 4 0, BitVec.ofNat 4 4, BitVec.ofNat 4 0] :=
  ⟨rfl, rfl⟩

theorem reset_stall_policy_witness :
    resets .resetFirst smallConfig (fun _ => true) (fun _ => false) 0 = true ∧
    resets .enableFirst smallConfig (fun _ => true) (fun _ => false) 0 = false := by decide

theorem reset_stall_state_witness :
    counter .resetFirst smallConfig (fun t => t == 1) (fun t => t == 0) 2 = 0 ∧
    counter .enableFirst smallConfig (fun t => t == 1) (fun t => t == 0) 2 = 1 := by decide

end Casper.PfbFirCoeffGen
