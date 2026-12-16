import Std

/-!
Clocked register semantics for the pinned CORDIC family. The public pipeline is
an executable bank interpreter. Its independent specification is a family of
clock-indexed wire equations. Payload events carry ghost clock/lane identities;
coefficient origins are optional only because a reset-filled word has no input
origin. These tags are observations, not physical valid or sideband ports.

The generic one-clock stage-chain theorem separately justifies collapsing a
sequence of arithmetic processing elements after fill. It does not assert that
an installed proprietary block has the modeled initial register contents.
-/
namespace Casper.Blocks.FineDelayFstopProgCordic.Pipeline

abbrev Pipe (α : Type) (n : Nat) := Fin n → α

def pipeInit {α : Type} (n : Nat) (v : α) : Pipe α n := fun _ => v

def pipePush {α : Type} {n : Nat} (p : Pipe α n) (v : α) : Pipe α n :=
  fun i => if h : i.val = 0 then v else p ⟨i.val - 1, by omega⟩

def pipeOut {α : Type} {n : Nat} (p : Pipe α (n + 1)) : α :=
  p ⟨n, by omega⟩

def pipeRun {α : Type} (n : Nat) (initial : α) (x : Nat → α) : Nat → Pipe α n
  | 0 => pipeInit n initial
  | t + 1 => pipePush (pipeRun n initial x t) (x t)

/-- Independent index formula, including the declared initial contents. -/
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
    pipeOut (pipeRun (n + 1) initial x t) = delay (n + 1) initial x t :=
  pipeRun_cell (n + 1) initial x t ⟨n, by omega⟩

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

theorem delay_map_none {α β : Type} (f : α → β) (n : Nat)
    (x : Nat → Option α) (t : Nat) :
    (delay n none x t).map f = delay n none (fun k => (x k).map f) t := by
  unfold delay
  split <;> simp

/-- A physical register at each list position; the dependent state has exactly
one register per represented one-clock processing element. -/
def ChainState (α : Type) : List (α → α) → Type
  | [] => PUnit
  | _ :: rest => Option α × ChainState α rest

def chainInit {α : Type} : (fs : List (α → α)) → ChainState α fs
  | [] => PUnit.unit
  | _ :: rest => (none, chainInit rest)

def chainStep {α : Type} : (fs : List (α → α)) → ChainState α fs → Option α → ChainState α fs
  | [], _, _ => PUnit.unit
  | f :: rest, state, input => (input.map f, chainStep rest state.2 state.1)

def chainRun {α : Type} (fs : List (α → α)) (input : Nat → Option α) : Nat → ChainState α fs
  | 0 => chainInit fs
  | t + 1 => chainStep fs (chainRun fs input t) (input t)

def chainOutput {α : Type} : (fs : List (α → α)) → ChainState α fs → Option α → Option α
  | [], _, input => input
  | _ :: rest, state, _ => chainOutput rest state.2 state.1

/-- The independent numerical composition contains no register transition. -/
def foldStages {α : Type} : List (α → α) → α → α
  | [], a => a
  | f :: rest, a => foldStages rest (f a)

theorem foldStages_eq_foldl {α : Type} (fs : List (α → α)) (a : α) :
    foldStages fs a = fs.foldl (fun state f => f state) a := by
  induction fs generalizing a with
  | nil => rfl
  | cons f rest ih => simpa [foldStages] using ih (f a)

theorem foldStages_append {α : Type} (left right : List (α → α)) (a : α) :
    foldStages (left ++ right) a = foldStages right (foldStages left a) := by
  induction left generalizing a with
  | nil => rfl
  | cons f rest ih => simpa [foldStages] using ih (f a)

/-- Lift an arithmetic processing element while preserving its original-input
sideband. This is the carrier used for the quadrant sign and map decision. -/
def liftStage {Tag Value : Type} (f : Value → Value) : Tag × Value → Tag × Value :=
  fun x => (x.1, f x.2)

theorem foldStages_lift {Tag Value : Type} (fs : List (Value → Value))
    (tag : Tag) (value : Value) :
    foldStages (fs.map (@liftStage Tag Value)) (tag, value) =
      (tag, foldStages fs value) := by
  induction fs generalizing value with
  | nil => rfl
  | cons f rest ih => simpa [foldStages, liftStage] using ih (f value)

theorem chainRun_head {α : Type} (f : α → α) (rest : List (α → α))
    (input : Nat → Option α) (t : Nat) :
    (chainRun (f :: rest) input t).1 = delay 1 none (fun k => (input k).map f) t := by
  cases t with
  | zero => simp [chainRun, chainInit, delay]
  | succ t => simp [chainRun, chainStep, delay]

theorem chainRun_tail {α : Type} (f : α → α) (rest : List (α → α))
    (input : Nat → Option α) (t : Nat) :
    (chainRun (f :: rest) input t).2 =
      chainRun rest (delay 1 none (fun k => (input k).map f)) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [chainRun, chainStep, ih]
    rw [chainRun_head]

theorem chain_refines_fold_delay {α : Type} (fs : List (α → α))
    (input : Nat → Option α) (t : Nat) :
    chainOutput fs (chainRun fs input t) (input t) =
      delay fs.length none (fun k => (input k).map (foldStages fs)) t := by
  induction fs generalizing input with
  | nil => simp [chainOutput, foldStages, delay]
  | cons f rest ih =>
    simp only [chainOutput]
    rw [chainRun_tail, chainRun_head, ih]
    simp only [delay_map_none, Option.map_map, Function.comp_def, foldStages]
    rw [delay_add]
    simp [List.length_cons, Nat.add_comm]

theorem chain_after_fill {α : Type} (fs : List (α → α))
    (input : Nat → Option α) (t : Nat) :
    chainOutput fs (chainRun fs input (t + fs.length)) (input (t + fs.length)) =
      (input t).map (foldStages fs) := by
  rw [chain_refines_fold_delay, delay_after]

structure Stamp (α : Type) where
  clock : Option Nat
  value : α
  deriving DecidableEq, Repr

def Stamp.map {α β : Type} (f : α → β) (x : Stamp α) : Stamp β :=
  ⟨x.clock, f x.value⟩

structure Event (α : Type) where
  clock : Nat
  lane : Nat
  value : α
  deriving DecidableEq, Repr

structure Result (α : Type) where
  clock : Nat
  lane : Nat
  phaseClock : Option Nat
  value : α
  deriving DecidableEq, Repr

/-- Every arithmetic operation is instantiated by a concrete family function.
The generic theorem assumes no correctness property of any operation. -/
structure Ops (Phase Cordic Coeff Data Product : Type) where
  phaseInitial : Phase
  cordicInitial : Cordic
  coeffInitial : Coeff
  cordic : Phase → Cordic
  convert : Cordic → Coeff
  multiply : Data → Coeff → Product

structure State (Phase Cordic Coeff Data Product : Type) (stages : Nat) where
  phase : Pipe (Stamp Phase) 2
  cordic : Pipe (Stamp Cordic) (stages + 3)
  coeff : Pipe (Stamp Coeff) 1
  data : Pipe (Option (Event Data)) (stages + 13)
  product : Pipe (Option (Result Product)) 2

def initial {Phase Cordic Coeff Data Product : Type}
    (ops : Ops Phase Cordic Coeff Data Product) (stages : Nat) :
    State Phase Cordic Coeff Data Product stages :=
  ⟨pipeInit 2 ⟨none, ops.phaseInitial⟩,
    pipeInit (stages + 3) ⟨none, ops.cordicInitial⟩,
    pipeInit 1 ⟨none, ops.coeffInitial⟩, pipeInit (stages + 13) none, pipeInit 2 none⟩

def tagged {Data : Type} (clock lane : Nat) (x : Option Data) : Option (Event Data) :=
  x.map (fun value => ⟨clock, lane, value⟩)

def multiplyTagged {Phase Cordic Coeff Data Product : Type}
    (ops : Ops Phase Cordic Coeff Data Product) (coeff : Stamp Coeff)
    (x : Option (Event Data)) : Option (Result Product) :=
  x.map (fun e => ⟨e.clock, e.lane, coeff.clock, ops.multiply e.value coeff.value⟩)

def step {Phase Cordic Coeff Data Product : Type}
    (ops : Ops Phase Cordic Coeff Data Product) (stages : Nat)
    (s : State Phase Cordic Coeff Data Product stages)
    (clock lane : Nat) (phase : Phase) (x : Option Data) :
    State Phase Cordic Coeff Data Product stages :=
  { phase := pipePush s.phase ⟨some clock, phase⟩
    cordic := pipePush s.cordic ((pipeOut s.phase).map ops.cordic)
    coeff := pipePush s.coeff ((pipeOut s.cordic).map ops.convert)
    data := pipePush s.data (tagged clock lane x)
    product := pipePush s.product (multiplyTagged ops (pipeOut s.coeff) (pipeOut s.data)) }

def run {Phase Cordic Coeff Data Product : Type}
    (ops : Ops Phase Cordic Coeff Data Product) (stages lane : Nat)
    (phase : Nat → Phase) (x : Nat → Option Data) :
    Nat → State Phase Cordic Coeff Data Product stages
  | 0 => initial ops stages
  | t + 1 => step ops stages (run ops stages lane phase x t) t lane (phase t) (x t)

def output {Phase Cordic Coeff Data Product : Type} {stages : Nat}
    (s : State Phase Cordic Coeff Data Product stages) : Option (Result Product) :=
  pipeOut s.product

/-- Independent wire equations use closed delay indices, not `run` or `step`. -/
def phaseWire {Phase Cordic Coeff Data Product : Type}
    (ops : Ops Phase Cordic Coeff Data Product) (phase : Nat → Phase) : Nat → Stamp Phase :=
  delay 2 ⟨none, ops.phaseInitial⟩ (fun k => ⟨some k, phase k⟩)

def cordicWire {Phase Cordic Coeff Data Product : Type}
    (ops : Ops Phase Cordic Coeff Data Product) (stages : Nat) (phase : Nat → Phase) :
    Nat → Stamp Cordic :=
  delay (stages + 3) ⟨none, ops.cordicInitial⟩
    (fun k => (phaseWire ops phase k).map ops.cordic)

def coeffWire {Phase Cordic Coeff Data Product : Type}
    (ops : Ops Phase Cordic Coeff Data Product) (stages : Nat) (phase : Nat → Phase) :
    Nat → Stamp Coeff :=
  delay 1 ⟨none, ops.coeffInitial⟩
    (fun k => (cordicWire ops stages phase k).map ops.convert)

def dataWire {Data : Type} (stages lane : Nat) (x : Nat → Option Data) : Nat → Option (Event Data) :=
  delay (stages + 13) none (fun k => tagged k lane (x k))

def productWire {Phase Cordic Coeff Data Product : Type}
    (ops : Ops Phase Cordic Coeff Data Product) (stages lane : Nat)
    (phase : Nat → Phase) (x : Nat → Option Data) (t : Nat) : Option (Result Product) :=
  multiplyTagged ops (coeffWire ops stages phase t) (dataWire stages lane x t)

theorem run_phase {Phase Cordic Coeff Data Product : Type}
    (ops : Ops Phase Cordic Coeff Data Product) (stages lane t : Nat)
    (phase : Nat → Phase) (x : Nat → Option Data) :
    (run ops stages lane phase x t).phase =
      pipeRun 2 ⟨none, ops.phaseInitial⟩ (fun k => ⟨some k, phase k⟩) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [run, step, pipeRun, ih]

theorem run_cordic {Phase Cordic Coeff Data Product : Type}
    (ops : Ops Phase Cordic Coeff Data Product) (stages lane t : Nat)
    (phase : Nat → Phase) (x : Nat → Option Data) :
    (run ops stages lane phase x t).cordic =
      pipeRun (stages + 3) ⟨none, ops.cordicInitial⟩
        (fun k => (phaseWire ops phase k).map ops.cordic) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [run, step, pipeRun, ih]
    rw [run_phase, pipeRun_out]
    rfl

theorem run_coeff {Phase Cordic Coeff Data Product : Type}
    (ops : Ops Phase Cordic Coeff Data Product) (stages lane t : Nat)
    (phase : Nat → Phase) (x : Nat → Option Data) :
    (run ops stages lane phase x t).coeff =
      pipeRun 1 ⟨none, ops.coeffInitial⟩
        (fun k => (cordicWire ops stages phase k).map ops.convert) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [run, step, pipeRun, ih]
    rw [run_cordic, pipeRun_out]
    rfl

theorem run_data {Phase Cordic Coeff Data Product : Type}
    (ops : Ops Phase Cordic Coeff Data Product) (stages lane t : Nat)
    (phase : Nat → Phase) (x : Nat → Option Data) :
    (run ops stages lane phase x t).data = pipeRun (stages + 13) none (fun k => tagged k lane (x k)) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [run, step, pipeRun, ih]

theorem run_product {Phase Cordic Coeff Data Product : Type}
    (ops : Ops Phase Cordic Coeff Data Product) (stages lane t : Nat)
    (phase : Nat → Phase) (x : Nat → Option Data) :
    (run ops stages lane phase x t).product =
      pipeRun 2 none (productWire ops stages lane phase x) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [run, step, pipeRun, ih]
    rw [run_coeff, run_data, pipeRun_out, pipeRun_out]
    rfl

theorem pipeline_clock_contract {Phase Cordic Coeff Data Product : Type}
    (ops : Ops Phase Cordic Coeff Data Product) (stages lane t : Nat)
    (phase : Nat → Phase) (x : Nat → Option Data) :
    output (run ops stages lane phase x t) =
      delay 2 none (productWire ops stages lane phase x) t := by
  unfold output
  rw [run_product, pipeRun_out]

/-- All reset/fill behavior remains explicit. Payload availability depends only
on its stage-dependent path; a coefficient fill word has `phaseClock = none`. -/
def sampleSpec {Phase Cordic Coeff Data Product : Type}
    (ops : Ops Phase Cordic Coeff Data Product) (stages lane : Nat)
    (phase : Nat → Phase) (x : Nat → Option Data) (t : Nat) : Option (Result Product) :=
  if (stages + 15) ≤ t then
    (x (t - (stages + 15))).map (fun v =>
      ⟨t - (stages + 15), lane, (coeffWire ops stages phase (t - 2)).clock,
        ops.multiply v (coeffWire ops stages phase (t - 2)).value⟩)
  else none

theorem pipeline_full_contract {Phase Cordic Coeff Data Product : Type}
    (ops : Ops Phase Cordic Coeff Data Product) (stages lane t : Nat)
    (phase : Nat → Phase) (x : Nat → Option Data) :
    output (run ops stages lane phase x t) = sampleSpec ops stages lane phase x t := by
  rw [pipeline_clock_contract]
  by_cases ht : (stages + 15) ≤ t
  · have h2 : 2 ≤ t := by omega
    have hdata : (stages + 13) ≤ t - 2 := by omega
    have hi : t - 2 - (stages + 13) = t - (stages + 15) := by omega
    simp [delay, h2, productWire, dataWire, hdata, hi, sampleSpec, ht,
      multiplyTagged, tagged, Option.map_map, Function.comp_def]
  · by_cases h2 : 2 ≤ t
    · have hdata : ¬ (stages + 13) ≤ t - 2 := by omega
      simp [delay, h2, productWire, dataWire, hdata, sampleSpec, ht, multiplyTagged]
    · simp [delay, h2, sampleSpec, ht]

theorem coeffWire_after_fill {Phase Cordic Coeff Data Product : Type}
    (ops : Ops Phase Cordic Coeff Data Product) (stages t : Nat)
    (phase : Nat → Phase) (ht : stages + 6 ≤ t) :
    coeffWire ops stages phase t =
      ⟨some (t - (stages + 6)), ops.convert (ops.cordic (phase (t - (stages + 6))))⟩ := by
  have h1 : 1 ≤ t := by omega
  have hc : stages + 3 ≤ t - 1 := by omega
  have hp : 2 ≤ t - 1 - (stages + 3) := by omega
  have hi : t - 1 - (stages + 3) - 2 = t - (stages + 6) := by omega
  simp [coeffWire, cordicWire, phaseWire, delay, h1, hc, hp, hi, Stamp.map]

theorem coeffWire_clock {Phase Cordic Coeff Data Product : Type}
    (ops : Ops Phase Cordic Coeff Data Product) (stages t : Nat)
    (phase : Nat → Phase) :
    (coeffWire ops stages phase t).clock =
      if stages + 6 ≤ t then some (t - (stages + 6)) else none := by
  by_cases ht : stages + 6 ≤ t
  · rw [coeffWire_after_fill ops stages t phase ht]
    simp [ht]
  · have htotal : ¬ stages + 6 ≤ t := ht
    by_cases h1 : 1 ≤ t
    · by_cases hc : stages + 3 ≤ t - 1
      · have hp : ¬ 2 ≤ t - 1 - (stages + 3) := by omega
        simp [coeffWire, cordicWire, phaseWire, delay, h1, hc, hp, ht, Stamp.map]
      · simp [coeffWire, cordicWire, delay, h1, hc, ht, Stamp.map]
    · simp [coeffWire, delay, h1, ht]

theorem payload_and_phase_origins {Phase Cordic Coeff Data Product : Type}
    (ops : Ops Phase Cordic Coeff Data Product) (stages lane t : Nat)
    (phase : Nat → Phase) (x : Nat → Option Data)
    (hd : (stages + 15) ≤ t) (_hp : stages + 8 ≤ t) :
    output (run ops stages lane phase x t) =
      (x (t - (stages + 15))).map (fun v =>
        ⟨t - (stages + 15), lane, some (t - (stages + 8)),
          ops.multiply v (ops.convert (ops.cordic (phase (t - (stages + 8)))))⟩) := by
  rw [pipeline_full_contract]
  have hc : stages + 6 ≤ t - 2 := by omega
  have hi : t - 2 - (stages + 6) = t - (stages + 8) := by omega
  simp only [sampleSpec, hd, ↓reduceIte, coeffWire_after_fill ops stages (t - 2) phase hc, hi]

theorem startup {Phase Cordic Coeff Data Product : Type}
    (ops : Ops Phase Cordic Coeff Data Product) (stages lane t : Nat)
    (phase : Nat → Phase) (x : Nat → Option Data) (ht : t < (stages + 15)) :
    output (run ops stages lane phase x t) = none := by
  rw [pipeline_full_contract]
  simp [sampleSpec, show ¬ (stages + 15) ≤ t by omega]

theorem output_presence {Phase Cordic Coeff Data Product : Type}
    (ops : Ops Phase Cordic Coeff Data Product) (stages lane t : Nat)
    (phase : Nat → Phase) (x : Nat → Option Data) :
    (output (run ops stages lane phase x t)).isSome =
      (decide ((stages + 15) ≤ t) && (x (t - (stages + 15))).isSome) := by
  rw [pipeline_full_contract]
  by_cases ht : (stages + 15) ≤ t
  · simp [sampleSpec, ht]
  · simp [sampleSpec, ht]

theorem delivery {Phase Cordic Coeff Data Product : Type}
    (ops : Ops Phase Cordic Coeff Data Product) (stages lane k : Nat)
    (phase : Nat → Phase) (x : Nat → Option Data) (v : Data) (hx : x k = some v) :
    ∃ out, output (run ops stages lane phase x (k + (stages + 15))) = some out ∧
      out.clock = k ∧ out.lane = lane := by
  rw [pipeline_full_contract]
  simp [sampleSpec, hx]

theorem output_origin {Phase Cordic Coeff Data Product : Type}
    (ops : Ops Phase Cordic Coeff Data Product) (stages lane t : Nat)
    (phase : Nat → Phase) (x : Nat → Option Data) (out : Result Product)
    (ho : output (run ops stages lane phase x t) = some out) :
    out.clock + (stages + 15) = t ∧ out.lane = lane := by
  rw [pipeline_full_contract] at ho
  unfold sampleSpec at ho
  split at ho
  next ht =>
    cases hx : x (t - (stages + 15)) with
    | none => simp [hx] at ho
    | some v =>
      simp only [hx, Option.map_some, Option.some.injEq] at ho
      subst out
      constructor
      · change t - (stages + 15) + (stages + 15) = t
        omega
      · rfl
  next ht => simp at ho

theorem no_reordering {Phase Cordic Coeff Data Product : Type}
    (ops : Ops Phase Cordic Coeff Data Product) (stages lane t u : Nat)
    (phase : Nat → Phase) (x : Nat → Option Data) (a b : Result Product)
    (ha : output (run ops stages lane phase x t) = some a)
    (hb : output (run ops stages lane phase x u) = some b) (h : t < u) :
    a.clock < b.clock := by
  have ha' := output_origin ops stages lane t phase x a ha
  have hb' := output_origin ops stages lane u phase x b hb
  omega

theorem no_duplication {Phase Cordic Coeff Data Product : Type}
    (ops : Ops Phase Cordic Coeff Data Product) (stages lane t u : Nat)
    (phase : Nat → Phase) (x : Nat → Option Data) (a b : Result Product)
    (ha : output (run ops stages lane phase x t) = some a)
    (hb : output (run ops stages lane phase x u) = some b) (h : a.clock = b.clock) :
    t = u := by
  have ha' := output_origin ops stages lane t phase x a ha
  have hb' := output_origin ops stages lane u phase x b hb
  omega

theorem run_prefix {Phase Cordic Coeff Data Product : Type}
    (ops : Ops Phase Cordic Coeff Data Product) (stages lane t : Nat)
    (a b : Nat → Phase) (x y : Nat → Option Data)
    (hp : ∀ k, k < t → a k = b k) (hx : ∀ k, k < t → x k = y k) :
    run ops stages lane a x t = run ops stages lane b y t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hp' : ∀ k, k < t → a k = b k := fun k hk => hp k (by omega)
    have hx' : ∀ k, k < t → x k = y k := fun k hk => hx k (by omega)
    simp only [run, ih hp' hx', hp t (by omega), hx t (by omega)]

theorem unbounded_productive_witness {Phase Cordic Coeff Data Product : Type}
    (ops : Ops Phase Cordic Coeff Data Product) (stages lane k : Nat)
    (phaseValue : Phase) (dataValue : Data) :
    ∃ out, output (run ops stages lane (fun _ => phaseValue) (fun _ => some dataValue)
      (max (stages + 15) (stages + 8) + k)) = some out ∧
      out.clock = max (stages + 15) (stages + 8) + k - (stages + 15) ∧ out.lane = lane ∧
      out.phaseClock = some (max (stages + 15) (stages + 8) + k - (stages + 8)) := by
  have hd : (stages + 15) ≤ max (stages + 15) (stages + 8) + k := by omega
  have hp : stages + 8 ≤ max (stages + 15) (stages + 8) + k := by omega
  rw [payload_and_phase_origins ops stages lane _ _ _ hd hp]
  simp

theorem latency_discriminators (s : Nat) :
    s + 13 + 2 = s + 15 ∧ (s + 15) - (s + 8) = 7 ∧
    (s + 15 = 24 ↔ s = 9) := by omega

end Casper.Blocks.FineDelayFstopProgCordic.Pipeline
