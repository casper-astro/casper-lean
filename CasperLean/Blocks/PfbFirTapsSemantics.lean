import CasperLean.Blocks.PfbFirTapsSource
import CasperLean.Fixed.SyncDelayEn.Timing

/-!
Clock-indexed interpretation of `pfb_fir_taps` (`pfb_fir_taps_init.m`).

All three history storage modes from `pfb_fir_taps_init.m` are modeled directly:
- `Storage.bypass` (`n_taps = 1`): current sample only;
- `Storage.registers` (`phase_registers` + `history_align`): per-phase register bank;
- `Storage.ram` (`tap_delays` + `collision_data` + `history_mux` ages `D..1`):
  bank-aligned dual-port RAM parameterized by an arbitrary cross-port collision oracle.

Every storage mode is proved to produce the exact same ideal phase-indexed tap
ancestry `referenceFrame` with zero commit lag (resolving CASPER-066) and aligned
bank selection (resolving CASPER-013), independent of the RAM collision oracle.
For `n_taps > 1`, raw `sync/1` drives both `sync_delay_en` (SID 238) and the
polyphase counter `phaseExec` unqualified, keeping `sync_out` (`accepted_sync =
AND(sync_delay/1, en/1)`) 100% phase-locked even across idle-cycle `sync` (`sync=1, en=0`)
and arbitrary `en=0` stalls.
-/
namespace Casper.PfbFirTaps

structure Input where
  din : Nat
  coeffs : Nat
  sync : Bool
  en : Bool
  deriving DecidableEq, Repr

abbrev History := Nat → Input

def enabled (c : Resolved) (x : History) (t : Nat) : Bool :=
  if c.asyncMode then (x t).en else true

/-- The source counter's current output, before reset/increment at this clock. -/
def phaseExec (c : Resolved) (x : History) : Nat → Nat
  | 0 => 0
  | t + 1 => if (x t).sync then 0 else
      if enabled c x t then (phaseExec c x t + 1) % depth c else phaseExec c x t

/-- Unbounded input-side counting between resets, independently of the finite counter. -/
def phaseCount (c : Resolved) (x : History) : Nat → Nat
  | 0 => 0
  | t + 1 => if (x t).sync then 0 else
      phaseCount c x t + (if enabled c x t then 1 else 0)

def phaseSpec (c : Resolved) (x : History) (t : Nat) : Nat :=
  phaseCount c x t % depth c

theorem phase_correct (c : Resolved) (x : History) (t : Nat) :
    phaseExec c x t = phaseSpec c x t := by
  induction t with
  | zero => simp [phaseExec, phaseSpec, phaseCount]
  | succ t ih =>
      simp only [phaseExec, phaseSpec, phaseCount]
      cases hs : (x t).sync <;> cases he : enabled c x t <;>
        simp [ih, phaseSpec, Nat.add_mod]

theorem phase_reset_priority (c : Resolved) (x : History) (t : Nat)
    (h : (x t).sync = true) : phaseExec c x (t + 1) = 0 := by
  simp [phaseExec, h]

theorem phase_stall (c : Resolved) (x : History) (t : Nat)
    (hs : (x t).sync = false) (he : enabled c x t = false) :
    phaseExec c x (t + 1) = phaseExec c x t := by
  simp [phaseExec, hs, he]

theorem phase_fits (c : Resolved) (x : History) (t : Nat) :
    phaseExec c x t < depth c := by
  rw [phase_correct]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- Repaired CASPER-013 bank selection: `bus_dual_port_ram` delays port A's bank
selector by `addra_register * fan_latency + bram_latency = readLatency`, aligning
high bank bits with low row bits at every address width. -/
def readAddressExec (c : Resolved) (x : History) (t : Nat) : Nat :=
  selectedReadAddress c (phaseExec c x) t

def readAddressSpec (c : Resolved) (x : History) (t : Nat) : Nat :=
  selectedReadAddress c (phaseSpec c x) t

theorem readAddress_correct (c : Resolved) (x : History) (t : Nat) :
    readAddressExec c x t = readAddressSpec c x t := by
  simp [readAddressExec, readAddressSpec, bank_selection_aligned, phase_correct]

theorem readAddress_eq_phase (c : Resolved) (x : History) (t : Nat) :
    readAddressExec c x t = phaseExec c x t ∧ readAddressSpec c x t = phaseSpec c x t :=
  ⟨bank_selection_aligned c (phaseExec c x) t, bank_selection_aligned c (phaseSpec c x) t⟩

structure Sample where
  origin : Option Nat
  bits : Nat
  deriving DecidableEq, Repr

def zeroSample : Sample := ⟨none, 0⟩

def inputSample (c : Resolved) (x : History) (t : Nat) : Sample :=
  ⟨some t, (x t).din % 2 ^ (components c * c.dataWidth)⟩

/-- Latest enabled event strictly below `cutoff` at the specified input phase. -/
def lastEvent (c : Resolved) (x : History) : Nat → Nat → Option Nat
  | 0, _ => none
  | n + 1, a => if enabled c x n && decide (phaseSpec c x n = a)
      then some n else lastEvent c x n a

theorem lastEvent_bound (c : Resolved) (x : History) (n a j : Nat)
    (h : lastEvent c x n a = some j) : j < n := by
  induction n with
  | zero => simp [lastEvent] at h
  | succ n ih =>
      simp only [lastEvent] at h
      split at h
      · cases h; omega
      · have := ih h; omega

theorem lastEvent_enabled (c : Resolved) (x : History) (n a j : Nat)
    (h : lastEvent c x n a = some j) :
    enabled c x j = true ∧ phaseSpec c x j = a := by
  induction n with
  | zero => simp [lastEvent] at h
  | succ n ih =>
      simp only [lastEvent] at h
      split at h
      · rename_i hc
        cases h
        simpa using hc
      · exact ih h

theorem lastEvent_latest (c : Resolved) (x : History) (n a j : Nat)
    (h : lastEvent c x n a = some j) :
    ∀ k, j < k → k < n → enabled c x k = true → phaseSpec c x k ≠ a := by
  induction n with
  | zero => simp [lastEvent] at h
  | succ n ih =>
      simp only [lastEvent] at h
      split at h
      · cases h; intro k hj hk; omega
      · rename_i hc
        intro k hj hk he
        by_cases hkn : k = n
        · subst k
          simpa [he] using hc
        · exact ih h k hj (by omega) he

/-- Repaired CASPER-066 & CASPER-013 ideal predecessor: the immediately preceding
enabled event at the exact phase `phaseSpec c x t`, with zero commit lag. -/
def predecessor (c : Resolved) (x : History) (t : Nat) : Option Nat :=
  lastEvent c x t (phaseSpec c x t)

theorem predecessor_strict (c : Resolved) (x : History) (t j : Nat)
    (h : predecessor c x t = some j) : j < t :=
  lastEvent_bound c x t (phaseSpec c x t) j h

/-- Independent finite tap ancestry. None denotes zero-initialized history. -/
def sampleChain (c : Resolved) (x : History) : Nat → Option Nat → List Sample
  | 0, _ => []
  | n + 1, none => zeroSample :: sampleChain c x n none
  | n + 1, some t => inputSample c x t :: sampleChain c x n (predecessor c x t)

theorem sampleChain_length (c : Resolved) (x : History) (n : Nat) (o : Option Nat) :
    (sampleChain c x n o).length = n := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih => cases o <;> simp [sampleChain, ih]

theorem sampleChain_take (c : Resolved) (x : History) (n k : Nat) (o : Option Nat) :
    (sampleChain c x n o).take k = sampleChain c x (min k n) o := by
  induction n generalizing k o with
  | zero => simp [sampleChain]
  | succ n ih =>
      cases k with
      | zero => simp [sampleChain]
      | succ k =>
          have hm : min (k + 1) (n + 1) = min k n + 1 := by omega
          cases o <;> simp [sampleChain, ih, hm]

theorem sampleChain_none (c : Resolved) (x : History) (n : Nat) :
    sampleChain c x n none = List.replicate n zeroSample := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sampleChain, ih, List.replicate_succ]

theorem sampleChain_bits_fit (c : Resolved) (x : History) (n : Nat) (o : Option Nat) :
    ∀ sample ∈ sampleChain c x n o, sample.bits < 2 ^ dataBusWidth c := by
  induction n generalizing o with
  | zero => simp [sampleChain]
  | succ n ih =>
      cases o with
      | none =>
          intro sample hm
          simp only [sampleChain, List.mem_cons] at hm
          rcases hm with rfl | hm
          · exact Nat.two_pow_pos _
          · exact ih none sample hm
      | some t =>
          intro sample hm
          simp only [sampleChain, List.mem_cons] at hm
          rcases hm with rfl | hm
          · exact Nat.mod_lt _ (Nat.two_pow_pos _)
          · exact ih _ sample hm

def referenceFrame (c : Resolved) (x : History) (t : Nat) : List Sample :=
  sampleChain c x c.taps (some t)

/-- Committed RAM contents at physical read clock `t + fan`, reflecting events `j < t - D`. -/
def referenceMemory (c : Resolved) (x : History) (t a : Nat) : List Sample :=
  sampleChain c x (c.taps - 1) (lastEvent c x (t - readLatency c) a)

/-- Logical per-phase history before input clock `t`, reflecting all events `j < t`. -/
def logicalHistory (c : Resolved) (x : History) (t a : Nat) : List Sample :=
  sampleChain c x (c.taps - 1) (lastEvent c x t a)

theorem referenceFrame_cons (c : Resolved) (x : History) (t : Nat)
    (ht : 0 < c.taps) :
    referenceFrame c x t = inputSample c x t :: logicalHistory c x t (phaseSpec c x t) := by
  unfold referenceFrame logicalHistory
  rw [show c.taps = (c.taps - 1) + 1 by omega]
  rfl

theorem logicalHistory_succ (c : Resolved) (x : History) (t a : Nat) :
    logicalHistory c x (t + 1) a =
      if enabled c x t = true ∧ a = phaseSpec c x t then
        (inputSample c x t :: logicalHistory c x t a).take (c.taps - 1)
      else logicalHistory c x t a := by
  unfold logicalHistory
  simp only [lastEvent]
  by_cases he : enabled c x t = true
  · by_cases ha : a = phaseSpec c x t
    · subst ha
      simp only [he, decide_true, Bool.and_self, ↓reduceIte, and_self]
      cases ht : c.taps - 1 with
      | zero => simp [sampleChain]
      | succ m =>
          simp only [sampleChain, predecessor, List.take_succ_cons]
          rw [sampleChain_take, Nat.min_eq_left (Nat.le_succ m)]
    · simp [he, ha, Ne.symm ha]
  · simp [he]

/-!
## Storage mode 1: `phase_registers` (`Storage.registers`)
-/

def regInitial (c : Resolved) : Nat → List Sample :=
  fun _ => List.replicate (c.taps - 1) zeroSample

def regStep (c : Resolved) (x : History) (t : Nat) (reg : Nat → List Sample) :
    Nat → List Sample :=
  fun a =>
    if enabled c x t = true ∧ a = phaseExec c x t then
      (inputSample c x t :: reg a).take (c.taps - 1)
    else reg a

def regRun (c : Resolved) (x : History) : Nat → Nat → List Sample
  | 0 => regInitial c
  | t + 1 => regStep c x t (regRun c x t)

def regFrame (c : Resolved) (x : History) (t : Nat) : List Sample :=
  inputSample c x t :: regRun c x t (phaseExec c x t)

theorem regRun_correct (c : Resolved) (x : History) (t a : Nat) :
    regRun c x t a = logicalHistory c x t a := by
  induction t generalizing a with
  | zero => simp [regRun, regInitial, logicalHistory, lastEvent, sampleChain_none]
  | succ t ih =>
      rw [regRun, regStep, logicalHistory_succ, phase_correct, ih]

theorem regFrame_correct (c : Resolved) (x : History) (t : Nat) (ht : 0 < c.taps) :
    regFrame c x t = referenceFrame c x t := by
  rw [referenceFrame_cons c x t ht, regFrame, regRun_correct, phase_correct]

/-!
## Storage mode 2: Banked dual-port RAM + `collision_data` + `history_mux` forwarding (`Storage.ram`)
-/

/-- Arbitrary cross-port RAM collision oracle: returns an unconstrained word
whenever port A reads the same address that port B is simultaneously writing. -/
abbrev CollisionOracle := Nat → Nat → List Sample

structure Machine where
  memory : Nat → List Sample
  frames : List (List Sample)

def initialMachine (c : Resolved) : Machine :=
  ⟨fun _ => List.replicate (c.taps - 1) zeroSample, []⟩

/-- Port-A RAM read at physical clock `t + fan`, observing `collision t a` on
a simultaneous port-B write at `t - D`, and `s.memory a` otherwise. -/
def ramRead (c : Resolved) (x : History) (collision : CollisionOracle)
    (t : Nat) (s : Machine) : List Sample :=
  let a := phaseExec c x t
  let d := readLatency c
  if d ≤ t ∧ enabled c x (t - d) = true ∧ phaseExec c x (t - d) = a then
    collision t a
  else
    s.memory a

/-- `age = history_latency` forwarding mux (`collision_data`, `pfb_fir_taps_init.m:352-353`):
replaces a colliding RAM read with the complete history written by event `t - D`. -/
def collisionStep (c : Resolved) (x : History) (t : Nat) (s : Machine)
    (rawRam : List Sample) : List Sample :=
  let d := readLatency c
  if d ≤ t ∧ enabled c x (t - d) = true ∧ phaseExec c x (t - d) = phaseExec c x t then
    (s.frames[d - 1]?).getD (List.replicate (c.taps - 1) zeroSample)
  else
    rawRam

/-- `age = history_latency - 1` down to `1` forwarding muxes (`pfb_fir_taps_init.m:354-360`):
prepends every younger in-flight accepted sample at the same phase in chronological order. -/
def forwardYounger (c : Resolved) (x : History) (t : Nat) :
    Nat → List Sample → List Sample
  | 0, hist => hist
  | k + 1, hist =>
      let age := k + 1
      let next :=
        if age ≤ t ∧ enabled c x (t - age) = true ∧ phaseExec c x (t - age) = phaseExec c x t then
          (inputSample c x (t - age) :: hist).take (c.taps - 1)
        else hist
      forwardYounger c x t k next

def readFrameWithOracle (c : Resolved) (x : History) (collision : CollisionOracle)
    (t : Nat) (s : Machine) : List Sample :=
  let raw := ramRead c x collision t s
  let afterColl := collisionStep c x t s raw
  let forwarded := forwardYounger c x t (readLatency c - 1) afterColl
  inputSample c x t :: forwarded

def readFrame (c : Resolved) (x : History) (t : Nat) (s : Machine) : List Sample :=
  readFrameWithOracle c x (fun _ _ => []) t s

def dueFrame (c : Resolved) (_t : Nat) (frame : List Sample) (s : Machine) :
    Option (List Sample) :=
  if readLatency c = 0 then some (frame.take (c.taps - 1)) else s.frames[readLatency c - 1]?

def writeMemory (c : Resolved) (x : History) (t : Nat) (frame : List Sample)
    (s : Machine) : Nat → List Sample :=
  if readLatency c ≤ t ∧ enabled c x (t - readLatency c) = true then
    match dueFrame c t frame s with
    | none => s.memory
    | some stored => fun a => if a = phaseExec c x (t - readLatency c)
        then stored else s.memory a
  else s.memory

def stepWithOracle (c : Resolved) (x : History) (collision : CollisionOracle)
    (t : Nat) (s : Machine) : Machine :=
  let frame := readFrameWithOracle c x collision t s
  ⟨writeMemory c x t frame s, frame.take (c.taps - 1) :: s.frames⟩

def step (c : Resolved) (x : History) (t : Nat) (s : Machine) : Machine :=
  stepWithOracle c x (fun _ _ => []) t s

def runWithOracle (c : Resolved) (x : History) (collision : CollisionOracle) : Nat → Machine
  | 0 => initialMachine c
  | t + 1 => stepWithOracle c x collision t (runWithOracle c x collision t)

/-- State before input clock t, equivalently before physical RAM clock t + fan. -/
def run (c : Resolved) (x : History) : Nat → Machine :=
  runWithOracle c x (fun _ _ => [])

def MachineInvariant (c : Resolved) (x : History) (t : Nat) (s : Machine) : Prop :=
  (∀ a, s.memory a = referenceMemory c x t a) ∧
  s.frames.length = t ∧
  (∀ k, k < t → s.frames[t - 1 - k]? = some ((referenceFrame c x k).take (c.taps - 1)))

theorem referenceMemory_initial (c : Resolved) (x : History) (a : Nat) :
    referenceMemory c x 0 a = List.replicate (c.taps - 1) zeroSample := by
  simp [referenceMemory, lastEvent, sampleChain_none]

theorem referenceMemory_succ (c : Resolved) (x : History) (t a : Nat) :
    referenceMemory c x (t + 1) a =
      if readLatency c ≤ t ∧ enabled c x (t - readLatency c) = true ∧
          a = phaseSpec c x (t - readLatency c)
      then (referenceFrame c x (t - readLatency c)).take (c.taps - 1)
      else referenceMemory c x t a := by
  by_cases hd : readLatency c ≤ t
  · have hstep : t + 1 - readLatency c = (t - readLatency c) + 1 := by omega
    simp only [referenceMemory, hstep, lastEvent]
    by_cases he : enabled c x (t - readLatency c) = true
    · by_cases ha : a = phaseSpec c x (t - readLatency c)
      · simp [hd, he, ha, referenceFrame, sampleChain_take, Nat.min_eq_left (Nat.sub_le _ _)]
      · simp [hd, he, ha, Ne.symm ha]
    · simp [hd, he]
  · have h0 : t - readLatency c = 0 := by omega
    have h1 : t + 1 - readLatency c = 0 := by omega
    simp [referenceMemory, hd, h0, h1]

theorem forwardYounger_correct (c : Resolved) (x : History) (t rem : Nat) (hist : List Sample)
    (hh : hist = logicalHistory c x (t - rem) (phaseSpec c x t)) :
    forwardYounger c x t rem hist = logicalHistory c x t (phaseSpec c x t) := by
  induction rem generalizing hist with
  | zero => simpa [forwardYounger] using hh
  | succ k ih =>
      unfold forwardYounger
      apply ih
      by_cases hk : k + 1 ≤ t
      · have hstep : t - k = (t - (k + 1)) + 1 := by omega
        rw [hstep, logicalHistory_succ, hh]
        by_cases he : enabled c x (t - (k + 1)) = true
        · by_cases hp : phaseSpec c x (t - (k + 1)) = phaseSpec c x t
          · simp [hk, he, hp, phase_correct]
          · simp [hk, he, hp, Ne.symm hp, phase_correct]
        · simp [hk, he]
      · have h0 : t - (k + 1) = 0 := by omega
        have h1 : t - k = 0 := by omega
        simp [hk, hh, h0, h1]

theorem collisionStep_correct (c : Resolved) (x : History) (collision : CollisionOracle)
    (t : Nat) (s : Machine) (hd : 0 < readLatency c) (h : MachineInvariant c x t s) :
    collisionStep c x t s (ramRead c x collision t s) =
      logicalHistory c x (t - (readLatency c - 1)) (phaseSpec c x t) := by
  unfold collisionStep ramRead
  by_cases hle : readLatency c ≤ t
  · have hstep : t - (readLatency c - 1) = (t - readLatency c) + 1 := by omega
    have hk : t - readLatency c < t := by omega
    have hi : t - 1 - (t - readLatency c) = readLatency c - 1 := by omega
    have hframe := h.2.2 (t - readLatency c) hk
    rw [hi] at hframe
    by_cases hc : enabled c x (t - readLatency c) = true ∧
        phaseExec c x (t - readLatency c) = phaseExec c x t
    · simp only [hle, hc, and_self, ↓reduceIte, hframe, Option.getD_some]
      have hps : phaseSpec c x (t - readLatency c) = phaseSpec c x t := by
        simpa [phase_correct] using hc.2
      rw [hstep, logicalHistory_succ, hps]
      simp only [hc.1, and_self, ↓reduceIte]
      have hrf : (referenceFrame c x (t - readLatency c)).take (c.taps - 1) =
          (inputSample c x (t - readLatency c) ::
            logicalHistory c x (t - readLatency c) (phaseSpec c x (t - readLatency c))).take (c.taps - 1) := by
        cases ht : c.taps with
        | zero => simp [ht, referenceFrame]
        | succ m =>
            simp only [ht, referenceFrame, logicalHistory, sampleChain, predecessor,
              Nat.add_sub_cancel]
      rw [hrf, hps]
    · have hnc1 : ¬ (enabled c x (t - readLatency c) = true ∧
          phaseSpec c x (t - readLatency c) = phaseSpec c x t) := by
        intro ⟨he, hp⟩
        exact hc ⟨he, by rw [phase_correct, phase_correct, hp]⟩
      have hnc2 : ¬ (enabled c x (t - readLatency c) = true ∧
          phaseSpec c x t = phaseSpec c x (t - readLatency c)) := by
        intro ⟨he, hp⟩
        exact hnc1 ⟨he, hp.symm⟩
      simp only [hle, true_and, phase_correct, hnc1, ↓reduceIte, h.1]
      rw [hstep, logicalHistory_succ]
      simp only [hnc2, ↓reduceIte]
      rfl
  · have h0 : t - readLatency c = 0 := by omega
    have h1 : t - (readLatency c - 1) = 0 := by omega
    simp [hle, h.1, referenceMemory, logicalHistory, h0, h1, phase_correct]

theorem readFrameWithOracle_correct (c : Resolved) (x : History) (collision : CollisionOracle)
    (t : Nat) (s : Machine) (ht : 0 < c.taps) (hd : 0 < readLatency c)
    (h : MachineInvariant c x t s) :
    readFrameWithOracle c x collision t s = referenceFrame c x t := by
  rw [referenceFrame_cons c x t ht, readFrameWithOracle]
  congr 1
  exact forwardYounger_correct c x t (readLatency c - 1) _
    (collisionStep_correct c x collision t s hd h)

theorem dueFrame_correct (c : Resolved) (x : History) (t : Nat) (frame : List Sample) (s : Machine)
    (h : MachineInvariant c x t s) (hd : 0 < readLatency c) (hle : readLatency c ≤ t) :
    dueFrame c t frame s = some ((referenceFrame c x (t - readLatency c)).take (c.taps - 1)) := by
  have hz : readLatency c ≠ 0 := by omega
  have hk : t - readLatency c < t := by omega
  have hi : t - 1 - (t - readLatency c) = readLatency c - 1 := by omega
  simpa [dueFrame, hz, hi] using h.2.2 (t - readLatency c) hk

theorem stepWithOracle_invariant (c : Resolved) (x : History) (collision : CollisionOracle)
    (t : Nat) (s : Machine) (ht : 0 < c.taps) (hd : 0 < readLatency c)
    (h : MachineInvariant c x t s) :
    MachineInvariant c x (t + 1) (stepWithOracle c x collision t s) := by
  have hf := readFrameWithOracle_correct c x collision t s ht hd h
  refine ⟨?_, ?_, ?_⟩
  · intro a
    rw [referenceMemory_succ]
    change writeMemory c x t (readFrameWithOracle c x collision t s) s a = _
    by_cases hle : readLatency c ≤ t
    · have hm := dueFrame_correct c x t (readFrameWithOracle c x collision t s) s h hd hle
      by_cases he : enabled c x (t - readLatency c) = true
      · simp [writeMemory, hle, he, hm, phase_correct, h.1]
      · simp [writeMemory, hle, he, h.1]
    · simp [writeMemory, hle, h.1]
  · simpa [stepWithOracle] using congrArg Nat.succ h.2.1
  · intro k hk
    by_cases hkt : k = t
    · subst k
      simp [stepWithOracle, hf]
    · have hlt : k < t := by omega
      have hi : t - k = (t - 1 - k) + 1 := by omega
      change ((readFrameWithOracle c x collision t s).take (c.taps - 1) :: s.frames)[t - k]? = _
      rw [hi]
      simpa using h.2.2 k hlt

theorem runWithOracle_invariant (c : Resolved) (x : History) (collision : CollisionOracle)
    (t : Nat) (ht : 0 < c.taps) (hd : 0 < readLatency c) :
    MachineInvariant c x t (runWithOracle c x collision t) := by
  induction t with
  | zero =>
      refine ⟨?_, rfl, ?_⟩
      · intro a; exact (referenceMemory_initial c x a).symm
      · intro k hk; omega
  | succ t ih => exact stepWithOracle_invariant c x collision t _ ht hd ih

theorem run_invariant (c : Resolved) (x : History) (t : Nat)
    (ht : 0 < c.taps) (hd : 0 < readLatency c) :
    MachineInvariant c x t (run c x t) :=
  runWithOracle_invariant c x (fun _ _ => []) t ht hd

/-!
## Unified frame execution across all three storage modes
-/

def executeFrameWithOracle (c : Resolved) (x : History) (collision : CollisionOracle)
    (t : Nat) : List Sample :=
  match historyStorage c with
  | .bypass => [inputSample c x t]
  | .registers => regFrame c x t
  | .ram => readFrameWithOracle c x collision t (runWithOracle c x collision t)

def executeFrame (c : Resolved) (x : History) (t : Nat) : List Sample :=
  executeFrameWithOracle c x (fun _ _ => []) t

theorem executeFrameWithOracle_correct (c : Resolved) (x : History)
    (collision : CollisionOracle) (t : Nat) (ht : 0 < c.taps) :
    executeFrameWithOracle c x collision t = referenceFrame c x t := by
  unfold executeFrameWithOracle
  cases hs : historyStorage c with
  | bypass =>
      unfold historyStorage storage at hs
      have ht1 : c.taps = 1 := by
        split at hs
        · omega
        · split at hs <;> cases hs
      simp [referenceFrame, sampleChain, ht1]
  | registers =>
      exact regFrame_correct c x t ht
  | ram =>
      unfold historyStorage storage at hs
      have hd : 0 < readLatency c := by
        split at hs
        · cases hs
        · split at hs
          · cases hs
          · rename_i hnot
            omega
      exact readFrameWithOracle_correct c x collision t _ ht hd
        (runWithOracle_invariant c x collision t ht hd)

theorem executeFrame_correct (c : Resolved) (x : History) (t : Nat)
    (ht : 0 < c.taps) : executeFrame c x t = referenceFrame c x t :=
  executeFrameWithOracle_correct c x (fun _ _ => []) t ht

/-- Cross-port RAM collision policy invariance: arbitrary collision outputs
never affect the forwarded frame at any clock (CASPER-066). -/
theorem ram_collision_oracle_invariant (c : Resolved) (x : History)
    (o1 o2 : CollisionOracle) (t : Nat) (ht : 0 < c.taps) :
    executeFrameWithOracle c x o1 t = executeFrameWithOracle c x o2 t := by
  rw [executeFrameWithOracle_correct c x o1 t ht, executeFrameWithOracle_correct c x o2 t ht]

theorem executeFrame_shape (c : Resolved) (x : History) (t : Nat)
    (ht : 0 < c.taps) : (executeFrame c x t).length = c.taps := by
  rw [executeFrame_correct c x t ht]
  exact sampleChain_length c x c.taps (some t)

theorem memory_shape (c : Resolved) (x : History) (t a : Nat)
    (ht : 0 < c.taps) (hd : 0 < readLatency c) :
    ((run c x t).memory a).length = c.taps - 1 := by
  rw [(run_invariant c x t ht hd).1]
  exact sampleChain_length c x _ _

/-!
## Pipeline registers and repaired async sync latch (`sync_load` / `sync_due` / `sync_pending` / `accepted_sync`)
-/

/-- A source Delay is a free-running bank, with unobserved fill samples. -/
def registers (x : Nat → Option α) : Nat → Nat → Option α
  | 0, t => x t
  | _ + 1, 0 => none
  | d + 1, t + 1 => registers x d t

theorem registers_clock (x : Nat → Option α) (d t : Nat) :
    registers x d t = if d ≤ t then x (t - d) else none := by
  induction d generalizing t with
  | zero => simp [registers]
  | succ d ih => cases t <;> simp [registers, ih, Nat.succ_le_succ_iff]

theorem registers_compose (x : Nat → Option α) (a b t : Nat) :
    registers (registers x a) b t = registers x (a + b) t := by
  simp only [registers_clock]
  by_cases hb : b ≤ t
  · by_cases ha : a ≤ t - b
    · simp [hb, ha, show a + b ≤ t by omega, Nat.sub_sub, Nat.add_comm]
    · simp [hb, ha, show ¬a + b ≤ t by omega]
  · simp [hb, show ¬a + b ≤ t by omega]

def serviceCount (c : Resolved) (x : History) : Nat → Nat
  | 0 => 0
  | t + 1 => serviceCount c x t + (if enabled c x t then 1 else 0)

theorem serviceCount_mono (c : Resolved) (x : History) {a b : Nat} (h : a ≤ b) :
    serviceCount c x a ≤ serviceCount c x b := by
  induction b with
  | zero =>
      have ha : a = 0 := by omega
      subst a
      exact Nat.le_refl _
  | succ b ih =>
      by_cases hab : a ≤ b
      · have hb := ih hab
        simp only [serviceCount]
        omega
      · have : a = b + 1 := by omega
        subst a; exact Nat.le_refl _

/-- Raw `sync/1` load input driving `sync_delay` / `sync_delay_en` (SID 238)
and `counter` identically (`pfb_fir_taps_init.m:242, 261`), even when `en = false`. -/
def acceptedSyncIn (_c : Resolved) (x : History) (t : Nat) : Bool :=
  (x t).sync

def lastAcceptedSync (c : Resolved) (x : History) : Nat → Option Nat
  | 0 => none
  | t + 1 => if acceptedSyncIn c x t then some t else lastAcceptedSync c x t

theorem lastAcceptedSync_bound (c : Resolved) (x : History) (t u : Nat)
    (h : lastAcceptedSync c x t = some u) : u < t := by
  induction t with
  | zero => simp [lastAcceptedSync] at h
  | succ t ih =>
      simp only [lastAcceptedSync] at h
      split at h
      · cases h; omega
      · have := ih h; omega

def syncCounter (c : Resolved) (x : History) : Nat → Nat
  | 0 => 0
  | t + 1 => if (x t).sync then syncLength c else
      if enabled c x t then syncCounter c x t - 1 else syncCounter c x t

def syncCounterSpec (c : Resolved) (x : History) (t : Nat) : Nat :=
  match lastAcceptedSync c x t with
  | none => 0
  | some u => syncLength c - (serviceCount c x t - serviceCount c x (u + 1))

theorem syncCounter_fits (c : Resolved) (x : History) (t : Nat) :
    syncCounter c x t ≤ syncLength c := by
  induction t with
  | zero => simp [syncCounter]
  | succ t ih =>
      simp only [syncCounter]
      split
      · exact Nat.le_refl _
      · split <;> omega

theorem syncCounter_word_bound (c : Resolved) (x : History) (t : Nat) :
    syncCounter c x t < 2 ^ ceilLog2 (syncLength c + 1) := by
  have h := syncCounter_fits c x t
  have hc := ceilLog2_bound (syncLength c + 1)
  omega

theorem syncCounter_correct (c : Resolved) (x : History) (t : Nat) :
    syncCounter c x t = syncCounterSpec c x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      unfold syncCounterSpec at ih ⊢
      rw [syncCounter, lastAcceptedSync]
      cases hs : (x t).sync
      · simp only [acceptedSyncIn, hs, Bool.false_eq_true, ↓reduceIte, ih]
        cases hl : lastAcceptedSync c x t with
        | none => simp
        | some u =>
            have hu := lastAcceptedSync_bound c x t u hl
            have hc := serviceCount_mono c x (a := u + 1) (b := t) (by omega)
            simp only [hl] at ih ⊢
            rw [show serviceCount c x (t + 1) = serviceCount c x t +
              (if enabled c x t then 1 else 0) from rfl]
            cases he : enabled c x t <;>
              simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] <;> omega
      · simp [acceptedSyncIn, hs]

/-- Saved `sync_delay_en` (SID 238) and fixed `sync_delay_init.m` output:
level high whenever `syncCounter = 1` (held across `en = false` stalls). -/
def syncDelayLevel (c : Resolved) (x : History) (t : Nat) : Bool :=
  decide (syncCounter c x t = 1)

def syncDelayStream (c : Resolved) (x : History) : Casper.Fixed.SyncDelay.Stream :=
  fun t => ⟨(x t).sync, enabled c x t, 0⟩

/-- Direct state refinement between `PfbFirTaps.syncCounter` and `Casper.Fixed.SyncDelayEn.run`. -/
theorem syncCounter_eq_fixed_syncDelayEn (c : Resolved) (x : History) (t : Nat) :
    (Casper.Fixed.SyncDelayEn.run
      (Casper.Fixed.SyncDelayEn.fixed .floating (syncLength c))
      (syncDelayStream c x) t).count = syncCounter c x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [Casper.Fixed.SyncDelayEn.sync_load_priority _ _
        (Casper.Fixed.SyncDelayEn.fixed_legal .floating (syncLength c) (syncDelayStream c x)) t,
        syncCounter, ih]
      rfl

theorem syncDelayLevel_eq_fixed_syncDelayEn (c : Resolved) (x : History) (t : Nat)
    (hd : syncLength c ≠ 0) :
    (Casper.Fixed.SyncDelayEn.output
      (Casper.Fixed.SyncDelayEn.fixed .floating (syncLength c))
      (syncDelayStream c x) t).bitVal = syncDelayLevel c x t := by
  rw [Casper.Fixed.SyncDelayEn.output_pins, Casper.Fixed.SyncDelayEn.due,
    syncCounter_eq_fixed_syncDelayEn]
  simp only [Casper.Fixed.SyncDelayEn.fixed, Bool.false_eq_true, ↓reduceIte, hd,
    syncDelayLevel, Casper.Fixed.SyncDelay.Value.bitVal]
  exact decide_eq_decide.mpr eq_comm

/-- Parent's `accepted_sync = qualify(blk, 'accepted_sync', 'sync_delay/1', enable, 40)`. -/
def acceptedSyncOut (c : Resolved) (x : History) (childOut : Nat → Bool) (t : Nat) : Bool :=
  childOut t && enabled c x t

def syncExec (c : Resolved) (x : History) (t : Nat) : Bool :=
  if syncLength c = 0 then (x t).sync
  else if c.asyncMode then acceptedSyncOut c x (syncDelayLevel c x) t
  else syncDelayLevel c x t

/-- Composition directly with `Casper.Fixed.SyncDelayEn.output` (fixed `sync_delay_init.m`). -/
def syncExecInit (c : Resolved) (x : History) (t : Nat) : Bool :=
  let child := fun j =>
    (Casper.Fixed.SyncDelayEn.output
      (Casper.Fixed.SyncDelayEn.fixed .floating (syncLength c))
      (syncDelayStream c x) j).bitVal
  if syncLength c = 0 then (x t).sync
  else if c.asyncMode then acceptedSyncOut c x child t
  else child t

/-- Independent phase-locked sync specification: `sync_delay_en` and `counter` both
load/reset on raw `(x u).sync = true` (even when `en = false`), and a due pulse
emerges on the exact enabled clock completing `syncLength c` enabled steps after `u`. -/
def syncSpec (c : Resolved) (x : History) (t : Nat) : Bool :=
  if syncLength c = 0 then (x t).sync else
    enabled c x t &&
      match lastAcceptedSync c x t with
      | none => false
      | some u => decide (serviceCount c x t = serviceCount c x (u + 1) + (syncLength c - 1))

private theorem syncDelayLevel_eq_spec_core (c : Resolved) (x : History) (t : Nat)
    (hd : syncLength c ≠ 0) :
    decide (syncCounter c x t = 1) =
      match lastAcceptedSync c x t with
      | none => false
      | some u => decide (serviceCount c x t = serviceCount c x (u + 1) + (syncLength c - 1)) := by
  rw [syncCounter_correct]
  unfold syncCounterSpec
  cases hl : lastAcceptedSync c x t with
  | none => simp
  | some u =>
      have hu := lastAcceptedSync_bound c x t u hl
      have hc := serviceCount_mono c x (a := u + 1) (b := t) (by omega)
      have hp : (syncLength c - (serviceCount c x t - serviceCount c x (u + 1)) = 1) =
          (serviceCount c x t = serviceCount c x (u + 1) + (syncLength c - 1)) :=
        propext (by omega)
      simp only [hp]

theorem sync_contract (c : Resolved) (x : History) (t : Nat) :
    syncExec c x t = syncSpec c x t := by
  unfold syncExec syncSpec
  split
  · rfl
  · rename_i hd
    cases ha : c.asyncMode
    · simp only [Bool.false_eq_true, ↓reduceIte, enabled, ha, Bool.true_and, syncDelayLevel]
      exact syncDelayLevel_eq_spec_core c x t hd
    · simp only [↓reduceIte, acceptedSyncOut, syncDelayLevel, Bool.and_comm]
      rw [syncDelayLevel_eq_spec_core c x t hd]

/-- Saved `.slx` SID 238 (`syncExec`) and fixed `Casper.Fixed.SyncDelayEn` (`syncExecInit`)
produce the exact same phase-locked public sync pulse stream. -/
theorem sync_init_contract (c : Resolved) (x : History) (t : Nat) :
    syncExecInit c x t = syncSpec c x t := by
  rw [← sync_contract]
  unfold syncExecInit syncExec
  split
  · rfl
  · rename_i hd
    cases c.asyncMode <;>
      simp [acceptedSyncOut, syncDelayLevel_eq_fixed_syncDelayEn c x t hd]

theorem sync_controls (c : Resolved) (x : History) (t : Nat) :
    ((x t).sync = true → syncCounter c x (t + 1) = syncLength c ∧ phaseExec c x (t + 1) = 0) ∧
    ((x t).sync = false → enabled c x t = false → syncCounter c x (t + 1) = syncCounter c x t) ∧
    (syncLength c ≠ 0 → enabled c x t = false → syncExec c x t = false) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hs; simp [syncCounter, phaseExec, hs]
  · intro hs he; simp [syncCounter, hs, he]
  · intro hd he
    rw [sync_contract]
    simp [syncSpec, hd, he]

/-- After any `sync` pulse at clock `u` (including an idle-cycle `sync = true, en = false`),
`phaseCount c x t` equals the exact number of enabled service clocks since `u + 1`. -/
theorem phaseCount_eq_service_since_lastSync (c : Resolved) (x : History) (t u : Nat)
    (hl : lastAcceptedSync c x t = some u) :
    phaseCount c x t = serviceCount c x t - serviceCount c x (u + 1) := by
  induction t with
  | zero => simp [lastAcceptedSync] at hl
  | succ t ih =>
      simp only [lastAcceptedSync, acceptedSyncIn] at hl
      cases hs : (x t).sync
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hl
        have hu := lastAcceptedSync_bound c x t u hl
        have hc := serviceCount_mono c x (a := u + 1) (b := t) (by omega)
        rw [phaseCount, hs, ite_eq_right (by decide), ih hl]
        change (serviceCount c x t - serviceCount c x (u + 1)) +
            (if enabled c x t then 1 else 0) =
          (serviceCount c x t + (if enabled c x t then 1 else 0)) - serviceCount c x (u + 1)
        omega
      · simp only [hs, ↓reduceIte, Option.some.injEq] at hl
        subst u
        simp [phaseCount, hs]

/-- **Exact Phase-Lock Invariant**: between any `sync` (even on `en = false`) and its
`sync_out` expiry, `syncCounter c x t + phaseCount c x t = syncLength c` at every clock! -/
theorem syncCounter_phaseCount_lock (c : Resolved) (x : History) (t u : Nat)
    (hl : lastAcceptedSync c x t = some u)
    (hbound : phaseCount c x t ≤ syncLength c) :
    syncCounter c x t + phaseCount c x t = syncLength c := by
  rw [syncCounter_correct, syncCounterSpec, hl]
  dsimp only
  rw [phaseCount_eq_service_since_lastSync c x t u hl] at hbound ⊢
  omega

/-- Whenever `syncExec c x t = true` (`1 < c.taps`), it fires strictly on an enabled clock
at the exact end of the `(c.taps - 1)`-th polyphase cycle (`phaseExec c x t = depth c - 1`),
wrapping `phaseExec c x (t + 1) = 0` for the start of the next spectrum! -/
theorem syncExec_phase_locked (c : Resolved) (x : History) (t : Nat)
    (ht : 1 < c.taps) (hs : syncExec c x t = true) :
    enabled c x t = true ∧
    phaseExec c x t = depth c - 1 ∧
    ((x t).sync = false → phaseExec c x (t + 1) = 0) := by
  have hd_pos : 0 < depth c := Nat.two_pow_pos _
  have hsl_pos : 0 < syncLength c := by
    unfold syncLength
    exact Nat.mul_pos hd_pos (by omega)
  have hsl_ne : syncLength c ≠ 0 := Nat.ne_of_gt hsl_pos
  rw [sync_contract] at hs
  simp only [syncSpec, hsl_ne, ↓reduceIte, Bool.and_eq_true] at hs
  rcases hs with ⟨hen, hmatch⟩
  cases hl : lastAcceptedSync c x t with
  | none => simp [hl] at hmatch
  | some u =>
      simp only [hl, decide_eq_true_eq] at hmatch
      have hpc : phaseCount c x t = syncLength c - 1 := by
        rw [phaseCount_eq_service_since_lastSync c x t u hl]
        omega
      have hp_mod : (syncLength c - 1) % depth c = depth c - 1 := by
        have hdecomp : syncLength c - 1 = depth c * (c.taps - 2) + (depth c - 1) := by
          unfold syncLength
          have : c.taps - 1 = (c.taps - 2) + 1 := by omega
          rw [this, Nat.mul_add, Nat.mul_one]
          omega
        rw [hdecomp, Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (by omega)]
      have hpe : phaseExec c x t = depth c - 1 := by
        rw [phase_correct, phaseSpec, hpc, hp_mod]
      refine ⟨hen, hpe, ?_⟩
      intro hns
      simp only [phaseExec, hns, Bool.false_eq_true, ↓reduceIte, hen, hpe]
      rw [show depth c - 1 + 1 = depth c by omega, Nat.mod_self]

end Casper.PfbFirTaps
