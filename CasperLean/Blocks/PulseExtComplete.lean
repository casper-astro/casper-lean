/- Complete contract for the actual `Netlist.run` pulse_ext family.
All parameters, times, prefixes and input histories are universally quantified.
Power-on with `in = 0` remains `out = 0` with zero spurious startup pulse, and
each rising edge extends for exact length `K = min L (2^w - 1)`.
-/
import CasperLean.Blocks.PulseExtRunProofs
import CasperLean.Blocks.PulseExtValues
import CasperLean.Core.Ports
import CasperLean.Core.NetlistPorts

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Independent optional typed-input specification. It composes the accepted
word-level edge truth table with event intervals and explicit prefix presence. -/
def PulseExtOptionalContract (w L : ℕ) (x : ℕ → Option TV) (t : ℕ) : Option TV :=
  let edge := fun u => EdgeWordContract .rising true x u
  if pulseExtHealthy edge t then
    some (edgeBit (pulseExtLevel (pulseExtLimit w L) (pulseExtDecodedEvent edge) t))
  else none

def pulseExtInputs (x : ℕ → Bool) (T : ℕ) : Array (Array (Option TV)) :=
  #[(List.range (T+1)).toArray.map fun t => some (edgeBit (x t))]

theorem pulseExtInputs_get (x : ℕ → Bool) (T t : ℕ) (ht : t≤T) :
    ((pulseExtInputs x T)[0]?.bind (·[t]?)).getD none = some (edgeBit (x t)) := by
  simp [pulseExtInputs,show t<T+1 by omega]

theorem pulseExtRising_eq_edgeSpec (x : ℕ → Bool) (t : ℕ) :
    pulseExtRising x t = edgeSpec .rising true (x t) (edgePrevious x t) := by
  by_cases ht : t=0
  · simp [pulseExtRising,edgeSpec,edgePrevious,ht]
  · simp [pulseExtRising,edgeSpec,edgePrevious,ht,show 1≤t by omega]

/-- Complete optional typed-input contract for the optimized scheduler. All
sample absence and metadata mismatch cases are retained, including startup. -/
theorem pulseExt_optional_complete (w L T t : ℕ) (ins : Array (Array (Option TV)))
    (ht : t≤T) :
    (((pulseExtDrawing w L).run ins T)[0]?.bind (·[t]?)).getD none =
      PulseExtOptionalContract w L (fun u => (ins[0]?.bind (·[u]?)).getD none) t := by
  rw [pulseExtDrawing_run_sample w L ins T t ht]
  rw [pulseExtOutputTrace_congr w L t (perStageEdge ins T)
    (fun u => EdgeWordContract .rising true (fun j => (ins[0]?.bind (·[j]?)).getD none) u)
    (by intro u hu; exact perStageEdge_word ins T u (by omega))]
  exact pulseExtOutputTrace_optional w L t _

/-- Main scalar Boolean contract. K=min L(2^w−1) is the exact resolved constant;
the output is high iff t lies in the union of input rising-event intervals
[r+1, r+K+1), with quiet idle startup prior to the first rising edge. -/
theorem pulseExt_complete (w L T t : ℕ) (x : ℕ → Bool) (ht : t≤T) :
    (((pulseExtDrawing w L).run (pulseExtInputs x T) T)[0]?.bind (·[t]?)).getD none =
      some (edgeBit (pulseExtLevel (pulseExtLimit w L) (pulseExtRising x) t)) := by
  rw [pulseExtDrawing_run_sample w L _ T t ht]
  rw [pulseExtOutputTrace_congr w L t (perStageEdge (pulseExtInputs x T) T)
    (fun u => some (edgeBit (pulseExtRising x u))) (by
      intro u hu
      rw [perStageEdge_bool _ T u x (pulseExtInputs_get x T) (by omega)]
      rw [pulseExtRising_eq_edgeSpec])]
  exact pulseExtOutputTrace_bool w L t (pulseExtRising x)

theorem pulseExt_edgeBit_eq_true (b : Bool) : edgeBit b = edgeBit true ↔ b=true := by
  cases b <;> decide

/-- Direct logical statement of the independently defined interval predicate.
Both directions rule out missing intervals and spurious output pulses. -/
theorem pulseExt_window (w L T t : ℕ) (x : ℕ → Bool) (ht : t≤T) :
    (((pulseExtDrawing w L).run (pulseExtInputs x T) T)[0]?.bind (·[t]?)).getD none =
      some (edgeBit true) ↔ PulseExtWindow (pulseExtLimit w L) (pulseExtRising x) t := by
  rw [pulseExt_complete w L T t x ht]
  simp only [Option.some.injEq,pulseExt_edgeBit_eq_true,pulseExtLevel_iff]

/-- Every high output is owned by a genuine latest rising edge (never startup). -/
theorem pulseExt_origin (w L T t : ℕ) (x : ℕ → Bool) (ht : t≤T) :
    (((pulseExtDrawing w L).run (pulseExtInputs x T) T)[0]?.bind (·[t]?)).getD none =
      some (edgeBit true) ↔
      ∃ r, pulseExtLast (pulseExtRising x) t = some r ∧ t ≤ r+pulseExtLimit w L := by
  rw [pulseExt_complete w L T t x ht]
  simp only [Option.some.injEq,pulseExt_edgeBit_eq_true,pulseExtLevel_origin]

/-- Complete counter-state contract for arbitrary optional typed input histories.
The independent prefix-presence condition distinguishes a present bounded count
from a poisoned state; present counts are the age of the latest decoded child
edge capped at the resolved threshold. No input legality premise is required. -/
theorem pulseExt_state_optional (w L T t : ℕ) (ins : Array (Array (Option TV)))
    (ht : t≤T) :
    (((runSchedule (pulseExtDrawing w L) ins T)[3]!).bind
      (fun ports => ports[0]?.bind (·[t]?))).getD none =
      let edge := fun u => EdgeWordContract .rising true
        (fun j => (ins[0]?.bind (·[j]?)).getD none) u
      if pulseExtHealthy edge t then
        some ⟨{w:=w},min (pulseExtAge (pulseExtDecodedEvent edge) t) (pulseExtLimit w L)⟩
      else none := by
  dsimp only
  rw [pulseExtDrawing_counter_sample w L ins T t ht]
  rw [pulseExtCountTrace_congr w L t (perStageEdge ins T)
    (fun u => EdgeWordContract .rising true (fun j => (ins[0]?.bind (·[j]?)).getD none) u)
    (by intro u hu; exact perStageEdge_word ins T u (by omega))]
  simpa only [pulseExtCount_closed] using pulseExtCountTrace_optional w L t
    (fun u => EdgeWordContract .rising true (fun j => (ins[0]?.bind (·[j]?)).getD none) u)

/-- All operational counter states, not just the output, have the closed form
min(age of the latest rising event, resolved threshold). -/
theorem pulseExt_state (w L T t : ℕ) (x : ℕ → Bool) (ht : t≤T) :
    (((runSchedule (pulseExtDrawing w L) (pulseExtInputs x T) T)[3]!).bind
      (fun ports => ports[0]?.bind (·[t]?))).getD none =
      some ⟨{w:=w},min (pulseExtAge (pulseExtRising x) t) (pulseExtLimit w L)⟩ := by
  rw [pulseExtDrawing_counter_sample w L _ T t ht]
  rw [pulseExtCountTrace_congr w L t (perStageEdge (pulseExtInputs x T) T)
    (fun u => some (edgeBit (pulseExtRising x u))) (by
      intro u hu
      rw [perStageEdge_bool _ T u x (pulseExtInputs_get x T) (by omega)]
      rw [pulseExtRising_eq_edgeSpec])]
  rw [pulseExtCountTrace_optional,pulseExtHealthy_bool,pulseExtDecodedEvent_bool]
  simp [pulseExtCount_closed]

/-- Exhaustive integer-mask resolution: a negative integer is diagnosed before
Nat conversion; nonnegative values produce the exact least-width drawing.
These are Lean resolver outcomes, not claims about MATLAB error text. -/
theorem pulseExt_resolution_complete (n : ℤ) :
    (n < 0 ∧ pulseExt n = .error "pulse_ext: mask logarithm has no finite real width") ∨
    (0 ≤ n ∧ pulseExt n = .ok (pulseExtDrawing (pulseExtWidth n.toNat) n.toNat) ∧
      pulseExtWidth n.toNat = Nat.clog 2 (n.toNat+1) ∧
      pulseExtLimit (pulseExtWidth n.toNat) n.toNat = n.toNat ∧
      ∀ w, n.toNat < 2^w → pulseExtWidth n.toNat ≤ w) := by
  by_cases hn : n<0
  · exact Or.inl ⟨hn,by simp [pulseExt,hn]⟩
  · exact Or.inr ⟨by omega,by simp [pulseExt,hn],pulseExtWidth_eq_clog _,
      pulseExtLimit_exact _ _ (pulseExtWidth_fits _),pulseExtWidth_minimal _⟩

/-- Complete checked integer entry point, with arbitrary fuel, horizon, history
and queried cycle. Fuel is irrelevant to this public optimized runner. -/
theorem pulseExt_integer_complete (n : ℤ) (hn : 0≤n) (fuel T t : ℕ)
    (x : ℕ → Bool) (ht : t≤T) :
    ((Netlist.sem fuel (pulseExt n) (pulseExtInputs x T) T)[0]?.bind (·[t]?)).getD none =
      some (edgeBit (pulseExtLevel n.toNat (pulseExtRising x) t)) := by
  simp only [pulseExt,show ¬n<0 by omega,↓reduceIte,Netlist.sem]
  rw [pulseExt_complete _ _ T t x ht,pulseExtLimit_exact _ _ (pulseExtWidth_fits _)]

theorem pulseExt_negative (n : ℤ) (hn : n<0) (fuel T : ℕ)
    (ins : Array (Array (Option TV))) : Netlist.sem fuel (pulseExt n) ins T = #[] := by
  simp [pulseExt,hn,Netlist.sem]

/-- Positive service is automatic: an event at r guarantees high output on all
of its next K clocks, even with arbitrary overlapping later input events. -/
theorem pulseExt_progress (w L T r t : ℕ) (x : ℕ → Bool)
    (he : pulseExtRising x r = true) (hrt : r<t)
    (hend : t≤r+pulseExtLimit w L) (ht : t≤T) :
    (((pulseExtDrawing w L).run (pulseExtInputs x T) T)[0]?.bind (·[t]?)).getD none =
      some (edgeBit true) := by
  rw [pulseExt_complete w L T t x ht,pulseExtLevel_delivery _ _ r t he hrt hend]

/-- Exact rising-edge pulse width and latest-event identity. -/
theorem pulseExt_interval (w L T r k : ℕ) (x : ℕ → Bool)
    (he : pulseExtRising x r = true)
    (hq : ∀ u, r<u → u<r+1+k → pulseExtRising x u = false)
    (ht : r+1+k≤T) :
    (((pulseExtDrawing w L).run (pulseExtInputs x T) T)[0]?.bind (·[r+1+k]?)).getD none =
      some (edgeBit (decide (k<pulseExtLimit w L))) ∧
      pulseExtLast (pulseExtRising x) (r+1+k) = some r := by
  constructor
  · rw [pulseExt_complete w L T (r+1+k) x ht,pulseExtLevel_interval _ _ r k he hq]
  · exact (pulseExtLast_iff _ _ _).mpr ⟨by omega,he,hq⟩

/-- Quiet idle boot: when input stays low forever, output stays low on every clock. -/
theorem pulseExt_quiet_idle_boot (w L : ℕ) (x : ℕ → Bool)
    (hquiet : ∀ u, x u = false) (T t : ℕ) (ht : t≤T) :
    (((pulseExtDrawing w L).run (pulseExtInputs x T) T)[0]?.bind
      (·[t]?)).getD none = some (edgeBit false) := by
  rw [pulseExt_complete w L T t x ht]
  have h : pulseExtRising x = (fun _ => false) := by
    funext u; simp [pulseExtRising, hquiet]
  rw [h, pulseExtLevel_quiet]

/-- Startup with constant-low input produces a quiet low output at every clock. -/
theorem pulseExt_startup (w L T t : ℕ) (ht : t≤T) :
    (((pulseExtDrawing w L).run (pulseExtInputs (fun _ => false) T) T)[0]?.bind
      (·[t]?)).getD none = some (edgeBit false) :=
  pulseExt_quiet_idle_boot w L (fun _ => false) (fun _ => rfl) T t ht

/-- Integer-mask exact rising-edge pulse width: an isolated impulse at r produces
false on [0, r], true on [r+1, r+pulse_len], and false thereafter. -/
theorem pulseExt_rising_edge_exact_width (n : ℤ) (hn : 0 ≤ n) (fuel T r t : ℕ)
    (ht : t ≤ T) :
    ((Netlist.sem fuel (pulseExt n) (pulseExtInputs (pulseExtImpulse r) T) T)[0]?.bind
      (·[t]?)).getD none =
      some (edgeBit (decide (r < t ∧ t ≤ r + n.toNat))) := by
  rw [pulseExt_integer_complete n hn fuel T t (pulseExtImpulse r) ht, pulseExtRising_impulse]
  by_cases hle : t ≤ r
  · rw [pulseExtLevel_impulse_before n.toNat r t hle]
    have hnot : ¬ (r < t ∧ t ≤ r + n.toNat) := by omega
    simp [hnot]
  · have hk : t = r + 1 + (t - (r + 1)) := by omega
    rw [hk, pulseExtLevel_impulse_after n.toNat r (t - (r + 1))]
    congr 2
    apply Bool.decide_congr
    omega

/-- Every zero threshold produces a present low output for every legal history.
The zero-width case is an explicit model extension, not a vendor legality claim. -/
theorem pulseExt_zero (w T t : ℕ) (x : ℕ → Bool) (ht : t≤T) :
    (((pulseExtDrawing w 0).run (pulseExtInputs x T) T)[0]?.bind (·[t]?)).getD none =
      some (edgeBit false) := by
  rw [pulseExt_complete w 0 T t x ht]
  simp [pulseExtLimit,pulseExtLevel_zero]

/-- At unit threshold, each clock after startup is exactly the preceding
input's rising-event bit. This distinguishes the delay and boundary size. -/
theorem pulseExt_one (w T t : ℕ) (hw : 0<w) (x : ℕ → Bool) (ht : t+1≤T) :
    (((pulseExtDrawing w 1).run (pulseExtInputs x T) T)[0]?.bind (·[t+1]?)).getD none =
      some (edgeBit (pulseExtRising x t)) := by
  rw [pulseExt_complete w 1 T (t+1) x ht,
    pulseExtLimit_exact w 1 (Nat.one_lt_two_pow (by omega)),pulseExtLevel_one]

/-- A genuine input edge can start a pulse after an arbitrary idle boot. -/
theorem pulseExt_productive (w L : ℕ) (hK : 0<pulseExtLimit w L) :
    ∃ r T, pulseExtLimit w L < r ∧ r+1≤T ∧
      pulseExtRising (pulseExtImpulse r) r = true ∧
      (((pulseExtDrawing w L).run (pulseExtInputs (pulseExtImpulse r) T) T)[0]?.bind
        (·[r+1]?)).getD none = some (edgeBit true) := by
  let r := pulseExtLimit w L+1
  refine ⟨r,r+1,by omega,by omega,?_,?_⟩
  · rw [pulseExtRising_impulse]; simp [pulseExtImpulse]
  · apply pulseExt_progress w L (r+1) r (r+1) (pulseExtImpulse r)
    · rw [pulseExtRising_impulse]; simp [pulseExtImpulse]
    · omega
    · omega
    · omega

/-- Held-high input expires after its single rising edge: the stronger
"length clocks after the last high sample" reading is false. -/
theorem pulseExt_held_high (w L t T : ℕ) (ht : t+1≤T) :
    (((pulseExtDrawing w L).run (pulseExtInputs (fun _ => true) T) T)[0]?.bind
      (·[t+1]?)).getD none = some (edgeBit (decide (t<pulseExtLimit w L))) := by
  rw [pulseExt_complete w L T (t+1) (fun _ => true) ht,pulseExtLevel_held_high]

/-- A reset arriving exactly when the old pulse expires cannot change that
clock's pre-update output; it restarts the following clock despite enable=false. -/
theorem pulseExt_expiry_restart (w L : ℕ) (hK : 0<pulseExtLimit w L) :
    let K := pulseExtLimit w L
    (((pulseExtDrawing w L).run (pulseExtInputs (pulseExtImpulse K) (K+1)) (K+1))[0]?.bind
      (·[K]?)).getD none = some (edgeBit false) ∧
    (((pulseExtDrawing w L).run (pulseExtInputs (pulseExtImpulse K) (K+1)) (K+1))[0]?.bind
      (·[K+1]?)).getD none = some (edgeBit true) := by
  dsimp only
  constructor
  · rw [pulseExt_complete w L _ _ _ (by omega),pulseExtRising_impulse,
      pulseExtLevel_impulse_before _ _ _ (by omega)]
  · rw [pulseExt_complete w L _ _ _ (by omega),pulseExtRising_impulse]
    have h := pulseExtLevel_impulse_after (pulseExtLimit w L) (pulseExtLimit w L) 0
    simpa [hK] using congrArg (fun b => some (edgeBit b)) h

/-- Reset priority while the internal enable is high: a rising event at `s`
inside the active pulse of an earlier event `r` (output, hence comparator
enable, is high at `s`) restarts the count, so the output is still high at
`s+K`, after the first interval `[r+1,r+K]` has ended. A model ignoring reset
while counting would be low there. -/
theorem pulseExt_retrigger (w L T r s : ℕ) (x : ℕ → Bool)
    (hr : pulseExtRising x r = true) (hs : pulseExtRising x s = true)
    (hrs : r < s) (hactive : s ≤ r + pulseExtLimit w L)
    (hT : s + pulseExtLimit w L ≤ T) :
    (((pulseExtDrawing w L).run (pulseExtInputs x T) T)[0]?.bind (·[s]?)).getD none =
      some (edgeBit true) ∧
    r + pulseExtLimit w L < s + pulseExtLimit w L ∧
    (((pulseExtDrawing w L).run (pulseExtInputs x T) T)[0]?.bind
      (·[s + pulseExtLimit w L]?)).getD none = some (edgeBit true) :=
  ⟨pulseExt_progress w L T r s x hr hrs hactive (by omega), by omega,
    pulseExt_progress w L T s (s + pulseExtLimit w L) x hs (by omega) le_rfl hT⟩

/-- Arbitrary finite prefixes agree: no fixed testing horizon or bounded
operation assumption is built into the public contract. -/
theorem pulseExt_prefix (w L T U t : ℕ) (x y : ℕ → Bool) (ht : t≤T) (hu : t≤U)
    (hxy : ∀ u, u<t → x u=y u) :
    (((pulseExtDrawing w L).run (pulseExtInputs x T) T)[0]?.bind (·[t]?)).getD none =
    (((pulseExtDrawing w L).run (pulseExtInputs y U) U)[0]?.bind (·[t]?)).getD none := by
  rw [pulseExt_complete w L T t x ht,pulseExt_complete w L U t y hu]
  congr 2
  apply pulseExtLevel_congr
  intro u hut
  unfold pulseExtRising
  rw [hxy u hut]
  by_cases hu0 : u=0
  · simp [hu0]
  · rw [hxy (u-1) (by omega)]

/-- Exact output metadata and bounded raw bits for all present optional-model
results, including malformed input metadata and zero-width internal words. -/
theorem pulseExt_output_word (w L T t : ℕ) (ins : Array (Array (Option TV)))
    (ht : t≤T) (v : TV)
    (hv : (((pulseExtDrawing w L).run ins T)[0]?.bind (·[t]?)).getD none = some v) :
    v.ty = {w:=1,bool:=true} ∧ v.bits < 2 := by
  rw [pulseExt_optional_complete w L T t ins ht] at hv
  dsimp only [PulseExtOptionalContract] at hv
  split_ifs at hv with hh
  · cases hv
    constructor
    · rfl
    · simp [edgeBit]; split_ifs <;> omega

/-- Missing input poisons the optional counter at the next clock and thereafter;
this is a repository-model convention, not a physical valid/reset behavior. -/
theorem pulseExt_missing (w L T n t : ℕ) (ins : Array (Array (Option TV)))
    (hn : n<t) (ht : t≤T) (hx : (ins[0]?.bind (·[n]?)).getD none = none) :
    (((pulseExtDrawing w L).run ins T)[0]?.bind (·[t]?)).getD none = none := by
  rw [pulseExt_optional_complete w L T t ins ht]
  dsimp only [PulseExtOptionalContract]
  split_ifs with hh
  · have hf := (pulseExtHealthy_iff _ t).mp hh n hn
    simp [EdgeWordContract,hx] at hf
  · rfl

/-- Exact public ports, child dependency and parent feedback connections. -/
theorem pulseExt_structure (w L : ℕ) :
    (pulseExtDrawing w L).blocks.length = 9 ∧
    (pulseExtDrawing w L).name .inp = "in" ∧
    (pulseExtDrawing w L).name .edge = "posedge" ∧
    (pulseExtDrawing w L).name .constant = "Constant5" ∧
    (pulseExtDrawing w L).name .counter = "Counter3" ∧
    (pulseExtDrawing w L).name .one = "Constant1" ∧
    (pulseExtDrawing w L).name .active = "active" ∧
    (pulseExtDrawing w L).name .rel = "Relational5" ∧
    (pulseExtDrawing w L).name .gate = "Logical" ∧
    (pulseExtDrawing w L).name .out = "out" ∧
    (pulseExtDrawing w L).prim .inp = some (.inport 1) ∧
    (pulseExtDrawing w L).prim .out = some (.outport 1) ∧
    (pulseExtDrawing w L).prim .edge = some pulseExtEdge ∧
    (pulseExtDrawing w L).prim .counter = some (pulseExtCounter w) ∧
    (pulseExtDrawing w L).prim .constant = some (pulseExtConstant w L) ∧
    (pulseExtDrawing w L).prim .one = some pulseExtOne ∧
    (pulseExtDrawing w L).prim .active = some pulseExtActive ∧
    (pulseExtDrawing w L).prim .rel = some (.relational "a!=b" 0) ∧
    (pulseExtDrawing w L).prim .gate = some pulseExtGate ∧
    (pulseExtDrawing w L).wires =
      [⟨.inp,1,.edge,1⟩,⟨.edge,1,.counter,1⟩,⟨.gate,1,.counter,2⟩,
       ⟨.one,1,.active,1⟩,⟨.edge,1,.active,2⟩,
       ⟨.counter,1,.rel,1⟩,⟨.constant,1,.rel,2⟩,
       ⟨.active,1,.gate,1⟩,⟨.rel,1,.gate,2⟩,⟨.gate,1,.out,1⟩] := by
  simp [pulseExtDrawing,Netlist.prim]

end Casper.Blocks

namespace Casper.Blocks.PulseExt.Simulink
open Casper.Simulink Casper.HW

def inputs : Ports := noSync (single flagTy)
def outputs : Ports := noSync (single flagTy)

def levels (x : Stream inputs) (t : Nat) : Bool := ((x t).data ()).getLsbD 0

def decode (y : Option TV) : PortFrame outputs :=
  ⟨fun _ => Bridge.unpack flagTy y, false⟩

def block (w L : Nat) : SimulinkBlock inputs outputs :=
  ⟨fun x t => decode (Bridge.read
    ((pulseExtDrawing w L).run (pulseExtInputs (levels x) t) t) 0 t)⟩

theorem spec (w L : Nat) :
    Spec (block w L) (fun x t => decode (some (edgeBit
      (pulseExtLevel (pulseExtLimit w L) (pulseExtRising (levels x)) t)))) := by
  intro x
  funext t
  exact congrArg decode (pulseExt_complete w L t t (levels x) le_rfl)

theorem quiet_idle_boot (w L : Nat) (x : Stream inputs)
    (hquiet : ∀ t, levels x t = false) :
    ∀ t, ((block w L).run x t).data () = 0 := by
  intro t
  simp only [block, decode, Bridge.read]
  have h := pulseExt_quiet_idle_boot w L (levels x) hquiet t t le_rfl
  rw [h]
  rfl

end Casper.Blocks.PulseExt.Simulink
