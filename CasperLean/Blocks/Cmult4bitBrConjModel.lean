import CasperLean.Blocks.Cmult4bitBrConjArithmetic

/-!
Executable source graph and finite-register semantics for `cmult_4bit_br*`.

The 25 nodes and 26 edges below are the exact direct subsystem graph at the
pinned SLX member `simulink/systems/system_141.xml`. The interpreter consults
these lists for both the ROM phase and the post-ROM AddSub phase. Register
queues contain finitely many age-indexed slots; execution does not retain an
ever-growing input history. Origin tags are proof bookkeeping, not ports.
-/

namespace CasperLean.Cmult4bitBrConj

inductive InputPort where
  | a | b | c | d
  deriving DecidableEq

inductive NodeKind where
  | input (port : InputPort)
  | reinterpret | concat | rom | add | sub | output | resource
  deriving DecidableEq

structure SourceNode where
  sid : Nat
  name : String
  kind : NodeKind
  deriving DecidableEq

structure SourceWire where
  srcSID : Nat
  srcPort : Nat
  dstSID : Nat
  dstPort : Nat
  deriving DecidableEq

def sourceNodes : List SourceNode :=
  [⟨174, "a", .input .a⟩,
   ⟨175, "b", .input .b⟩,
   ⟨176, "c", .input .c⟩,
   ⟨177, "d", .input .d⟩,
   ⟨178, "Concat", .concat⟩,
   ⟨179, "Concat1", .concat⟩,
   ⟨180, "Concat2", .concat⟩,
   ⟨181, "Concat3", .concat⟩,
   ⟨182, "ROM", .rom⟩,
   ⟨183, "ROM1", .rom⟩,
   ⟨184, "ROM2", .rom⟩,
   ⟨185, "ROM3", .rom⟩,
   ⟨186, "Reinterpret1", .reinterpret⟩,
   ⟨187, "Reinterpret2", .reinterpret⟩,
   ⟨188, "Reinterpret3", .reinterpret⟩,
   ⟨189, "Reinterpret4", .reinterpret⟩,
   ⟨190, "Reinterpret5", .reinterpret⟩,
   ⟨191, "Reinterpret6", .reinterpret⟩,
   ⟨192, "Reinterpret7", .reinterpret⟩,
   ⟨193, "Reinterpret8", .reinterpret⟩,
   ⟨194, "Resource Estimator", .resource⟩,
   ⟨195, "imag_sum", .sub⟩,
   ⟨196, "real_sum", .add⟩,
   ⟨197, "real", .output⟩,
   ⟨198, "imag", .output⟩]

def sourceWires : List SourceWire :=
  [⟨193, 1, 181, 2⟩,
   ⟨192, 1, 181, 1⟩,
   ⟨191, 1, 180, 2⟩,
   ⟨190, 1, 180, 1⟩,
   ⟨189, 1, 179, 2⟩,
   ⟨187, 1, 179, 1⟩,
   ⟨186, 1, 178, 2⟩,
   ⟨188, 1, 178, 1⟩,
   ⟨181, 1, 185, 1⟩,
   ⟨180, 1, 184, 1⟩,
   ⟨179, 1, 183, 1⟩,
   ⟨178, 1, 182, 1⟩,
   ⟨195, 1, 198, 1⟩,
   ⟨196, 1, 197, 1⟩,
   ⟨177, 1, 193, 1⟩,
   ⟨177, 1, 189, 1⟩,
   ⟨175, 1, 190, 1⟩,
   ⟨175, 1, 187, 1⟩,
   ⟨176, 1, 191, 1⟩,
   ⟨176, 1, 186, 1⟩,
   ⟨174, 1, 192, 1⟩,
   ⟨174, 1, 188, 1⟩,
   ⟨185, 1, 195, 2⟩,
   ⟨184, 1, 195, 1⟩,
   ⟨183, 1, 196, 2⟩,
   ⟨182, 1, 196, 1⟩]

def lookupKind (sid : Nat) : NodeKind :=
  match sourceNodes.find? (fun n => n.sid == sid) with
  | some n => n.kind
  | none => .resource

def wireSource (sid port : Nat) : Nat :=
  match sourceWires.find? (fun e => e.dstSID == sid && e.dstPort == port) with
  | some e => e.srcSID
  | none => 0

def inputCode (w : SplitWidth) (x : RawInputs w) : InputPort → Nat
  | .a => x.a.val
  | .b => x.b.val
  | .c => x.c.val
  | .d => x.d.val

abbrev GraphValue := Sum Nat Int

def unsignedValue : GraphValue → Nat
  | .inl bits => bits
  | .inr _ => 0

def signedValue : GraphValue → Int
  | .inl _ => 0
  | .inr numerator => numerator

def boundedAddress (bits : Nat) : Address :=
  ⟨bits % 256, Nat.mod_lt _ (by decide)⟩

def productAt (p : Products) (sid : Nat) : Int :=
  if sid = 182 then p.ac else
  if sid = 183 then p.bd else
  if sid = 184 then p.bc else
  if sid = 185 then p.ad else 0

/-- A fuelled graph evaluator. `registered` substitutes the four ROM outputs
after their register banks; without it the literal ROM is evaluated. Missing
nodes/ports and insufficient fuel produce an inert zero, whose absence on
the actual output paths is discharged by the graph refinement theorems. -/
def evalNode (lowWidth : Nat) (inputs : InputPort → Nat)
    (registered : Option Products) : Nat → Nat → GraphValue
  | 0, _ => .inl 0
  | fuel + 1, sid =>
    let arg := fun port => evalNode lowWidth inputs registered fuel (wireSource sid port)
    match lookupKind sid with
    | .input port => .inl (inputs port)
    | .reinterpret => arg 1
    | .concat => .inl (unsignedValue (arg 1) * 2 ^ lowWidth + unsignedValue (arg 2))
    | .rom =>
      match registered with
      | some p => .inr (productAt p sid)
      | none => .inr (romRead (boundedAddress (unsignedValue (arg 1))))
    | .add => .inr (signedValue (arg 1) + signedValue (arg 2))
    | .sub => .inr (signedValue (arg 1) - signedValue (arg 2))
    | .output => arg 1
    | .resource => .inl 0

def graphProducts (w : SplitWidth) (x : RawInputs w) : Products :=
  { ac := signedValue (evalNode (rightWidth w) (inputCode w x) none 4 182)
    bd := signedValue (evalNode (rightWidth w) (inputCode w x) none 4 183)
    bc := signedValue (evalNode (rightWidth w) (inputCode w x) none 4 184)
    ad := signedValue (evalNode (rightWidth w) (inputCode w x) none 4 185) }

def graphAdds (p : Products) : Components :=
  { real := signedValue (evalNode 0 (fun _ => 0) (some p) 3 197)
    imag := signedValue (evalNode 0 (fun _ => 0) (some p) 3 198) }

theorem source_structure :
    sourceNodes.length = 25 ∧ sourceWires.length = 26 ∧
      sourceNodes.map SourceNode.sid = List.range' 174 25 := by decide

theorem source_no_ambiguous_input :
    (sourceWires.map (fun e => (e.dstSID, e.dstPort))).Nodup := by decide

theorem source_all_output_ports_one :
    ∀ e ∈ sourceWires, e.srcPort = 1 := by simp [sourceWires]

theorem source_resource_is_disconnected :
    ∀ e ∈ sourceWires, e.srcSID ≠ 194 ∧ e.dstSID ≠ 194 := by simp [sourceWires]

theorem source_output_polarity :
    lookupKind 196 = .add ∧ lookupKind 195 = .sub ∧
      wireSource 196 1 = 182 ∧ wireSource 196 2 = 183 ∧
      wireSource 195 1 = 184 ∧ wireSource 195 2 = 185 := by decide

theorem boundedAddress_concat (w : SplitWidth)
    (high : Fin (2 ^ leftWidth w)) (low : Fin (2 ^ rightWidth w)) :
    boundedAddress (high.val * 2 ^ rightWidth w + low.val) = concatAddress w high low := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt (concatAddress_bound w high low)

theorem graphProducts_eq (w : SplitWidth) (x : RawInputs w) :
    graphProducts w x = romProducts w x := by
  simp [graphProducts, romProducts, evalNode, lookupKind, sourceNodes,
    wireSource, sourceWires, inputCode, unsignedValue, signedValue, boundedAddress_concat]

theorem graphAdds_eq (p : Products) : graphAdds p = addProducts p := by
  simp [graphAdds, addProducts, evalNode, lookupKind, sourceNodes,
    wireSource, sourceWires, productAt, signedValue]

theorem source_graph_arithmetic (w : SplitWidth) (x : RawInputs w) :
    graphAdds (graphProducts w x) = rawSpec w x := by
  rw [graphProducts_eq, graphAdds_eq]
  exact rawDatapath_contract w x

structure Config where
  multLatency : Nat
  addLatency : Nat
  deriving DecidableEq

def totalLatency (cfg : Config) : Nat := cfg.multLatency + cfg.addLatency

def defaultConfig : Config := ⟨1, 0⟩

inductive ResolutionError where
  | negativeMultLatency | negativeAddLatency
  deriving DecidableEq

/-- Resolution for the logical nonnegative-integer model. This is not a
claim that the static CASPER mask performs these checks or that a vendor
accepts every represented pair; in particular zero ROM latency is ideal. -/
def resolveLatencies (mult add : Int) : Except ResolutionError Config :=
  if mult < 0 then .error .negativeMultLatency else
  if add < 0 then .error .negativeAddLatency else
  .ok ⟨mult.toNat, add.toNat⟩

theorem resolve_negative_mult (mult add : Int) (h : mult < 0) :
    resolveLatencies mult add = .error .negativeMultLatency := by
  simp [resolveLatencies, h]

theorem resolve_negative_add (mult add : Int) (hm : 0 ≤ mult) (ha : add < 0) :
    resolveLatencies mult add = .error .negativeAddLatency := by
  simp [resolveLatencies, show ¬mult < 0 by omega, ha]

theorem resolve_nonnegative (mult add : Int) (hm : 0 ≤ mult) (ha : 0 ≤ add) :
    resolveLatencies mult add = .ok ⟨mult.toNat, add.toNat⟩ := by
  simp [resolveLatencies, show ¬mult < 0 by omega, show ¬add < 0 by omega]

theorem resolve_every_config (cfg : Config) :
    resolveLatencies (cfg.multLatency : Int) (cfg.addLatency : Int) = .ok cfg := by
  rw [resolve_nonnegative _ _ (by omega) (by omega)]
  cases cfg
  rfl

/-- Exhaustive raw integer partition, in the resolver's actual priority order.
The error names describe this logical resolver, not source-mask validation. -/
theorem configuration_coverage (mult add : Int) :
    (mult < 0 ∧ resolveLatencies mult add = .error .negativeMultLatency) ∨
    (0 ≤ mult ∧ add < 0 ∧
      resolveLatencies mult add = .error .negativeAddLatency) ∨
    (0 ≤ mult ∧ 0 ≤ add ∧
      resolveLatencies mult add = .ok ⟨mult.toNat, add.toNat⟩) := by
  by_cases hm : mult < 0
  · exact Or.inl ⟨hm, resolve_negative_mult mult add hm⟩
  · have hm' : 0 ≤ mult := by omega
    by_cases ha : add < 0
    · exact Or.inr (Or.inl ⟨hm', ha, resolve_negative_add mult add hm' ha⟩)
    · have ha' : 0 ≤ add := by omega
      exact Or.inr (Or.inr ⟨hm', ha', resolve_nonnegative mult add hm' ha'⟩)

/-- Four positive input widths give all four ROMs eight-bit addresses exactly
when they are one of the seven represented width splits. -/
theorem compatible_four_widths (wa wb wc wd : Nat)
    (ha : 0 < wa) (_hb : 0 < wb) (hc : 0 < wc) (_hd : 0 < wd) :
    (wa + wc = 8 ∧ wb + wd = 8 ∧ wb + wc = 8 ∧ wa + wd = 8) ↔
      ∃ w : SplitWidth,
        wa = leftWidth w ∧ wb = leftWidth w ∧ wc = rightWidth w ∧ wd = rightWidth w := by
  constructor
  · intro hs
    obtain ⟨w, hl, hr⟩ := splitWidths_complete wa wc ha hc hs.1
    refine ⟨w, ?_, ?_, ?_, ?_⟩ <;> omega
  · rintro ⟨w, hwa, hwb, hwc, hwd⟩
    have hs := (splitWidths_valid w).2.2
    omega

structure Tagged (α : Type) where
  origin : Nat
  value : α

def mapTagged {α β : Type} (f : α → β) (x : Tagged α) : Tagged β :=
  ⟨x.origin, f x.value⟩

/-- Slot zero is the most recently clocked sample. -/
abbrev DelayState (α : Type) (latency : Nat) := Fin latency → Option α

def delayInitial {α : Type} (latency : Nat) : DelayState α latency := fun _ => none

def delayAdvance {α : Type} (latency : Nat) (state : DelayState α latency)
    (input : Option α) : DelayState α latency :=
  fun i => if h : i.val = 0 then input else state ⟨i.val - 1, by omega⟩

def delayOutput {α : Type} (latency : Nat) (state : DelayState α latency)
    (input : Option α) : Option α :=
  if h : latency = 0 then input else state ⟨latency - 1, by omega⟩

def delayStateAt {α : Type} (latency : Nat) (input : Nat → Option α) :
    Nat → DelayState α latency
  | 0 => delayInitial latency
  | t + 1 => delayAdvance latency (delayStateAt latency input t) (input t)

def runDelay {α : Type} (latency : Nat) (input : Nat → Option α) (t : Nat) : Option α :=
  delayOutput latency (delayStateAt latency input t) (input t)

theorem delay_state_exact {α : Type} (latency : Nat) (input : Nat → Option α)
    (t : Nat) (i : Fin latency) :
    delayStateAt latency input t i =
      if i.val < t then input (t - (i.val + 1)) else none := by
  induction t generalizing i with
  | zero => simp [delayStateAt, delayInitial]
  | succ t ih =>
    simp only [delayStateAt, delayAdvance]
    split
    next h => simp [h]
    next h =>
      rw [ih]
      have ht : (i.val - 1 < t) ↔ i.val < t + 1 := by omega
      have he : t - (i.val - 1 + 1) = t + 1 - (i.val + 1) := by omega
      simp only [ht, he]

theorem delay_run_exact {α : Type} (latency : Nat) (input : Nat → Option α) (t : Nat) :
    runDelay latency input t = if latency ≤ t then input (t - latency) else none := by
  unfold runDelay delayOutput
  split
  next h => simp [h]
  next h =>
    rw [delay_state_exact]
    have hc : (latency - 1 < t) ↔ latency ≤ t := by omega
    have he : latency - 1 + 1 = latency := by omega
    simp only [hc, he]

structure MachineState (cfg : Config) where
  rom : DelayState (Tagged Products) cfg.multLatency
  add : DelayState (Tagged Components) cfg.addLatency

def initialState (cfg : Config) : MachineState cfg :=
  ⟨delayInitial cfg.multLatency, delayInitial cfg.addLatency⟩

/-- One synchronous sample step, with no exposed control input. -/
def step (cfg : Config) (w : SplitWidth) (state : MachineState cfg)
    (input : Tagged (RawInputs w)) : MachineState cfg × Option (Tagged Components) :=
  let products := some (mapTagged (graphProducts w) input)
  let available := delayOutput cfg.multLatency state.rom products
  let sums := available.map (mapTagged graphAdds)
  (⟨delayAdvance cfg.multLatency state.rom products,
    delayAdvance cfg.addLatency state.add sums⟩,
   delayOutput cfg.addLatency state.add sums)

/-- Recursive execution of the finite-register state transition. -/
def execute (cfg : Config) (w : SplitWidth) (input : Nat → RawInputs w) :
    Nat → MachineState cfg
  | 0 => initialState cfg
  | t + 1 => (step cfg w (execute cfg w input t) ⟨t, input t⟩).1

def run (cfg : Config) (w : SplitWidth) (input : Nat → RawInputs w) (t : Nat) :
    Option (Tagged Components) :=
  (step cfg w (execute cfg w input t) ⟨t, input t⟩).2

def productTrace (w : SplitWidth) (input : Nat → RawInputs w) (t : Nat) :
    Option (Tagged Products) := some ⟨t, graphProducts w (input t)⟩

def sumTrace (cfg : Config) (w : SplitWidth) (input : Nat → RawInputs w) (t : Nat) :
    Option (Tagged Components) :=
  (runDelay cfg.multLatency (productTrace w input) t).map (mapTagged graphAdds)

def stagedState (cfg : Config) (w : SplitWidth) (input : Nat → RawInputs w)
    (t : Nat) : MachineState cfg :=
  ⟨delayStateAt cfg.multLatency (productTrace w input) t,
   delayStateAt cfg.addLatency (sumTrace cfg w input) t⟩

theorem staged_state_initial (cfg : Config) (w : SplitWidth) (input : Nat → RawInputs w) :
    stagedState cfg w input 0 = initialState cfg := by rfl

theorem staged_state_step (cfg : Config) (w : SplitWidth) (input : Nat → RawInputs w)
    (t : Nat) :
    stagedState cfg w input (t + 1) =
      (step cfg w (stagedState cfg w input t) ⟨t, input t⟩).1 := by rfl

theorem execute_eq_staged (cfg : Config) (w : SplitWidth) (input : Nat → RawInputs w)
    (t : Nat) : execute cfg w input t = stagedState cfg w input t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [execute, ih]
    exact (staged_state_step cfg w input t).symm

theorem run_eq_staged (cfg : Config) (w : SplitWidth) (input : Nat → RawInputs w)
    (t : Nat) :
    run cfg w input t = runDelay cfg.addLatency (sumTrace cfg w input) t := by
  unfold run
  rw [execute_eq_staged]
  rfl

theorem state_rom_exact (cfg : Config) (w : SplitWidth) (input : Nat → RawInputs w)
    (t : Nat) (i : Fin cfg.multLatency) :
    (execute cfg w input t).rom i =
      if i.val < t then some ⟨t - (i.val + 1), graphProducts w (input (t - (i.val + 1)))⟩
      else none := by
  rw [execute_eq_staged]
  exact delay_state_exact cfg.multLatency (productTrace w input) t i

theorem state_add_exact (cfg : Config) (w : SplitWidth) (input : Nat → RawInputs w)
    (t : Nat) (i : Fin cfg.addLatency) :
    (execute cfg w input t).add i =
      if i.val < t then sumTrace cfg w input (t - (i.val + 1)) else none := by
  rw [execute_eq_staged]
  exact delay_state_exact cfg.addLatency (sumTrace cfg w input) t i

theorem state_shape (cfg : Config) (w : SplitWidth) (input : Nat → RawInputs w) (t : Nat) :
    (List.ofFn (execute cfg w input t).rom).length = cfg.multLatency ∧
      (List.ofFn (execute cfg w input t).add).length = cfg.addLatency := by
  simp

end CasperLean.Cmult4bitBrConj
