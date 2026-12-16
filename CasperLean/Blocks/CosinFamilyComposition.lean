import CasperLean.Blocks.CosinFamilyHistory

/-!
Child-composition bridge for `invert_init` in the pinned `cosin_init.m:968–1039`.
The explicit child retains Delay20, Negate, Delay21 and mux register banks.
Negate's registers initialize to the positive zero word, rather than the image
of zero under negation. This distinction matters for floating signed zero.
The theorem below proves the collapsed final bank used by the top-level model.
-/

namespace Casper.Blocks.CosinFamily

def inverterNegativeInput (c : Config) (data : Nat → Option (Tagged Nat))
    (time : Nat) : Option (Tagged Nat) :=
  (data time).map (fun word => ⟨invertValue c true word.value, word.origin⟩)

/-- Source mux port1 is the delayed control, port2 bypass, port3 negated data. -/
def inverterSelect (c : Config) (lane : Bool)
    (positive negative : Option (Tagged Nat)) (control : Option (Tagged Bool)) :
    Option DataOutput := do
  let sign ← control
  let word ← if sign.value then negative else positive
  return makeOutput c lane word.value word.origin sign.origin

/-- The combinational branch selector refines inversion for every presence pattern. -/
theorem inverterSelect_combine (c : Config) (lane : Bool)
    (data : Option (Tagged Nat)) (control : Option (Tagged Bool)) :
    inverterSelect c lane data
      (data.map (fun word => ⟨invertValue c true word.value, word.origin⟩)) control =
      combine c lane data control := by
  cases data with
  | none => cases control <;> simp [inverterSelect, combine]
  | some word =>
    cases control with
    | none => simp [inverterSelect, combine]
    | some sign =>
      cases hs : sign.value <;> simp [inverterSelect, combine, invertValue, hs]

@[simp] theorem inverterSelect_initial (c : Config) (lane : Bool) :
    inverterSelect c lane initialWord initialWord initialSign = initialOutput c lane := rfl

/-- Delay20, Negate and Delay21 each have exactly `neg_latency` registers. -/
def inverterPreMux (c : Config) (lane : Bool)
    (data : Nat → Option (Tagged Nat)) (control : Nat → Option (Tagged Bool))
    (depth time : Nat) : Option DataOutput :=
  inverterSelect c lane
    (pipeline initialWord data depth time)
    (pipeline initialWord (inverterNegativeInput c data) depth time)
    (pipeline initialSign control depth time)

/-- All three initialized branches are proved jointly, including floating negative zero. -/
theorem inverterPreMux_eq_pipeline (c : Config) (lane : Bool)
    (data : Nat → Option (Tagged Nat)) (control : Nat → Option (Tagged Bool))
    (depth time : Nat) :
    inverterPreMux c lane data control depth time =
      pipeline (initialOutput c lane) (fun t => combine c lane (data t) (control t)) depth time := by
  unfold inverterPreMux
  simp only [pipeline_eq_history, history]
  by_cases h : time < depth
  · simp [h]
  · simp only [h, ↓reduceIte, inverterNegativeInput]
    exact inverterSelect_combine c lane (data (time - depth)) (control (time - depth))

/-- Explicit source child execution: three parallel banks followed by the mux bank. -/
def inverterChild (c : Config) (lane : Bool)
    (data : Nat → Option (Tagged Nat)) (control : Nat → Option (Tagged Bool))
    (time : Nat) : Option DataOutput :=
  pipeline (initialOutput c lane)
    (inverterPreMux c lane data control c.negLatency) c.muxLatency time

/-- No child correctness hypothesis is assumed: the actual branch composition is lowered. -/
theorem inverterChild_eq_collapsed (c : Config) (lane : Bool)
    (data : Nat → Option (Tagged Nat)) (control : Nat → Option (Tagged Bool))
    (time : Nat) :
    inverterChild c lane data control time =
      pipeline (initialOutput c lane) (fun t => combine c lane (data t) (control t))
        (c.negLatency + c.muxLatency) time := by
  have hpre : inverterPreMux c lane data control c.negLatency =
      pipeline (initialOutput c lane) (fun t => combine c lane (data t) (control t))
        c.negLatency := by
    funext t
    exact inverterPreMux_eq_pipeline c lane data control c.negLatency t
  unfold inverterChild
  rw [hpre, pipeline_add]

/-- The composed source child is precisely the top-level interpreter's final stage. -/
theorem inverterChild_eq_dataOutput (c : Config) (images : Images c) (ins : Inputs α)
    (lane : Bool) (time : Nat) :
    inverterChild c lane (convertedSignal (generate c images) ins lane)
      (signSignal (generate c images) ins lane) time =
      dataOutput (generate c images) ins lane time := by
  rw [inverterChild_eq_collapsed]
  simp only [dataOutput, generate_config, generate_plan, sourcePlan_inversionDelay,
    finalLatency]

theorem inverterChild_startup (c : Config) (lane : Bool)
    (data : Nat → Option (Tagged Nat)) (control : Nat → Option (Tagged Bool))
    (time : Nat) (h : time < c.negLatency + c.muxLatency) :
    inverterChild c lane data control time = initialOutput c lane := by
  rw [inverterChild_eq_collapsed]
  exact pipeline_before_delay _ _ _ _ h

structure InverterState where
  bypass : List (Option (Tagged Nat))
  negative : List (Option (Tagged Nat))
  control : List (Option (Tagged Bool))
  mux : List (Option DataOutput)
  deriving DecidableEq, Repr

/-- Every internal child register remains represented, even after behavioral lowering. -/
def inverterState (c : Config) (lane : Bool)
    (data : Nat → Option (Tagged Nat)) (control : Nat → Option (Tagged Bool))
    (time : Nat) : InverterState :=
  { bypass := registers initialWord data c.negLatency time,
    negative := registers initialWord (inverterNegativeInput c data) c.negLatency time,
    control := registers initialSign control c.negLatency time,
    mux := registers (initialOutput c lane)
      (inverterPreMux c lane data control c.negLatency) c.muxLatency time }

theorem inverterState_shape (c : Config) (lane : Bool)
    (data : Nat → Option (Tagged Nat)) (control : Nat → Option (Tagged Bool)) (time : Nat) :
    (inverterState c lane data control time).bypass.length = c.negLatency ∧
    (inverterState c lane data control time).negative.length = c.negLatency ∧
    (inverterState c lane data control time).control.length = c.negLatency ∧
    (inverterState c lane data control time).mux.length = c.muxLatency := by
  simp [inverterState, registers_shape]

theorem inverterState_initial (c : Config) (lane : Bool)
    (data : Nat → Option (Tagged Nat)) (control : Nat → Option (Tagged Bool)) :
    inverterState c lane data control 0 =
      { bypass := List.replicate c.negLatency initialWord,
        negative := List.replicate c.negLatency initialWord,
        control := List.replicate c.negLatency initialSign,
        mux := List.replicate c.muxLatency (initialOutput c lane) } := by
  simp [inverterState, registers_init]

theorem generate_rom_length (c : Config) (images : Images c) (ht : c.tableBits ≠ 0) :
    (generate c images).rom.length = (if paired c then lookupDepth c else 0) := by
  cases h : paired c <;> simp [generate, ht, h]

theorem generate_ram_length (c : Config) (images : Images c) (ht : c.tableBits ≠ 0) :
    (generate c images).ram.length = (if paired c then 0 else lookupDepth c) := by
  cases h : paired c <;> simp [generate, ht, h]

theorem generated_packed_word_bound (c : Config) (images : Images c)
    (index : Fin (lookupDepth c)) (hp : c.format = .fixed) :
    packWords c.width (images false index).val (images true index).val < 2 ^ (2 * c.width) := by
  have hh : (images false index).val < wordModulus c.width := by
    simpa [memoryWordWidth, hp, wordModulus] using (images false index).isLt
  have hl : (images true index).val < wordModulus c.width := by
    simpa [memoryWordWidth, hp, wordModulus] using (images true index).isLt
  have h := packWords_bound c.width _ _ hh hl
  have he : 2 * c.width = c.width + c.width := by omega
  simpa [he, Nat.pow_add, wordModulus] using h

theorem packedMemory_data_sources (c : Config) (images : Images c)
    (hp : paired c = true) :
    planDataLane (generate c images) false = false ∧
      planDataLane (generate c images) true = false := by
  simp [generate_dataLane, dataLane, hp]

theorem unpackedMemory_data_sources (c : Config) (images : Images c)
    (hp : (derive c).packed = false) :
    planDataLane (generate c images) false = false ∧
      planDataLane (generate c images) true = true := by
  simp [generate_dataLane, dataLane, paired, hp]

theorem independentTheta_port_numbers (c : Config) (hi : c.indepTheta = true) :
    thetaPort c false = 1 ∧ thetaPort c true = 2 ∧ miscInputPort c = 3 ∧
      thetaPort c (dataLane c true) = 2 := by
  simp [thetaPort, miscInputPort, hi, dataLane, paired]

end Casper.Blocks.CosinFamily
