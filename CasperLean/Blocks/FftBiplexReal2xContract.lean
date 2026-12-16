import CasperLean.Core.Ports
import Init.Data.Rat
import CasperLean.Blocks.FftBiplexReal2xModel
import CasperLean.Blocks.BusExpandEqualRunProofs

/-!
Independent public contract. Intermediate wires are existentially quantified;
the relation uses the accepted child specifications and quotient/remainder
packing laws, never the parent execution function. Child correctness is
discharged here, not supplied by callers or embedded in environmental data.
-/
namespace Casper.FftBiplexReal2x
open Casper.HW Casper.Blocks

/-- Literal port-numbered drawing required on an admitted regeneration. -/
def requiredGraph (p : Parameters) : Graph :=
  let n := p.nInputs.toNat
  let lane := fun i : Nat =>
    let even := i % 2 = 0
    let dst : Node := if even then .evenBus else .oddBus
    let src : Node := if even then .evenSplit else .oddSplit
    [Wire.mk ⟨.realInput (2*i), 1⟩ ⟨.pack i, 1⟩,
     Wire.mk ⟨.realInput (2*i+1), 1⟩ ⟨.pack i, 2⟩,
     Wire.mk ⟨.pack i, 1⟩ ⟨dst, i/2+1⟩,
     Wire.mk ⟨src, i/2+1⟩ ⟨.polOutput i, 1⟩]
  if p.fftSize = 0 ∨ p.nInputs = 0 then ⟨[],[],[],[]⟩ else
    { nodes := [.sync, .shift] ++ (List.range (4*n)).map Node.realInput ++
        (List.range (2*n)).map Node.pack ++
        [.evenBus, .oddBus, .core, .unscr, .evenSplit, .oddSplit, .syncOut] ++
        (List.range (2*n)).map Node.polOutput ++ [.overflow] ++
        if p.async then [.enable, .dvalid] else []
      wires := (List.range (2*n)).flatMap lane ++
        [⟨⟨.sync, 1⟩, ⟨.core, 1⟩⟩, ⟨⟨.shift, 1⟩, ⟨.core, 2⟩⟩,
         ⟨⟨.evenBus, 1⟩, ⟨.core, 3⟩⟩, ⟨⟨.oddBus, 1⟩, ⟨.core, 4⟩⟩,
         ⟨⟨.unscr, 2⟩, ⟨.evenSplit, 1⟩⟩, ⟨⟨.unscr, 3⟩, ⟨.oddSplit, 1⟩⟩,
         ⟨⟨.unscr, 1⟩, ⟨.syncOut, 1⟩⟩, ⟨⟨.core, 1⟩, ⟨.unscr, 1⟩⟩,
         ⟨⟨.core, 2⟩, ⟨.unscr, 2⟩⟩, ⟨⟨.core, 3⟩, ⟨.unscr, 3⟩⟩,
         ⟨⟨.core, 4⟩, ⟨.overflow, 1⟩⟩] ++
        if p.async then
          [⟨⟨.enable, 1⟩, ⟨.core, 5⟩⟩, ⟨⟨.core, 5⟩, ⟨.unscr, 4⟩⟩,
           ⟨⟨.unscr, 4⟩, ⟨.dvalid, 1⟩⟩] else []
      inputs := [(.sync, 1), (.shift, 2)] ++
        (List.range (4*n)).map (fun i => (Node.realInput i, 3+i)) ++
        if p.async then [(.enable, 3+4*n)] else []
      outputs := [(.syncOut, 1)] ++ (List.range (2*n)).map (fun i => (Node.polOutput i, 2+i)) ++
        [(.overflow, 2+2*n)] ++ if p.async then [(.dvalid, 3+2*n)] else [] }

theorem generated_graph_complete (p : Parameters) : generatedGraph p = requiredGraph p := by
  unfold generatedGraph requiredGraph sourceNodes sourceWires inputPorts outputPorts
  by_cases he : p.fftSize = 0 ∨ p.nInputs = 0
  · simp only [if_pos he]
  · simp only [if_neg he]
    rfl

structure InputPacking (p : Parameters) (x : Input)
    (pairs : Bool → Nat → TV) (buses : Bool → TV) : Prop where
  pair_contracts : ∀ odd lane, lane < p.nInputs.toNat →
    RiToCWord (realWord p x (inputIndex lane odd false))
      (realWord p x (inputIndex lane odd true)) (pairs odd lane)
  buses : ∀ odd, BusCreateWord ((List.range p.nInputs.toNat).map (pairs odd)) (buses odd)

structure CoreWiring (p : Parameters) (x : Nat → Input)
    (buses : Nat → Bool → TV) (child : Nat → BiplexCoreFamily.Input) : Prop where
  sync : ∀ t, (child t).sync = (x t).sync
  shift : ∀ t, (child t).shift = (x t).shift
  pol1 : ∀ t, (child t).pol1 = (buses t false).bits
  pol2 : ∀ t, (child t).pol2 = (buses t true).bits
  enable : ∀ t, (child t).enable = (x t).enable

def WireWord (c : Config) (input : Option BiplexCoreFamily.PackedWord)
    (output : ReorderFamily.Word) : Prop :=
  output.signed = false ∧ output.binaryPoint = 0 ∧
    match input with
    | none => output.bits = 0 ∧ output.width = 2 * c.unscr.lanes * c.unscr.width
    | some word => output.bits = word.bits ∧ output.width = word.width

structure UnscrWiring (c : Config) (core : BiplexCoreFamily.Trace)
    (child : Nat → BiRealUnscr2x.Input) : Prop where
  sync : ∀ t, (child t).sync = (core.values t).sync.getD false
  enable : ∀ t, (child t).en =
    if c.source.async then ((core.values t).valid.getD none).getD false else true
  even : ∀ t, WireWord c (core.values t).plus (child t).even
  odd : ∀ t, WireWord c (core.values t).minus (child t).odd

/-- Public field extraction is specified by metadata, quotient/remainder and
bit identity. A too-narrow child word has no value in the Lean slice model. -/
def ExpandedWord (p : Parameters) (input : Option ReorderFamily.Word)
    (lane : Nat) (output : Option TV) : Prop :=
  if lane < p.nInputs.toNat then
    match input with
    | none => output = none
    | some word =>
      if lane * (2 * (outputWidth p).toNat) + 2 * (outputWidth p).toNat ≤ word.width then
        ∃ value, output = some value ∧
          BusExpandFieldWord (outputLane p) (lane * (2 * (outputWidth p).toNat))
            (wordToTV word) value
      else output = none
  else output = none

structure PublicWiring (p : Parameters) (core : BiplexCoreFamily.Trace)
    (child : Nat → BiRealUnscr2x.Output lanes) (out : Nat → Output) : Prop where
  pols : ∀ t odd lane, ExpandedWord p
    (if odd then (child t).pol24 else (child t).pol13) lane ((out t).pols odd lane)
  sync : ∀ t, (out t).syncOut = (child t).syncOut
  overflow : ∀ t, (out t).overflow = (core.values t).overflow
  valid : ∀ t, (out t).dvalid = (child t).dvalid
  origins : ∀ t lane, (out t).origins lane = if lane < p.nInputs.toNat then
    (child t).origins.map (fun pair => (originLineage core lane pair.1, originLineage core lane pair.2))
    else none

theorem out_of_range_origins (p : Parameters) {core : BiplexCoreFamily.Trace}
    {child : Nat → BiRealUnscr2x.Output lanes} {out : Nat → Output}
    (wiring : PublicWiring p core child out) (t lane : Nat) (outside : p.nInputs.toNat ≤ lane) :
    (out t).origins lane = none := by
  rw [wiring.origins, if_neg (Nat.not_lt.mpr outside)]

def FamilyContract (c : Config) (environment : BiplexCoreFamily.Environment c.core.stages)
    (x : Nat → Input) (wire : Nat → TV) (ei oi : Nat → ReorderFamily.Word) (out : Nat → Output) : Prop :=
  StageOneFits c.source ∧ ShiftDriverFits c.source x wire ∧
  ∃ (pairs : Nat → Bool → Nat → TV) (buses : Nat → Bool → TV)
    (coreIn : Nat → BiplexCoreFamily.Input) (core : BiplexCoreFamily.Trace)
    (unscrIn : Nat → BiRealUnscr2x.Input) (unscr : BiRealUnscr2x.Wires c.unscr),
    (∀ t, InputPacking c.source (x t) (pairs t) (buses t)) ∧
    CoreWiring c.source x buses coreIn ∧
    BiplexCoreFamily.FamilyContract c.core environment coreIn core ∧
    UnscrWiring c core unscrIn ∧
    BiRealUnscr2x.FamilyContract c.unscr unscrIn ei oi unscr ∧
    PublicWiring c.source core unscr.output out

/-- At the zero-based offset of any dynamic stage, the physical Boolean Slice
delivers the corresponding bit of the modeled shift code. -/
theorem dynamic_shift_slice (p : Parameters) (x : Nat → Input) (wire : Nat → TV)
    (driver : ShiftDriverFits p x wire) (dynamic : p.hardcodeShifts = false)
    (t bit : Nat) (inRange : bit < p.fftSize.toNat) :
    (Prim.sliceL 1 (bit : Int) true false).evalComb [wire t] =
      some ⟨{ w := 1, bool := true }, (x t).shift / 2 ^ bit % 2⟩ := by
  obtain ⟨width, agree⟩ := driver t
  have valid : 0 ≤ (bit : Int) ∧ (bit : Int) + 1 ≤ ((wire t).ty.w : Int) ∧
      (¬ true = true ∨ (1 : Nat) = 1) := ⟨by omega, by omega, Or.inr rfl⟩
  change (if 0 ≤ (bit : Int) ∧ (bit : Int) + 1 ≤ ((wire t).ty.w : Int) ∧
      (¬ true = true ∨ (1 : Nat) = 1) then
    some (⟨{ w := 1, bool := true }, (wire t).bits / 2 ^ bit % 2⟩ : TV) else none) = _
  rw [if_pos valid]
  have low (code : Nat) : (code % 2 ^ p.fftSize.toNat) / 2 ^ bit % 2 = code / 2 ^ bit % 2 := by
    have split : p.fftSize.toNat = bit + (p.fftSize.toNat - bit) := by omega
    have divides : 2 ^ (1 : Nat) ∣ (2 : Nat) ^ (p.fftSize.toNat - bit) :=
      Nat.pow_dvd_pow 2 (by omega)
    rw [split, Nat.pow_add, Nat.mod_mul_right_div_self]
    exact Nat.mod_mod_of_dvd _ divides
  have sampled := congrArg (fun code : Nat => code / 2 ^ bit % 2) (agree dynamic)
  exact congrArg (fun b => some (⟨{ w := 1, bool := true }, b⟩ : TV))
    (by simpa only [low] using sampled)

theorem input_index_bound (n lane : Nat) (odd imaginary : Bool) (h : lane < n) :
    inputIndex lane odd imaginary < 4 * n := by
  cases odd <;> cases imaginary <;> simp [inputIndex] <;> omega

theorem input_identity_injective (lane other : Nat) (odd imaginary odd' imaginary' : Bool)
    (h : inputIndex lane odd imaginary = inputIndex other odd' imaginary') :
    lane = other ∧ odd = odd' ∧ imaginary = imaginary' := by
  cases odd <;> cases imaginary <;> cases odd' <;> cases imaginary' <;>
    simp_all [inputIndex] <;> omega

theorem pair_word_contract (p : Parameters) (x : Nat → Input)
    (width : 0 < p.inputBitWidth) (legal : LegalInput p x)
    (t lane : Nat) (odd : Bool) (hl : lane < p.nInputs.toNat) :
    RiToCWord (realWord p (x t) (inputIndex lane odd false))
      (realWord p (x t) (inputIndex lane odd true)) (pairWord p (x t) lane odd) := by
  have hw : 0 < p.inputBitWidth.toNat := by omega
  exact riToC_word_pack _ _
    ⟨hw, legal t _ (input_index_bound _ _ _ _ hl)⟩
    ⟨hw, legal t _ (input_index_bound _ _ _ _ hl)⟩

theorem input_packing_contract (p : Parameters) (x : Nat → Input)
    (width : 0 < p.inputBitWidth) (legal : LegalInput p x) (t : Nat) :
    InputPacking p (x t) (fun odd lane => pairWord p (x t) lane odd)
      (packedInput p (x t)) := by
  refine ⟨fun odd lane hl => pair_word_contract p x width legal t lane odd hl, ?_⟩
  intro odd
  apply busCreate_word_pack
  intro value hv
  obtain ⟨lane, hl, rfl⟩ := List.mem_map.mp hv
  have h := pair_word_contract p x width legal t lane odd (List.mem_range.mp hl)
  have hw : 0 < p.inputBitWidth.toNat := by omega
  exact ⟨by simp [pairWord]; omega, h.2.1⟩

theorem core_word_contract (c : Config) (word : Option BiplexCoreFamily.PackedWord) :
    WireWord c word (coreWord c word) := by
  cases word <;> simp [WireWord, coreWord, BiRealUnscr2x.zeroBus]

theorem output_lane_valid (p : Parameters) (width : 0 < outputWidth p) :
    (outputLane p).Valid := by
  have hw : 0 < (outputWidth p).toNat := by omega
  simp [outputLane, BusExpandMixedLane.Valid, hw]

theorem output_lanes_valid (p : Parameters) (width : 0 < outputWidth p) :
    ∀ lane ∈ outputLanes p, lane.Valid := by
  intro lane hl
  have he : lane = outputLane p := (List.mem_replicate.mp hl).2
  rw [he]
  exact output_lane_valid p width

theorem output_lane_at (p : Parameters) (lane : Nat) (hl : lane < p.nInputs.toNat) :
    busExpandMixedLane (outputLanes p) lane = outputLane p := by
  simp [busExpandMixedLane, outputLanes, hl]

theorem output_lane_offset (p : Parameters) (lane : Nat) (hl : lane < p.nInputs.toNat) :
    busExpandMixedOffset (outputLanes p) lane = lane * (2 * (outputWidth p).toNat) := by
  simp [busExpandMixedOffset, busExpandMixedWidths, outputLanes, outputLane,
    Nat.min_eq_left (Nat.le_of_lt hl)]

theorem output_expansion_contract (p : Parameters) (width : 0 < outputWidth p)
    (word : Option ReorderFamily.Word) (lane : Nat) :
    ExpandedWord p word lane (expandLane p word lane) := by
  by_cases hl : lane < p.nInputs.toNat
  · rw [expandLane, if_pos hl, busExpand_cycle_independent (outputLanes p) lane
      (by simpa [outputLanes] using hl) (output_lanes_valid p width),
      output_lane_at p lane hl, output_lane_offset p lane hl]
    cases word with
    | none => simp [ExpandedWord, hl, busExpandFieldSample, outputLane]
    | some word =>
      by_cases hb : lane * (2 * (outputWidth p).toNat) + 2 * (outputWidth p).toNat ≤ word.width
      · simp only [ExpandedWord, if_pos hl, if_pos hb]
        refine ⟨_, ?_, busExpand_field_word _ _ _⟩
        simp [busExpandFieldSample, outputLane, wordToTV, hb, BusExpandMixedKind.kept]
      · simp [ExpandedWord, hl, hb, busExpandFieldSample, outputLane, wordToTV]
  · simp [ExpandedWord, expandLane, hl]

/-- Composition on the full-width first-stage domain. External drivers of the
inherited real ports supply exactly the configured physical width and the
signed binary-point encoding for real samples. LegalInput bounds their codes.
ShiftDriverFits supplies every stage interval and, in dynamic mode, its sampled bit.
The environment supplies primitive/coefficient data and two initial memories. -/
theorem family_contract (c : Config)
    (environment : BiplexCoreFamily.Environment c.core.stages)
    (x : Nat → Input) (legal : LegalInput c.source x)
    (wire : Nat → TV) (driver : ShiftDriverFits c.source x wire)
    (ei oi : Nat → ReorderFamily.Word) :
    FamilyContract c environment x wire ei oi (execution c environment x ei oi) := by
  refine ⟨c.stage_one_fits, driver, (fun t odd lane => pairWord c.source (x t) lane odd),
    (fun t => packedInput c.source (x t)), coreInput c.source x,
    coreTrace c environment x, unscrInput c (coreTrace c environment x),
    BiRealUnscr2x.executionWires c.unscr (unscrInput c (coreTrace c environment x)) ei oi,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact input_packing_contract c.source x c.input_width_positive legal
  · exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · exact BiplexCoreFamily.family_contract c.core environment (coreInput c.source x)
  · exact ⟨fun _ => rfl, fun _ => rfl,
      fun t => core_word_contract c _, fun t => core_word_contract c _⟩
  · exact BiRealUnscr2x.resolved_family_contract (unscrParameters c.source) c.unscr
      c.unscrResolved _ ei oi
  · refine ⟨?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
    intro t odd lane
    exact output_expansion_contract c.source c.drawing.outputPositive _ lane

theorem resolved_family_contract (p : Parameters) (c : Config)
    (resolved : resolve p = .ready c)
    (environment : BiplexCoreFamily.Environment c.core.stages)
    (x : Nat → Input) (legal : LegalInput c.source x)
    (wire : Nat → TV) (driver : ShiftDriverFits c.source x wire)
    (ei oi : Nat → ReorderFamily.Word) :
    resolve p = .ready c ∧ FamilyContract c environment x wire ei oi (execution c environment x ei oi) :=
  ⟨resolved, family_contract c environment x legal wire driver ei oi⟩

/-- Exact physical-clock valid delay from the core output, with the source's
two distinct clocks retained. The theorem does not pretend overflow is retimed. -/
theorem async_valid_delivery (c : Config) (asynchronous : c.source.async = true)
    (environment : BiplexCoreFamily.Environment c.core.stages) (x : Nat → Input)
    (ei oi : Nat → ReorderFamily.Word) (s : Nat) :
    (execution c environment x ei oi
      (s + ReorderFamily.outputDelay c.unscr.even + BiRealUnscr2x.latency c.unscr)).dvalid =
      some ((((coreTrace c environment x).values s).valid.getD none).getD false) := by
  have ha : c.unscr.async = true := c.unscr_async.trans asynchronous
  have h := BiRealUnscr2x.async_valid_delivery c.unscr ha
    (unscrInput c (coreTrace c environment x)) ei oi s
  simpa [execution, observe, unscrInput, asynchronous] using h

theorem synchronous_no_valid_port (c : Config) (synchronous : c.source.async = false)
    (environment : BiplexCoreFamily.Environment c.core.stages) (x : Nat → Input)
    (ei oi : Nat → ReorderFamily.Word) (t : Nat) :
    (execution c environment x ei oi t).dvalid = none := by
  exact BiRealUnscr2x.synchronous_no_dvalid c.unscr (c.unscr_async.trans synchronous)
    (unscrInput c (coreTrace c environment x)) ei oi t

theorem pair_input_distinguishes_ports (lane : Nat) :
    inputIndex lane false false = 4 * lane ∧
    inputIndex lane false true = 4 * lane + 1 ∧
    inputIndex lane true false = 4 * lane + 2 ∧
    inputIndex lane true true = 4 * lane + 3 := by simp [inputIndex, Nat.add_assoc]

theorem root_lineage_distinguishes_public_inputs (lane t : Nat) :
    publicLineage lane (.input t false) = .input t (4 * lane) (4 * lane + 1) ∧
    publicLineage lane (.input t true) = .input t (4 * lane + 2) (4 * lane + 3) := by
  simp [publicLineage, inputIndex, Nat.add_assoc]

theorem absent_core_is_not_a_live_origin (core : BiplexCoreFamily.Trace)
    (lane clock : Nat) (odd : Bool)
    (absent : BiplexCoreFamily.selectedWord (core.values clock) odd = none) :
    originLineage core lane (some (odd, clock)) = .absentCore clock odd := by
  simp [originLineage, absent]

theorem packed_output_lane_fits (c : Config)
    (values : Fin c.unscr.lanes → HilbertFamily.Complex Int)
    (lane : Nat) (hl : lane < c.source.nInputs.toNat) :
    lane * (2 * (outputWidth c.source).toNat) + 2 * (outputWidth c.source).toNat ≤
      (BiRealUnscr2x.packWord c.unscr values).width := by
  change lane * (2 * (outputWidth c.source).toNat) +
    2 * (outputWidth c.source).toNat ≤ 2 * c.unscr.lanes * c.unscr.width
  rw [c.unscr_lanes, c.unscr_width]
  calc
    lane * (2 * (outputWidth c.source).toNat) + 2 * (outputWidth c.source).toNat =
        (lane + 1) * (2 * (outputWidth c.source).toNat) := by
      simp only [Nat.add_mul, Nat.one_mul]
    _ ≤ c.source.nInputs.toNat * (2 * (outputWidth c.source).toNat) :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hl)
    _ = 2 * c.source.nInputs.toNat * (outputWidth c.source).toNat := by
      ac_rfl

/-- Every configured lane fits a packed Hilbert bus. The independent field
relation includes the exact quotient, remainder and per-bit extraction law. -/
theorem packed_output_lane_present (c : Config)
    (values : Fin c.unscr.lanes → HilbertFamily.Complex Int)
    (lane : Nat) (hl : lane < c.source.nInputs.toNat) :
    ∃ word,
      expandLane c.source (some (BiRealUnscr2x.packWord c.unscr values)) lane = some word ∧
      BusExpandFieldWord (outputLane c.source) (lane * (2 * (outputWidth c.source).toNat))
        (wordToTV (BiRealUnscr2x.packWord c.unscr values)) word := by
  have h := output_expansion_contract c.source c.drawing.outputPositive
    (some (BiRealUnscr2x.packWord c.unscr values)) lane
  simpa only [ExpandedWord, if_pos hl, if_pos (packed_output_lane_fits c values lane hl)] using h

/-- Child numerical presence directly reaches each public polarization output;
the parent adds no register, gating or clock offset. -/
theorem present_data_public_pol (c : Config)
    (environment : BiplexCoreFamily.Environment c.core.stages) (x : Nat → Input)
    (ei oi : Nat → ReorderFamily.Word) (t : Nat)
    (value : HilbertFamily.Outputs Int c.unscr.lanes)
    (present : (BiRealUnscr2x.run c.unscr (unscrInput c (coreTrace c environment x)) ei oi t).data =
      some value) (odd : Bool) (lane : Nat) :
    (execution c environment x ei oi t).pols odd lane =
      expandLane c.source
        (some (BiRealUnscr2x.packWord c.unscr (if odd then value.odd else value.even))) lane := by
  cases odd
  · change expandLane c.source
      (((BiRealUnscr2x.run c.unscr (unscrInput c (coreTrace c environment x)) ei oi t).data).map
        (fun out => BiRealUnscr2x.packWord c.unscr out.even)) lane = _
    rw [present]
    rfl
  · change expandLane c.source
      (((BiRealUnscr2x.run c.unscr (unscrInput c (coreTrace c environment x)) ei oi t).data).map
        (fun out => BiRealUnscr2x.packWord c.unscr out.odd)) lane = _
    rw [present]
    rfl

/-- No assumption about the child's result range is added: actual child
execution refines the accepted fixed Hilbert formula. -/
theorem present_data_formula (c : Config)
    (environment : BiplexCoreFamily.Environment c.core.stages) (x : Nat → Input)
    (ei oi : Nat → ReorderFamily.Word) (t : Nat)
    (value : HilbertFamily.Outputs Int c.unscr.lanes)
    (present : (BiRealUnscr2x.run c.unscr (unscrInput c (coreTrace c environment x)) ei oi t).data =
      some value) :
    ∃ pair : BiRealUnscr2x.BusEvent × BiRealUnscr2x.BusEvent,
      value = BiRealUnscr2x.formula c.unscr pair := by
  let even := BiRealUnscr2x.evenOutput c.unscr (unscrInput c (coreTrace c environment x)) ei
  let odd := BiRealUnscr2x.oddOutput c.unscr (unscrInput c (coreTrace c environment x)) oi
  have hn : c.unscr.lanes ≠ 0 := Nat.ne_of_gt c.lanes_positive
  have hs : (BiRealUnscr2x.parentSpec c.unscr even odd t).data = some value :=
    (BiRealUnscr2x.parent_data_refines c.unscr hn even odd t).symm.trans present
  change BiRealUnscr2x.dataSpec c.unscr even odd t = some value at hs
  simp only [BiRealUnscr2x.dataSpec, if_neg hn] at hs
  cases hpair : BiRealUnscr2x.clockOptionDelay (BiRealUnscr2x.latency c.unscr)
      (BiRealUnscr2x.pairSpec c.unscr even odd) t with
  | none => simp only [hpair, Option.map_none, reduceCtorEq] at hs
  | some pair =>
    simp only [hpair, Option.map_some, Option.some.injEq] at hs
    exact ⟨pair, hs.symm⟩

/-- The packed child buses have canonical unsigned metadata and the complete
signed complex payload is recovered in its original MSB-first lane order. -/
theorem present_data_packing (c : Config)
    (environment : BiplexCoreFamily.Environment c.core.stages) (x : Nat → Input)
    (ei oi : Nat → ReorderFamily.Word) (t : Nat)
    (value : HilbertFamily.Outputs Int c.unscr.lanes)
    (present : (BiRealUnscr2x.run c.unscr (unscrInput c (coreTrace c environment x)) ei oi t).data =
      some value) :
    BiRealUnscr2x.CanonicalWord c.unscr (BiRealUnscr2x.packWord c.unscr value.even) ∧
    BiRealUnscr2x.CanonicalWord c.unscr (BiRealUnscr2x.packWord c.unscr value.odd) ∧
    BiRealUnscr2x.unpackComplex c.unscr.width c.unscr.lanes
        (BiRealUnscr2x.packWord c.unscr value.even).bits = List.ofFn value.even ∧
    BiRealUnscr2x.unpackComplex c.unscr.width c.unscr.lanes
        (BiRealUnscr2x.packWord c.unscr value.odd).bits = List.ofFn value.odd := by
  obtain ⟨pair, rfl⟩ := present_data_formula c environment x ei oi t value present
  exact BiRealUnscr2x.formula_packing c.unscr c.width_positive pair

/-- Presence, exact field extraction and finite-width metadata at every public
lane. This lifts arbitrary child service-production theorems to the real public
ports without mistaking startup or zero substitution for live input ancestry. -/
theorem present_data_public_lanes (c : Config)
    (environment : BiplexCoreFamily.Environment c.core.stages) (x : Nat → Input)
    (ei oi : Nat → ReorderFamily.Word) (t : Nat)
    (value : HilbertFamily.Outputs Int c.unscr.lanes)
    (present : (BiRealUnscr2x.run c.unscr (unscrInput c (coreTrace c environment x)) ei oi t).data =
      some value) (odd : Bool) (lane : Nat) (hl : lane < c.source.nInputs.toNat) :
    ∃ word,
      (execution c environment x ei oi t).pols odd lane = some word ∧
      BusExpandFieldWord (outputLane c.source) (lane * (2 * (outputWidth c.source).toNat))
        (wordToTV (BiRealUnscr2x.packWord c.unscr (if odd then value.odd else value.even))) word ∧
      word.ty.w = 2 * c.unscr.width ∧ word.ty.arith = .unsigned ∧
      word.ty.bp = 0 ∧ word.ty.bool = false ∧ word.bits < 2 ^ (2 * c.unscr.width) := by
  obtain ⟨word, hp, hf⟩ := packed_output_lane_present c
    (if odd then value.odd else value.even) lane hl
  have hm := busExpand_field_metadata (outputLane c.source)
    (output_lane_valid c.source c.drawing.outputPositive) _ _ word hf
  refine ⟨word, ?_, hf, ?_, ?_, ?_, ?_, ?_⟩
  · rw [present_data_public_pol c environment x ei oi t value present odd lane]
    exact hp
  · simpa only [outputLane, c.unscr_width] using hm.1
  · simpa only [outputLane, reduceCtorEq, if_false] using hm.2.2.2.1
  · exact hm.2.1
  · simpa only [outputLane, reduceCtorEq, decide_false] using hm.2.2.1
  · simpa only [hm.1, outputLane, c.unscr_width] using hm.2.2.2.2

/-- The stateless real/imaginary specialization agrees with the existing
six-node Netlist runner at every clock of every sufficiently long prefix. -/
theorem pair_netlist_run (p : Parameters) (x : Nat → Input)
    (lane : Nat) (odd : Bool) (T t : Nat) (ht : t ≤ T) :
    (((riToC.run
      #[(List.range (T+1)).toArray.map (fun k => some (realWord p (x k) (inputIndex lane odd false))),
        (List.range (T+1)).toArray.map (fun k => some (realWord p (x k) (inputIndex lane odd true)))]
      T)[0]?.bind (·[t]?)).getD none) = some (pairWord p (x t) lane odd) := by
  have h := riToC_history
    (fun k => some (realWord p (x k) (inputIndex lane odd false)))
    (fun k => some (realWord p (x k) (inputIndex lane odd true))) T t ht
  simpa [RiToCSample, realWord, pairWord] using h

theorem bus_netlist_sem (p : Parameters) (positive : 0 < p.nInputs)
    (x : Nat → Input) (odd : Bool) (fuel T t : Nat) (ht : t ≤ T) :
    ((Netlist.sem fuel (busCreate p.nInputs.toNat)
      ((List.range p.nInputs.toNat).toArray.map (fun lane =>
        (List.range (T+1)).toArray.map (fun k => some (pairWord p (x k) lane odd))))
      T)[0]?.bind (·[t]?)).getD none = some (packedInput p (x t) odd) := by
  have hn : 0 < p.nInputs.toNat := by omega
  have h := busCreate_sem_value p.nInputs.toNat hn fuel T t
    ((List.range p.nInputs.toNat).toArray.map (fun lane =>
      (List.range (T+1)).toArray.map (fun k => some (pairWord p (x k) lane odd))))
    (fun lane => pairWord p (x t) lane odd) ht
    (by intro lane hl; simp [hl, show t < T+1 by omega])
  simpa [packedInput, packFields, pairWords, List.map_map, Function.comp_def] using h

theorem output_netlist_sem (p : Parameters) (lanes : 0 < p.nInputs) (width : 0 < outputWidth p)
    (fuel T : Nat) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (busExpand ⟨true, p.nInputs.toNat, [(2 * (outputWidth p).toNat : Nat)],
      [0], [0]⟩) ins T =
      busExpandLaneStreams (List.replicate p.nInputs.toNat ⟨2 * (outputWidth p).toNat, 0, false⟩) ins T :=
  busExpandEqual_sem p.nInputs.toNat (2 * (outputWidth p).toNat) 0 false
    (by omega) (by omega) (by omega) fuel T ins

/-- The equal-size runner and the parent's public observation use the same
slice and reinterpret operations, including their behavior on short inputs. -/
theorem equal_lane_cycle_agrees (p : Parameters) (lane : Nat) (hl : lane < p.nInputs.toNat)
    (word : Option ReorderFamily.Word) :
    busExpandLaneCycle (List.replicate p.nInputs.toNat ⟨2 * (outputWidth p).toNat, 0, false⟩)
      lane (word.map wordToTV) = expandLane p word lane := by
  cases word <;>
    simp [expandLane, hl, busExpandLaneCycle, busExpandMixedCycle, output_lane_at p lane hl,
      output_lane_offset p lane hl, busExpandOffset, busExpandWidths, outputLane,
      BusExpandMixedKind.kept, Nat.min_eq_left (Nat.le_of_lt hl)]

/-! Canonical accepted-child interface, retaining the exact hard growth cap. -/
theorem stage_growth_successor (p : BiplexCoreFamily.Parameters) (i : Nat) :
    BiplexCoreFamily.stageWidth p i + (if BiplexCoreFamily.stageGrowth p i then 1 else 0) =
      BiplexCoreFamily.stageWidth p (i+1) := by
  exact BiplexCoreFamily.growth_step p i

theorem resolved_stage_output_width {p : BiplexCoreFamily.Parameters} {index : Nat}
    {stage : BiplexCoreFamily.StageConfig}
    (ready : BiplexCoreFamily.ReadyAt p index stage) (fixed : p.floating = false) :
    Casper.ButterflyDirectFamily.publicBusWidth stage.butterfly =
      (2 * p.nInputs * BiplexCoreFamily.stageWidth p (index+1)).toNat := by
  obtain ⟨bram, downshift, _, _, ready⟩ := ready
  have stageSource := FftStageNFamily.resolve_source _ _ ready
  have butterflySource := Casper.ButterflyDirectFamily.resolve_source _ _ stage.bfReady
  unfold Casper.ButterflyDirectFamily.publicBusWidth Casper.ButterflyDirectFamily.outputBusWidth
    Casper.ButterflyDirectFamily.outputComponentWidth Casper.ButterflyDirectFamily.fixedOutputWidth
  rw [butterflySource, stageSource]
  simp only [FftStageNFamily.butterflyParameters, FftStageNFamily.effectiveWidth, BiplexCoreFamily.stageParameters,
    fixed, Bool.false_eq_true, ite_false]
  rw [stage_growth_successor]

theorem planned_last_output_width {p : BiplexCoreFamily.Parameters} {indices stages}
    (planning : BiplexCoreFamily.Planned p indices stages) (nonempty : stages ≠ [])
    (fixed : p.floating = false) :
    ∃ index, indices.getLast? = some index ∧ BiplexCoreFamily.lastDataWidth stages =
      (2 * p.nInputs * BiplexCoreFamily.stageWidth p (index+1)).toNat := by
  induction planning with
  | nil => exact False.elim (nonempty rfl)
  | @cons index indices stage stages first rest ih =>
      cases rest with
      | nil => exact ⟨index, rfl, resolved_stage_output_width first fixed⟩
      | cons next tail =>
          obtain ⟨last, hlast, width⟩ := ih (by simp)
          exact ⟨last, hlast, width⟩

theorem core_output_width (c : Config) :
    BiplexCoreFamily.lastDataWidth c.core.stages = 2 * c.unscr.lanes * c.unscr.width := by
  have nonempty : c.core.stages ≠ [] := by
    intro empty
    have count := c.core.at_least_two_stages
    simp [empty] at count
  have fixed : c.core.source.floating = false := by rw [c.core_source]; rfl
  obtain ⟨index, last, width⟩ := planned_last_output_width c.core.planning nonempty fixed
  have positive : 0 < c.core.source.fftSize.toNat := by
    have size := c.core.sizeLowerBound
    omega
  rw [List.getLast?_range, if_neg (Nat.ne_of_gt positive)] at last
  have lastEq := Option.some.inj last
  have indexEq : index + 1 = c.core.source.fftSize.toNat := by omega
  rw [indexEq] at width
  have finalWidth : BiplexCoreFamily.stageWidth c.core.source c.core.source.fftSize.toNat =
      outputWidth c.source := by
    rw [c.core_source]
    have size : (c.source.fftSize.toNat : Int) = c.source.fftSize := by
      have positive := c.drawing.fftPositive
      omega
    cases growth : c.source.bitgrowth <;>
      simp [BiplexCoreFamily.stageWidth, coreParameters,
        show BiplexCoreFamily.libraryDefaults.floating = false from rfl, outputWidth, growth, size]
    omega
  rw [width, finalWidth, c.core_lanes, c.unscr_lanes, c.unscr_width]
  rw [Int.toNat_mul (show 0 ≤ 2*c.source.nInputs by have := c.drawing.lanesPositive; omega)
    (show 0 ≤ outputWidth c.source by have := c.drawing.outputPositive; omega)]
  rw [Int.toNat_mul (show (0:Int) ≤ 2 by decide)
    (show 0 ≤ c.source.nInputs by have := c.drawing.lanesPositive; omega)]
  rfl

theorem core_words_canonical (c : Config)
    (environment : BiplexCoreFamily.Environment c.core.stages) (x : Nat → Input) (t : Nat) :
    BiRealUnscr2x.CanonicalWord c.unscr
        (coreWord c ((coreTrace c environment x).values t).plus) ∧
      BiRealUnscr2x.CanonicalWord c.unscr
        (coreWord c ((coreTrace c environment x).values t).minus) := by
  constructor
  · cases present : ((coreTrace c environment x).values t).plus with
    | none => exact BiRealUnscr2x.canonical_zero c.unscr
    | some word =>
        have shape := (BiplexCoreFamily.public_data_shape c.core environment
          (coreInput c.source x) t word).1 present
        refine ⟨shape.1.trans (core_output_width c), rfl, rfl, ?_⟩
        simpa only [coreWord, core_output_width c] using shape.2
  · cases present : ((coreTrace c environment x).values t).minus with
    | none => exact BiRealUnscr2x.canonical_zero c.unscr
    | some word =>
        have shape := (BiplexCoreFamily.public_data_shape c.core environment
          (coreInput c.source x) t word).2 present
        refine ⟨shape.1.trans (core_output_width c), rfl, rfl, ?_⟩
        simpa only [coreWord, core_output_width c] using shape.2

theorem child_interface_canonical (c : Config)
    (environment : BiplexCoreFamily.Environment c.core.stages) (x : Nat → Input)
    (ei oi : Nat → ReorderFamily.Word)
    (initial : ∀ address, BiRealUnscr2x.CanonicalWord c.unscr (ei address) ∧
      BiRealUnscr2x.CanonicalWord c.unscr (oi address)) :
    BiRealUnscr2x.CanonicalInputs c.unscr (unscrInput c (coreTrace c environment x)) ei oi :=
  ⟨core_words_canonical c environment x, initial⟩

/-- Exact real selector values after a successful binary64 round trip.
Only equality with 0, 1 or 2 affects the generated multiplier decisions.
The raw values remain separate for cache equality. -/
structure Selectors where
  mult : List Rat
  shifts : List Rat
  deriving DecidableEq

def multCode (x : Rat) : Int :=
  if x = 0 then 0 else if x = 1 then 1 else if x = 2 then 2 else -1

def shiftCode (x : Rat) : Int := if x = 1 then 1 else 0

def decoded (p : Parameters) (s : Selectors) : Parameters :=
  { p with multSpec := s.mult.map multCode, shiftSchedule := s.shifts.map shiftCode }

def selectorKey (s : Selectors) : Nat × Nat × Selectors := (3, 1, s)

def cacheHit (old : Nat × Nat × Selectors) (s : Selectors) (otherMatch : Bool) : Bool :=
  otherMatch && decide (old = selectorKey s)

theorem selector_cache_exact (version draw : Nat) (old s : Selectors) (other : Bool) :
    cacheHit (version, draw, old) s other = true ↔
      other = true ∧ version = 3 ∧ draw = 1 ∧ old.mult = s.mult ∧ old.shifts = s.shifts := by
  cases old
  cases s
  simp [cacheHit, selectorKey]

theorem mult_code_exact (x : Rat) :
    (multCode x = 0 ↔ x = 0) ∧ (multCode x = 1 ↔ x = 1) ∧
    (multCode x = 2 ↔ x = 2) ∧ (multCode x = -1 ↔ x ≠ 0 ∧ x ≠ 1 ∧ x ≠ 2) := by
  unfold multCode
  split_ifs <;> simp_all

theorem selector_transmission (p : Parameters) (s : Selectors) (i : Nat) (x : Rat)
    (hs : s.shifts[i]? = some x) :
    (coreParameters (decoded p s)).multSpec =
      BiplexCoreFamily.normalizeMultiplierSpec p.fftSize.toNat (s.mult.map multCode) ∧
    BiplexCoreFamily.shiftChoice (coreParameters (decoded p s)) i =
      some (p.hardcodeShifts && decide (x = 1)) := by
  refine ⟨rfl, ?_⟩
  cases h : p.hardcodeShifts <;>
    simp [BiplexCoreFamily.shiftChoice, coreParameters, decoded, h, hs, shiftCode]

open Casper.ButterflyDirectFamily in
def editedChildren (p : Parameters) (core unscr : EditorState)
    (oldCore : BiplexCoreFamily.Parameters) (oldUnscr : Casper.BiRealUnscr2x.Parameters) :=
  (applyChildEdit { core with parentHit := p.cached } oldCore (coreParameters p) (coreParameters p),
   applyChildEdit { unscr with parentHit := p.cached } oldUnscr (unscrParameters p) (unscrParameters p))

open Casper.ButterflyDirectFamily in
theorem independent_child_edits (p : Parameters) (core unscr : EditorState)
    (oldCore : BiplexCoreFamily.Parameters) (oldUnscr : Casper.BiRealUnscr2x.Parameters) :
    editedChildren p core unscr oldCore oldUnscr =
    (if p.cached || (core.childPresent && (core.libraryMatch || core.forceReuse) && core.childHit)
     then oldCore else coreParameters p,
     if p.cached || (unscr.childPresent && (unscr.libraryMatch || unscr.forceReuse) && unscr.childHit)
     then oldUnscr else unscrParameters p) := by
  simp only [editedChildren, cache_paths, ite_self]
  rfl


theorem selector_change_forces_redraw (p : Parameters) (version draw : Nat)
    (old s : Selectors) (other : Bool) (change : old ≠ s ∨ draw ≠ 1 ∨ version ≠ 3)
    (hc : p.cached = cacheHit (version, draw, old) s other) :
    resolve p ≠ .unchanged := by
  have miss : p.cached = false := by
    rw [hc]
    cases old
    cases s
    simp [cacheHit, selectorKey] at *
    grind
  exact cache_miss_active p miss

theorem wrapper_reorder_alignment (c : Config) :
    ReorderFamily.outputDelay c.unscr.even = ReorderFamily.outputDelay c.unscr.odd :=
  BiRealUnscr2x.child_delays_always_equal _ _ c.unscrResolved

open Casper.BiRealUnscr2x in
theorem wrapper_fixed_full_scale_half_difference (c : Config) (pair : BusEvent × BusEvent)
    (i : Fin c.unscr.lanes) :
    let h := HilbertFamily.halfRange (c.unscr.width - 1)
    let a := decodeBus c.unscr pair.1.word i
    let b := decodeBus c.unscr pair.2.word i
    (b.re - a.re = 2 * h - 1 → ((formula c.unscr pair).odd i).im = h - 1) ∧
    (a.im - b.im = 2 * h - 1 → ((formula c.unscr pair).even i).im = h - 1) :=
  formula_saturates_positive_endpoint c.unscr pair i

theorem every_stage_memory (c : Config) (stage : FftStageNFamily.Config)
    (h : stage ∈ c.core.stages) :
    ∃ i < c.source.fftSize.toNat,
      (FftStageNFamily.effectiveBram stage.source = true ↔
        1 ≤ c.source.bramLatency ∧ BiplexCoreFamily.stageGap c.core.source i > c.source.delaysBitLimit ∧
        c.source.bramLatency < (2 ^ (BiplexCoreFamily.stageGap c.core.source i).toNat : Nat)) ∧
      (FftStageNFamily.effectiveBram stage.source = true →
        0 < FftStageNFamily.stageGap stage.source ∧
        (∃ width, FftStageNFamily.selectedLayout stage.source = some width) ∧
        (FftStageNFamily.delayDepth stage.source ≤ 131072 →
          FftStageNFamily.dataPathWidth stage.source ≤ 7344)) := by
  obtain ⟨i,hi,hr⟩ := c.core.stage_source stage h
  have hm := BiplexCoreFamily.ready_stage_bram _ _ _ hr
  rw [c.core_source] at hi hm ⊢
  exact ⟨i, hi, hm, BiplexCoreFamily.resolved_ram_layout stage⟩

open Casper.ButterflyDirectFamily in
theorem wrapper_resolved_error_and_round_even (c : Config) (stage : FftStageNFamily.Config)
    (_member : stage ∈ c.core.stages) (cv : BusConvertFamily.Configuration)
    (hc : stage.butterfly.converter = some cv) (l : BusConvertFamily.LaneConfig) (hl : l ∈ cv.lanes) :
    (stage.butterfly.source.overflow = "Error" ∨ stage.butterfly.source.overflow = "Flag as error" → l.overflow = .error) ∧
    (stage.butterfly.source.quantization = "Round  (unbiased: Even Values)" → l.quantization = .roundEven) :=
  BiplexCoreFamily.stage_resolved_error_and_round_even stage cv hc l hl

open Casper.ButterflyDirectFamily in
theorem wrapper_resolved_rounding_flag (c : Config) (stage : FftStageNFamily.Config)
    (_member : stage ∈ c.core.stages) (cv : BusConvertFamily.Configuration)
    (hc : stage.butterfly.converter = some cv) (input : BiplexCoreFamily.PackedWord)
    (pre : List BusConvertFamily.LaneConfig) (l : BusConvertFamily.LaneConfig)
    (post : List BusConvertFamily.LaneConfig) (layout : cv.lanes = pre ++ l :: post) :
    (numericConvert cv input).flags[pre.length]? = some true ↔
      ¬ ComplexConvert.InSignedRange l.nOut
        (ComplexConvert.requantize l.quantization
          (ComplexConvert.signedDecode l.nIn
            (sliceComponent input (pre.map (·.nIn)).sum l.nIn)) l.bpIn l.bpOut) :=
  BiplexCoreFamily.stage_resolved_rounding_flag stage cv hc input pre l post layout

open Casper.ButterflyDirectFamily in
theorem wrapper_generated_dsp48_adders (c : Config) (stage : FftStageNFamily.Config)
    (_member : stage ∈ c.core.stages) (h : stage.butterfly.source.dsp48Adders = true) :
    stage.butterfly.plus.implementation = "DSP48 core" ∧ stage.butterfly.minus.implementation = "DSP48 core" ∧
    stage.butterfly.plus.latency = 2 ∧ stage.butterfly.minus.latency = 2 :=
  BiplexCoreFamily.stage_generated_dsp48_adders stage h

open Casper.ButterflyDirectFamily in
theorem wrapper_delegated_converter_popups (c : Config) (stage : FftStageNFamily.Config)
    (_member : stage ∈ c.core.stages) (v : BusConvertFamily.Configuration)
    (hv : stage.butterfly.converter = some v) :
    v.of = true ∧ ∀ lane ∈ v.lanes,
      let q := BusConvertFamily.convertOfSentQuantizationLabel lane.quantization
      let o := BusConvertFamily.convertOfSentOverflowLabel lane.overflow
      q ∈ BusConvertFamily.convertOfQuantizationOptions ∧
      o ∈ BusConvertFamily.convertOfOverflowOptions ∧
      BusConvertFamily.convertOfNormalizedQuantization q =
        BusConvertFamily.parentQuantizationLabel lane.quantization ∧
      BusConvertFamily.convertOfNormalizedOverflow o =
        BusConvertFamily.vendorConvertOverflowLabel
          (BusConvertFamily.parentOverflowLabel lane.overflow) :=
  BiplexCoreFamily.stage_delegated_converter_popups stage v hv

open Casper.ButterflyDirectFamily Casper.TwiddleGeneralFamily in
theorem wrapper_delegated_general_error (c : Config) (stage : FftStageNFamily.Config)
    (_member : stage ∈ c.core.stages) (g : TwiddleGeneralFamily.Config)
    (hg : stage.butterfly.twiddle = .general g)
    (he : stage.butterfly.source.overflow = "Error" ∨ stage.butterfly.source.overflow = "Flag as error") :
    g.overflowCode = 2 ∧
    (stage.butterfly.source.floating = true → g.multiplier.parameters.overflow = .scalar 2) ∧
    (stage.butterfly.source.floating = false →
      ∃ v, g.converter = some v ∧
        (converterParameters g.source g.rounding 2).resolve = .ok (.circuit v)) :=
  BiplexCoreFamily.stage_delegated_general_error stage g hg he

open Casper.ButterflyDirectFamily Casper.TwiddleGeneralFamily in
theorem wrapper_delegated_shared_memory (c : Config) (stage : FftStageNFamily.Config)
    (_member : stage ∈ c.core.stages) (g : TwiddleGeneralFamily.Config)
    (hg : stage.butterfly.twiddle = .general g) (l : CoeffGenFamily.LookupConfig)
    (hl : g.coefficient = .lookup l) (plan : CoeffGenFamily.StoragePlan)
    (raw : Blocks.CosinFamily.RawConfig) (child : Blocks.CosinFamily.Config)
    (hr : Blocks.CosinFamily.resolveRaw raw = .active child)
    (hmode : l.mode = .cosin plan raw child hr) :
    (∃ mb, l.multipleBits = some mb ∧ plan = CoeffGenFamily.storagePlan
      (coefficientParameters (generalParameters stage.butterfly.source) g.rounding) l.analysis l.tableBits mb ∧
      raw = CoeffGenFamily.cosinRaw l.source l.tableBits mb plan) ∧
    plan.sharedNBrams = plan.sharedVolume / 18432 ∧
    (l.tableBits ≤ 6 → plan.decimatedNBrams = plan.sharedNBrams) :=
  BiplexCoreFamily.stage_delegated_shared_memory stage g hg l hl plan raw child hr hmode

open Casper.ButterflyDirectFamily Casper.TwiddleGeneralFamily in
theorem wrapper_delegated_wide_rom (c : Config) (stage : FftStageNFamily.Config)
    (_member : stage ∈ c.core.stages) (g : TwiddleGeneralFamily.Config)
    (hg : stage.butterfly.twiddle = .general g) :
    g.coefficient.source = coefficientParameters (generalParameters stage.butterfly.source) g.rounding ∧
    (∀ o, g.coefficient = .oscillator o → ∀ samples address,
      FeedbackOsc.physicalTable o.child samples address =
        FeedbackOsc.quantizedPair o.childParameters.nBits.toNat
          (samples (FeedbackOsc.burstIndex o.child address)) ∧
        FeedbackOsc.CodeFits o.childParameters.nBits.toNat
          (FeedbackOsc.physicalTable o.child samples address)) ∧
    (∀ l, g.coefficient = .lookup l →
      ∀ plan raw child (hr : Blocks.CosinFamily.resolveRaw raw = .active child),
      l.mode = .cosin plan raw child hr →
      ∀ (coeffs : Blocks.CosinFamily.Coefficients) (k : Fin (Blocks.CosinFamily.lookupDepth child)),
        child.tableBits ≠ 0 → Blocks.CosinFamily.paired child = true → child.format = .fixed →
        (Blocks.CosinFamily.generate child (Blocks.CosinFamily.constructedImages child coeffs)).rom[k.val]? =
          some (Blocks.CosinFamily.quantizeFixed child.width child.binaryPoint
            (Blocks.CosinFamily.dyadicRational (coeffs (Blocks.CosinFamily.coefficientRequest child false k.val))) *
            2^child.width + Blocks.CosinFamily.quantizeFixed child.width child.binaryPoint
            (Blocks.CosinFamily.dyadicRational (coeffs (Blocks.CosinFamily.coefficientRequest child true k.val))))) :=
  BiplexCoreFamily.stage_delegated_wide_rom stage g hg

end Casper.FftBiplexReal2x

namespace Casper.FftBiplexReal2x
namespace Simulink
open Casper.Simulink

open Casper.Blocks Casper.HW

variable (c : Config) (env : BiplexCoreFamily.Environment c.core.stages)
  (ei oi : Nat → ReorderFamily.Word)

def inputs : Ports :=
  join (bus (Fin (4 * c.source.nInputs.toNat)) (signedTy c.source.inputBitWidth.toNat (effectiveBinPt c.source)))
    (join (single (unsignedTy c.source.fftSize.toNat))
      (bus (PLift (c.source.async = true)) flagTy))

def outputs : Ports :=
  join (bus (Bool × Fin c.source.nInputs.toNat) (packed (2 * (outputWidth c.source).toNat)))
    (join (single (packed (BiplexCoreFamily.finalOverflowWidth
      c.core.source.nInputs.toNat c.core.stages))) (bus (PLift (c.source.async = true)) flagTy))

def encode (x : Casper.Simulink.Stream (inputs c)) (t : Nat) : Input :=
  { real := fun k => if h : k < 4 * c.source.nInputs.toNat then
      ((x t).data (.inl ⟨k, h⟩)).toNat else 0
    sync := (x t).sync
    shift := ((x t).data (.inr (.inl ()))).toNat
    enable := if h : c.source.async then (x t).data (.inr (.inr ⟨h⟩)) != 0 else true }

def decode (y : Output) : PortFrame (outputs c) :=
  ⟨fun i => BitVec.ofNat _ (Sum.elim
    (fun k : (Bool × Fin c.source.nInputs.toNat) => ((y.pols k.1 k.2).map TV.bits).getD 0)
    (Sum.elim (fun _ => (y.overflow.map (·.bits)).getD 0)
      (fun _ => (y.dvalid.getD false).toNat)) i), y.syncOut.getD false⟩

def block : SimulinkBlock (inputs c) (outputs c) :=
  ⟨fun x => decode c ∘ execution c env (encode c x) ei oi⟩

theorem spec (x : Casper.Simulink.Stream (inputs c)) :
    ∃ y, FamilyContract c env (encode c x) (fun t => (x t).tv (.inr (.inl ()))) ei oi y ∧
      (block c env ei oi).run x = decode c ∘ y := by
  have legal : LegalInput c.source (encode c x) := by
    intro t k hk
    simp only [encode, hk, ↓reduceDIte]
    exact ((x t).data (.inl ⟨k, hk⟩)).isLt
  exact ⟨_, family_contract c env (encode c x) legal _ (fun _ => ⟨le_rfl, fun _ => rfl⟩) ei oi, rfl⟩

end Simulink
end Casper.FftBiplexReal2x
