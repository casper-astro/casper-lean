import CasperLean.Blocks.PowerDsp48eModel
import CasperLean.Core.Ports

/-! Complete intended contract of the explicitly represented register circuit.
No statement below claims execution of MATLAB, System Generator or silicon.
The source package distinguishes author proof text from checked evidence. -/

namespace Casper.PowerDsp48e

theorem format_composed (c : Config) (hc : Supported c) (t : Nat) (x : Input) :
    formatOutput c (accumulate (multiply (realOperands c t x))
      (multiply (imagOperands c t x))) = specifiedOutput c t x := by
  change Output.mk
    (implementationValue c.width (realLane c.inputWidth c.width x.raw)
      (imagLane c.width x.raw))
    (2*c.width) (2*(c.width-1)) false t t = _
  rw [lanes_composed_value hc.1 (Nat.le_trans hc.2.1 (by decide : 18 ≤ 24))]
  rfl

/-- Arbitrary histories and unbounded time: all public bits, metadata and both
independently propagated event labels agree with the independent expression. -/
theorem sample_correct (c : Config) (hc : Supported c)
    (input : Nat → Option Input) (t : Nat) :
    sample c input t = specification c input t := by
  unfold sample observe
  rw [state_pipeline]
  change (history 4 (fun k x => accumulate (multiply (realOperands c k x))
    (multiply (imagOperands c k x))) input t).map (formatOutput c) = _
  rw [map_history]
  unfold history specification
  split_ifs
  · cases input (t-4) with
    | none => rfl
    | some x => exact congrArg some (format_composed c hc _ x)
  · rfl

theorem run_correct (c : Config) (hc : Supported c)
    (input : Nat → Option Input) (horizon : Nat) :
    run c input horizon = (List.range horizon).map (specification c input) := by
  simp only [run]
  congr 1
  funext t
  exact sample_correct c hc input t

theorem run_shape (c : Config) (input : Nat → Option Input) (horizon : Nat) :
    (run c input horizon).length = horizon := by simp [run]

theorem startup (c : Config) (hc : Supported c) (input : Nat → Option Input)
    (t : Nat) (ht : t < 4) : sample c input t = none := by
  rw [sample_correct c hc]
  simp [specification, show ¬4 ≤ t by omega]

/-- Each admitted event has exactly four wall-clock delays; an absent current
input cannot suppress an earlier event already in the pipeline. -/
theorem delivery (c : Config) (hc : Supported c) (input : Nat → Option Input)
    (t : Nat) :
    sample c input (t+4) = (input t).map (specifiedOutput c t) := by
  rw [sample_correct c hc]
  simp [specification]

theorem presence_iff (c : Config) (hc : Supported c) (input : Nat → Option Input)
    (t : Nat) :
    (∃ y, sample c input t = some y) ↔
      4 ≤ t ∧ ∃ x, input (t-4) = some x := by
  rw [sample_correct c hc]
  unfold specification
  by_cases ht : 4 ≤ t
  · simp only [ht, true_and]
    cases h : input (t-4) <;> simp
  · simp [ht]

theorem origin_exact (c : Config) (hc : Supported c) (input : Nat → Option Input)
    (t : Nat) (y : Output) (hy : sample c input t = some y) :
    4 ≤ t ∧ y.realOrigin = t-4 ∧ y.imagOrigin = t-4 ∧
      ∃ x, input (t-4) = some x ∧ y = specifiedOutput c (t-4) x := by
  rw [sample_correct c hc] at hy
  unfold specification at hy
  split_ifs at hy with ht
  · cases hx : input (t-4) with
    | none => simp [hx] at hy
    | some x =>
        simp only [hx, Option.map_some, Option.some.injEq] at hy
        subst y
        exact ⟨ht, rfl, rfl, x, rfl, rfl⟩

theorem no_loss_duplication (c : Config) (hc : Supported c)
    (input : Nat → Option Input) (t : Nat) (x : Input) (hx : input t = some x) :
    sample c input (t+4) = some (specifiedOutput c t x) ∧
    ∀ u y, sample c input u = some y → y.realOrigin = t → u = t+4 := by
  constructor
  · rw [delivery c hc, hx]; rfl
  · intro u y hy ho
    have hh := origin_exact c hc input u y hy
    omega

theorem order_preserved (c : Config) (hc : Supported c) (input : Nat → Option Input)
    (u v : Nat) (a b : Output) (hu : sample c input u = some a)
    (hv : sample c input v = some b) :
    a.realOrigin < b.realOrigin ↔ u < v := by
  have h1 := origin_exact c hc input u a hu
  have h2 := origin_exact c hc input v b hv
  omega

/-- Useful operation needs only presence at the contributing input clock.
There is no output readiness, enable or fairness assumption in this interface. -/
theorem progress (c : Config) (hc : Supported c) (input : Nat → Option Input)
    (t : Nat) (x : Input) (hx : input t = some x) :
    ∃ y, sample c input (t+4) = some y ∧ y.realOrigin = t ∧ y.imagOrigin = t := by
  refine ⟨specifiedOutput c t x, ?_, rfl, rfl⟩
  rw [delivery c hc, hx]; rfl

theorem output_metadata (c : Config) (hc : Supported c) (input : Nat → Option Input)
    (t : Nat) (y : Output) (hy : sample c input t = some y) :
    y.width = 2*c.width ∧ y.binaryPoint = 2*(c.width-1) ∧
    y.signedMetadata = false ∧ 0 ≤ y.bits ∧ y.bits < modulus (2*c.width) := by
  obtain ⟨_, _, _, x, _, rfl⟩ := origin_exact c hc input t y hy
  exact ⟨rfl, rfl, rfl, (specification_bounds _ _ _).1,
    (specification_bounds _ _ _).2⟩

theorem supported_numeric (c : Config) (hc : Supported c) (input : Nat → Option Input)
    (t : Nat) (x : Input) (hx : input t = some x) :
    (sample c input (t+4)).map Output.bits =
      some (specificationValue c.width (realLane c.inputWidth c.width x.raw)
        (imagLane c.width x.raw)) := by
  rw [delivery c hc, hx]; rfl

theorem exact_squares (c : Config) (hc : Supported c)
    (input : Nat → Option Input) (t : Nat) (x : Input) (hx : input t = some x) :
    (sample c input (t+4)).map Output.bits =
      some ((realLane c.inputWidth c.width x.raw)^2 + (imagLane c.width x.raw)^2) := by
  rw [supported_numeric c hc input t x hx]
  rw [specification_square hc.1 hc.2.1 _ _ (realLane_range hc.1 _ _)
    (imagLane_range hc.1 _)]
  simp [pow_two]

theorem decoded_delivery (c : Config) (hc : Supported c)
    (input : Nat → Option Input) (t : Nat) (x : Input) (hx : input t = some x) :
    (sample c input (t+4)).map (fun y => decodedValue c.width y.bits) =
      some (((realLane c.inputWidth c.width x.raw : Rat) /
        (modulus (c.width-1) : Rat))^2 +
        ((imagLane c.width x.raw : Rat) / (modulus (c.width-1) : Rat))^2) := by
  rw [delivery c hc, hx]
  simp only [Option.map_some, specifiedOutput]
  rw [decoded_square hc.1 hc.2.1 _ _ (realLane_range hc.1 _ _) (imagLane_range hc.1 _)]

theorem input_metadata_irrelevant (c : Config) (t : Nat) (x y : Input)
    (h : x.raw = y.raw) : specifiedOutput c t x = specifiedOutput c t y := by
  simp only [specifiedOutput, h]

theorem history_prefix (c : Config) (hc : Supported c) (a b : Nat → Option Input)
    (horizon : Nat) (hab : ∀ t < horizon, a t = b t) :
    ∀ t ≤ horizon, sample c a t = sample c b t := by
  intro t ht
  rw [sample_correct c hc, sample_correct c hc]
  unfold specification
  by_cases h4 : 4 ≤ t
  · rw [ite_eq_left h4, ite_eq_left h4, hab (t-4) (by omega)]
  · rw [ite_eq_right h4, ite_eq_right h4]

theorem prefix_consistent (c : Config) (input : Nat → Option Input) (a b : Nat)
    (hab : a ≤ b) : (run c input b).take a = run c input a := by
  simp only [run, ← List.map_take, List.take_range, Nat.min_eq_left hab]

def allOnesInput (c : Config) : Input := ⟨2^c.inputWidth-1, false, 0⟩

theorem productive_witness (c : Config) (hc : Supported c) :
    ∀ t, (sample c (fun _ => some (allOnesInput c)) (t+4)).map Output.bits = some 2 := by
  intro t
  rw [supported_numeric c hc _ t (allOnesInput c) rfl]
  have h := allOnes_productive hc.1 (Nat.le_trans hc.2.1 (by decide : 18 ≤ 24)) hc.2.2
  rw [← lanes_composed_value hc.1 (Nat.le_trans hc.2.1 (by decide : 18 ≤ 24))]
  simpa [allOnesInput] using congrArg some h

/-- The complete integer constructor result before the inherited width is known. -/
theorem integer_construction (w : Int) :
    generate (.numeric w) =
      if w ≤ 0 then .error .nonPositiveWidth
      else if 18 < w then .error .exceedsDspWidth
      else .ok (requiredDrawing w.toNat) := by
  unfold generate
  rw [integer_edit]
  unfold guardWidth
  split_ifs
  · rfl
  · rfl
  · exact congrArg Except.ok (generated_graph_exact w.toNat).2.2

/-- Full public result from the two signed input fields, for any admitted
constructor edit and inherited width. A raw word need not be canonical. -/
theorem generated_power (e : WidthEdit) (d : Drawing) (hg : generate e = .ok d)
    (n : Nat) (hn : d.width ≤ n) (input : Nat → Option Input) (t : Nat) :
    let w := d.width
    d = requiredDrawing w ∧
    sample ⟨w,n⟩ input (t+4) = (input t).map (fun x =>
      ⟨(signed w (x.raw / 2^(n-w) : Nat))^2 + (signed w x.raw)^2,
        2*w, 2*(w-1), false, t, t⟩) := by
  obtain ⟨hp, hu, _, hd⟩ := (generate_valid e d).mp hg
  refine ⟨hd, ?_⟩
  rw [delivery _ ⟨hp, hu, hn⟩]
  cases input t with
  | none => rfl
  | some x =>
    simp only [Option.map_some, specifiedOutput]
    rw [specification_square hp hu _ _ (realLane_range hp _ _) (imagLane_range hp _)]
    simp only [pow_two, realLane, imagLane]

/-- All legal integer pairs actually reach the declared graph and interpreter. -/
theorem legal_construction (w n : Nat) (hp : 0 < w) (hu : w ≤ 18) (hn : w ≤ n) :
    generate (.numeric w) = .ok (requiredDrawing w) ∧
    checked w n = .ok ⟨w,n⟩ ∧
    ∀ (input : Nat → Option Input) (t : Nat) (x : Input), input t = some x →
      (sample ⟨w,n⟩ input (t+4)).map Output.bits =
        some ((realLane n w x.raw)^2 + (imagLane w x.raw)^2) := by
  exact ⟨(generate_valid _ _).mpr ⟨hp, hu, Or.inl rfl, rfl⟩,
    supported_checked ⟨w,n⟩ ⟨hp, hu, hn⟩, exact_squares ⟨w,n⟩ ⟨hp, hu, hn⟩⟩

/-- CASPER-026 is fixed at the constructor. Direct use of the saved SID108
datapath bypasses it. This example is deliberately outside Supported. -/
theorem saved_drawing_discrepancy :
    generate (.numeric 19) = .error .exceedsDspWidth ∧
    ¬ Supported ⟨19,38⟩ ∧
    realLane 38 19 137438953472 = -262144 ∧ imagLane 19 137438953472 = 0 ∧
    (sample ⟨19,38⟩ (fun _ => some ⟨137438953472,false,0⟩) 4).map Output.bits = some 0 ∧
    (-262144 : Int)^2 = 68719476736 := by
  refine ⟨generate_rejects _ _ (too_wide_rejected 19 38 (by decide)).1, ?_⟩
  unfold Supported
  decide

/-- A delayed sample remains deliverable during an absent current-input gap. -/
theorem drain_witness :
    (sample ⟨1,2⟩ (fun t => if t=0 then some ⟨3,false,0⟩ else none) 4).map
      Output.bits = some 2 ∧
    sample ⟨1,2⟩ (fun t => if t=0 then some ⟨3,false,0⟩ else none) 5 = none := by
  constructor
  · rw [show (4:Nat)=0+4 by rfl, delivery _ (by unfold Supported; decide)]
    norm_num [specifiedOutput, specificationValue, realLane, imagLane, signed, modulus]
  · rw [show (5:Nat)=1+4 by rfl, delivery _ (by unfold Supported; decide)]
    norm_num

/-- Equal payloads at successive clocks still have distinct ghost origins. -/
theorem equal_payload_origins (t : Nat) :
    (sample ⟨1,2⟩ (fun _ => some ⟨3,false,0⟩) (t+4)).map Output.realOrigin = some t ∧
    (sample ⟨1,2⟩ (fun _ => some ⟨3,false,0⟩) (t+1+4)).map Output.realOrigin = some (t+1) := by
  constructor
  · rw [delivery _ (by unfold Supported; decide)]; rfl
  · rw [delivery _ (by unfold Supported; decide)]; rfl

theorem input_width_witnesses :
    ({} : Config) = ⟨18,36⟩ ∧
    Supported ⟨18,18⟩ ∧ Supported ⟨18,36⟩ ∧ Supported ⟨18,40⟩ ∧
    checked 0 0 = .error .nonPositiveWidth ∧
    checked (-1) 100 = .error .nonPositiveWidth ∧
    checked 19 0 = .error .exceedsDspWidth ∧
    checked 25 50 = .error .exceedsDspWidth ∧
    checked 18 17 = .error .inputSliceTooNarrow := by unfold Supported; decide

end Casper.PowerDsp48e

namespace Casper.PowerDsp48e.Simulink
open Casper.Simulink

def inputs (c : Config) : Ports := single (packed c.inputWidth)
def outputs (c : Config) : Ports := single (unsignedTy (2 * c.width) (2 * (c.width - 1) : Nat))

def encode (c : Config) (x : Stream (inputs c)) (t : Nat) : Option Input :=
  some { raw := ((x t).data ()).toNat }

def decode (c : Config) (x : Stream (inputs c)) (y : Option Output) :
    PortFrame (outputs c) :=
  ⟨fun _ => BitVec.ofInt _ ((y.map Output.bits).getD 0),
    (y.map fun e => (x e.realOrigin).sync).getD false⟩

def block (c : Config) : SimulinkBlock (inputs c) (outputs c) :=
  ⟨fun x t => decode c x (sample c (encode c x) t)⟩

theorem spec (c : Config) (hc : Supported c) :
    Spec (block c) (fun x t => decode c x (specification c (encode c x) t)) := by
  intro x
  funext t
  exact congrArg (decode c x) (sample_correct c hc (encode c x) t)

theorem sync (c : Config) (hc : Supported c) : SyncContract (block c) 4 := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  funext t
  change (decode c x (sample c (encode c x) t)).sync = _
  by_cases h : 4 ≤ t
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 4 := ⟨t - 4, by omega⟩
    rw [delivery c hc, shift, ite_eq_left h, Nat.add_sub_cancel]
    rfl
  · rw [startup c hc _ _ (by omega), shift, ite_eq_right h]
    rfl

end Casper.PowerDsp48e.Simulink
