import CasperLean.Blocks.DecFirModel

/-!
Payload-independent source identities and exact input-presence service for the
hierarchical dec_fir execution. The concatenated origin list follows physical
tree leaf order: real before imaginary, columns before lanes, and front before
back in a folded tap. It retains contributions whose numerical values happen
to be equal or whose coefficients happen to be zero.
-/
namespace Casper.DecFir

/-- An internal safety relation propagated through each proved primitive.
No public result assumes this relation for a child or for the final output. -/
def HasOrigins (sample : Sample) (expected : List Origin) : Prop :=
  ∀ token, sample = some token → token.origins = expected

/-- Independent flattening of the complete list of source leaves. -/
def collectOrigins : List Sample → Option (List Origin)
  | [] => some []
  | x :: xs =>
    match x, collectOrigins xs with
    | some token, some rest => some (token.origins ++ rest)
    | _, _ => none

theorem map_sample_origins (f : Word → Word) (sample : Sample) (expected : List Origin)
    (h : HasOrigins sample expected) : HasOrigins (mapSample f sample) expected := by
  intro token ht
  cases hs : sample with
  | none => simp [mapSample, hs] at ht
  | some original =>
    simp only [mapSample, hs, Option.map_some, Option.some.injEq] at ht
    cases ht
    exact h original hs

theorem combine_samples_origins (f : Word → Word → Word) (a b : Sample)
    (left right : List Origin) (ha : HasOrigins a left) (hb : HasOrigins b right) :
    HasOrigins (combineSamples f a b) (left ++ right) := by
  intro token ht
  cases h₁ : a with
  | none => simp [combineSamples, h₁] at ht
  | some first =>
    cases h₂ : b with
    | none => simp [combineSamples, h₁, h₂] at ht
    | some second =>
      simp [combineSamples, h₁, h₂] at ht
      cases ht
      simp only [ha first h₁, hb second h₂]

theorem map_sample_presence (f : Word → Word) (sample : Sample) :
    (mapSample f sample).isSome = sample.isSome := by
  cases sample <;> rfl

theorem combine_samples_presence (f : Word → Word → Word) (a b : Sample) :
    (combineSamples f a b).isSome = (a.isSome && b.isSome) := by
  cases a <;> cases b <;> rfl

theorem pair_values_length (f : Word → Word → Word) (xs : List Sample) :
    (pairValues f xs).length = (xs.length + 1) / 2 := by
  induction xs using listPairInduction with
  | empty => rfl
  | singleton x => simp [pairValues]
  | cons_cons x y rest ih =>
    simp only [pairValues, List.length_cons, ih]
    omega

theorem pair_values_positive (f : Word → Word → Word) (xs : List Sample)
    (h : 0 < xs.length) : 0 < (pairValues f xs).length := by
  rw [pair_values_length]
  omega

theorem pair_values_capacity (f : Word → Word → Word) (fuel : Nat) (xs : List Sample)
    (h : xs.length ≤ 2 ^ (fuel + 1)) : (pairValues f xs).length ≤ 2 ^ fuel := by
  rw [pair_values_length]
  rw [Nat.pow_succ] at h
  omega

theorem pair_collect_origins (f : Word → Word → Word) (xs : List Sample) :
    collectOrigins (pairValues f xs) = collectOrigins xs := by
  induction xs using listPairInduction with
  | empty => rfl
  | singleton x => rfl
  | cons_cons x y rest ih =>
    cases x <;> cases y <;> cases hc : collectOrigins rest <;>
      simp [pairValues, collectOrigins, combineSamples, ih, hc, List.append_assoc]

/-- All leaves contribute exactly once when the source-sized tree has enough
stages. The proof includes odd-tail levels and does not assume power-of-two size. -/
theorem tree_origins_complete (f : Word → Word → Word) (fuel : Nat) (xs : List Sample)
    (positive : 0 < xs.length) (capacity : xs.length ≤ 2 ^ fuel) :
    (treeValue f fuel xs).map Token.origins = collectOrigins xs := by
  induction fuel generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at positive
    | cons x rest =>
      cases rest with
      | nil => cases x <;> simp [treeValue, collectOrigins]
      | cons y tail => simp at capacity
  | succ fuel ih =>
    rw [treeValue, ih _ (pair_values_positive f xs positive)
      (pair_values_capacity f fuel xs capacity), pair_collect_origins]

theorem collect_origins_presence (xs : List Sample) :
    (collectOrigins xs).isSome = true ↔ ∀ sample ∈ xs, sample.isSome = true := by
  induction xs with
  | nil => simp [collectOrigins]
  | cons x xs ih =>
    cases x with
    | none => simp [collectOrigins]
    | some token =>
      cases hc : collectOrigins xs with
      | none =>
        have impossible : ¬ (∀ sample ∈ xs, sample.isSome = true) := by
          intro h
          have this := ih.2 h
          simp [hc] at this
        simp [collectOrigins, hc, impossible]
      | some origins =>
        have allPresent : ∀ sample ∈ xs, sample.isSome = true := ih.1 (by simp [hc])
        simpa [collectOrigins, hc] using allPresent

theorem tree_presence_exact (f : Word → Word → Word) (fuel : Nat) (xs : List Sample)
    (positive : 0 < xs.length) (capacity : xs.length ≤ 2 ^ fuel) :
    (treeValue f fuel xs).isSome = true ↔ ∀ sample ∈ xs, sample.isSome = true := by
  have h := tree_origins_complete f fuel xs positive capacity
  have same := congrArg Option.isSome h
  have mapped : ((treeValue f fuel xs).map Token.origins).isSome =
      (treeValue f fuel xs).isSome := by
    cases treeValue f fuel xs <;> rfl
  rw [mapped] at same
  rw [same, collect_origins_presence]

theorem collect_expected_origins {α : Type} (items : List α) (samples : α → Sample)
    (expected : α → List Origin)
    (h : ∀ a ∈ items, HasOrigins (samples a) (expected a)) :
    ∀ origins, collectOrigins (items.map samples) = some origins → origins = items.flatMap expected := by
  revert h
  induction items with
  | nil => intro _ origins ho; simpa [collectOrigins] using ho.symm
  | cons a rest ih =>
    intro h origins ho
    have ha := h a (by simp)
    have hr : ∀ b ∈ rest, HasOrigins (samples b) (expected b) := by
      intro b hb
      exact h b (by simp [hb])
    cases hs : samples a with
    | none => simp [collectOrigins, hs] at ho
    | some token =>
      cases ht : collectOrigins (rest.map samples) with
      | none => simp [collectOrigins, hs, ht] at ho
      | some tail =>
        have htExpected := ih hr tail ht
        have haExpected := ha token hs
        simp only [List.map_cons, collectOrigins, hs, ht, Option.some.injEq] at ho
        rw [← ho, haExpected, htExpected, List.flatMap_cons]

theorem tree_expected_origins {α : Type} (f : Word → Word → Word) (fuel : Nat)
    (items : List α) (samples : α → Sample) (expected : α → List Origin)
    (positive : 0 < items.length) (capacity : items.length ≤ 2 ^ fuel)
    (h : ∀ a ∈ items, HasOrigins (samples a) (expected a)) :
    HasOrigins (treeValue f fuel (items.map samples)) (items.flatMap expected) := by
  intro token ht
  have complete := tree_origins_complete f fuel (items.map samples)
    (by simpa using positive) (by simpa using capacity)
  rw [ht] at complete
  exact collect_expected_origins items samples expected h token.origins complete.symm

def frontOrigin (col lane : Nat) (side : Side) (frame : Nat) : Origin :=
  ⟨lane, side, frame - col⟩

def backAge (c : Config) (col : Nat) : Nat := c.columns + (c.columns - 1 - col)

def backOrigin (c : Config) (col lane : Nat) (side : Side) (frame : Nat) : Origin :=
  ⟨c.lanes - 1 - lane, side, frame - backAge c col⟩

def tapOrigins (c : Config) (col lane : Nat) (side : Side) (frame : Nat) : List Origin :=
  if c.folded then [frontOrigin col lane side frame, backOrigin c col lane side frame]
  else [frontOrigin col lane side frame]

def columnOrigins (c : Config) (col : Nat) (side : Side) (frame : Nat) : List Origin :=
  (List.range c.lanes).flatMap fun lane => tapOrigins c col lane side frame

def componentOrigins (c : Config) (side : Side) (frame : Nat) : List Origin :=
  (List.range c.columns).flatMap fun col => columnOrigins c col side frame

def frameOrigins (c : Config) (frame : Nat) : List Origin :=
  componentOrigins c .real frame ++ componentOrigins c .imag frame

theorem input_age_origins (x : Inputs) (age lane : Nat) (side : Side) (frame : Nat) :
    HasOrigins (inputAtAge x age lane side frame) [⟨lane, side, frame - age⟩] := by
  intro token ht
  by_cases early : frame < age
  · simp [inputAtAge, early] at ht
  · cases hs : x lane side (frame - age) with
    | none => simp [inputAtAge, early, hs] at ht
    | some word =>
      simp only [inputAtAge, ite_eq_right early, hs, Option.map_some, Option.some.injEq] at ht
      cases ht
      rfl

theorem tap_frame_origins (c : Config) (r : ArithmeticResolution) (x : Inputs)
    (col lane : Nat) (side : Side) (frame : Nat) :
    HasOrigins (tapFrame c r x col lane side frame) (tapOrigins c col lane side frame) := by
  unfold tapFrame
  apply map_sample_origins
  by_cases folded : c.folded = true
  · simp only [tapOrigins, ite_eq_left folded]
    exact combine_samples_origins _ _ _
      [frontOrigin col lane side frame] [backOrigin c col lane side frame]
      (input_age_origins x col lane side frame)
      (input_age_origins x (backAge c col) (c.lanes - 1 - lane) side frame)
  · simp only [tapOrigins, ite_eq_right folded]
    exact input_age_origins x col lane side frame

theorem column_frame_origins (c : Config) (r : ArithmeticResolution) (x : Inputs)
    (col : Nat) (side : Side) (frame : Nat) (positive : 0 < c.lanes) :
    HasOrigins (columnFrame c r x col side frame) (columnOrigins c col side frame) := by
  apply tree_expected_origins
  · simpa using positive
  · simpa using sync_ceilLog2_cover c.lanes
  · intro lane _
    exact tap_frame_origins c r x col lane side frame

theorem component_frame_origins (c : Config) (r : ArithmeticResolution) (x : Inputs)
    (side : Side) (frame : Nat) (lanes : 0 < c.lanes) (columns : 0 < c.columns) :
    HasOrigins (componentFrame c r x side frame) (componentOrigins c side frame) := by
  unfold componentFrame
  apply map_sample_origins
  apply tree_expected_origins
  · simpa using columns
  · simpa using sync_ceilLog2_cover c.columns
  · intro col _
    exact column_frame_origins c r x col side frame lanes

theorem frame_result_origins (c : Config) (r : ArithmeticResolution) (x : Inputs)
    (frame : Nat) (lanes : 0 < c.lanes) (columns : 0 < c.columns) :
    HasOrigins (frameResult c r x frame) (frameOrigins c frame) := by
  apply combine_samples_origins
  · exact component_frame_origins c r x .real frame lanes columns
  · exact component_frame_origins c r x .imag frame lanes columns

/-- Principal identity theorem for arbitrary optional histories. The exact
ordered list is derived from the same executed arithmetic tokens. -/
theorem data_identity_exact (c : Config) (r : ArithmeticResolution) (x : Inputs)
    (frame : Nat) (lanes : 0 < c.lanes) (columns : 0 < c.columns) :
    HasOrigins (dataExecute c r x (frame + c.pipelineDepth)) (frameOrigins c frame) := by
  rw [data_delivery]
  exact frame_result_origins c r x frame lanes columns

/-- An environment condition on the sampled physical input alone. -/
def AgePresent (x : Inputs) (age lane : Nat) (side : Side) (frame : Nat) : Prop :=
  age ≤ frame ∧ (x lane side (frame - age)).isSome = true

def TapService (c : Config) (x : Inputs) (col lane : Nat) (side : Side)
    (frame : Nat) : Prop :=
  if c.folded then
    AgePresent x col lane side frame ∧
      AgePresent x (backAge c col) (c.lanes - 1 - lane) side frame
  else AgePresent x col lane side frame

def FrameService (c : Config) (x : Inputs) (frame : Nat) : Prop :=
  ∀ side col, col < c.columns → ∀ lane, lane < c.lanes →
    TapService c x col lane side frame

def TotalInputs (c : Config) (x : Inputs) : Prop :=
  ∀ lane, lane < c.lanes → ∀ side clock, (x lane side clock).isSome = true

theorem input_age_presence (x : Inputs) (age lane : Nat) (side : Side) (frame : Nat) :
    (inputAtAge x age lane side frame).isSome = true ↔ AgePresent x age lane side frame := by
  by_cases early : frame < age
  · simp [inputAtAge, AgePresent, early, Nat.not_le_of_lt early]
  · have ready : age ≤ frame := by omega
    cases hs : x lane side (frame - age) <;>
      simp [inputAtAge, AgePresent, early, ready, hs]

theorem tap_frame_presence (c : Config) (r : ArithmeticResolution) (x : Inputs)
    (col lane : Nat) (side : Side) (frame : Nat) :
    (tapFrame c r x col lane side frame).isSome = true ↔
      TapService c x col lane side frame := by
  unfold tapFrame
  rw [map_sample_presence]
  cases folded : c.folded <;>
    simp [folded, TapService, combine_samples_presence, input_age_presence, backAge]

theorem column_frame_presence (c : Config) (r : ArithmeticResolution) (x : Inputs)
    (col : Nat) (side : Side) (frame : Nat) (positive : 0 < c.lanes) :
    (columnFrame c r x col side frame).isSome = true ↔
      ∀ lane, lane < c.lanes → TapService c x col lane side frame := by
  unfold columnFrame
  rw [tree_presence_exact _ _ _ (by simpa using positive)
    (by simpa using sync_ceilLog2_cover c.lanes)]
  constructor
  · intro h lane bound
    apply (tap_frame_presence c r x col lane side frame).1
    exact h _ (List.mem_map.mpr ⟨lane, List.mem_range.mpr bound, rfl⟩)
  · intro h sample member
    obtain ⟨lane, laneMember, rfl⟩ := List.mem_map.mp member
    exact (tap_frame_presence c r x col lane side frame).2 (h lane (List.mem_range.mp laneMember))

theorem component_frame_presence (c : Config) (r : ArithmeticResolution) (x : Inputs)
    (side : Side) (frame : Nat) (lanes : 0 < c.lanes) (columns : 0 < c.columns) :
    (componentFrame c r x side frame).isSome = true ↔
      ∀ col, col < c.columns → ∀ lane, lane < c.lanes →
        TapService c x col lane side frame := by
  unfold componentFrame
  rw [map_sample_presence]
  unfold sumFrame
  rw [tree_presence_exact _ _ _ (by simpa using columns)
    (by simpa using sync_ceilLog2_cover c.columns)]
  constructor
  · intro h col bound
    apply (column_frame_presence c r x col side frame lanes).1
    exact h _ (List.mem_map.mpr ⟨col, List.mem_range.mpr bound, rfl⟩)
  · intro h sample member
    obtain ⟨col, colMember, rfl⟩ := List.mem_map.mp member
    exact (column_frame_presence c r x col side frame lanes).2 (h col (List.mem_range.mp colMember))

theorem frame_result_presence (c : Config) (r : ArithmeticResolution) (x : Inputs)
    (frame : Nat) (lanes : 0 < c.lanes) (columns : 0 < c.columns) :
    (frameResult c r x frame).isSome = true ↔ FrameService c x frame := by
  unfold frameResult
  rw [combine_samples_presence, Bool.and_eq_true,
    component_frame_presence c r x .real frame lanes columns,
    component_frame_presence c r x .imag frame lanes columns]
  constructor
  · rintro ⟨realService, imagService⟩ side
    cases side
    · exact realService
    · exact imagService
  · intro h
    exact ⟨h .real, h .imag⟩

/-- Exact all-clock presence, including pipeline startup, delayed histories,
missing samples, folded return history, and arbitrary zero latency choices. -/
theorem data_presence_exact (c : Config) (r : ArithmeticResolution) (x : Inputs)
    (t : Nat) (lanes : 0 < c.lanes) (columns : 0 < c.columns) :
    (dataExecute c r x t).isSome = true ↔
      c.pipelineDepth ≤ t ∧ FrameService c x (t - c.pipelineDepth) := by
  rw [data_execute_correct]
  by_cases early : t < c.pipelineDepth
  · simp [dataSpecification, early, Nat.not_le_of_lt early]
  · have ready : c.pipelineDepth ≤ t := by omega
    simp only [dataSpecification, ite_eq_right early, ready, true_and]
    exact frame_result_presence c r x (t - c.pipelineDepth) lanes columns

theorem front_age_ready (c : Config) (col frame : Nat) (bound : col < c.columns)
    (ready : c.historyDepth ≤ frame) : col ≤ frame := by
  cases folded : c.folded <;>
    simp [Config.historyDepth, Config.originalColumns, folded] at ready <;> omega

theorem back_age_ready (c : Config) (col frame : Nat) (columns : 0 < c.columns)
    (folded : c.folded = true) (ready : c.historyDepth ≤ frame) : backAge c col ≤ frame := by
  simp [Config.historyDepth, Config.originalColumns, folded] at ready
  unfold backAge
  omega

/-- A complete physical input history supplies every required event after
the independently computed source history depth. -/
theorem total_inputs_service (c : Config) (x : Inputs) (frame : Nat)
    (_lanes : 0 < c.lanes) (columns : 0 < c.columns) (total : TotalInputs c x)
    (ready : c.historyDepth ≤ frame) : FrameService c x frame := by
  intro side col colBound lane laneBound
  have front : AgePresent x col lane side frame :=
    ⟨front_age_ready c col frame colBound ready, total lane laneBound side _⟩
  by_cases folded : c.folded = true
  · simp only [TapService, ite_eq_left folded]
    refine ⟨front, back_age_ready c col frame columns folded ready, ?_⟩
    exact total (c.lanes - 1 - lane) (by omega) side _
  · simpa [TapService, folded] using front

/-- Productive service for every positive shape and every natural latency.
No output/invariant premise is imposed on the environment. -/
theorem data_progress (c : Config) (r : ArithmeticResolution) (x : Inputs)
    (frame : Nat) (lanes : 0 < c.lanes) (columns : 0 < c.columns)
    (total : TotalInputs c x) (ready : c.historyDepth ≤ frame) :
    (dataExecute c r x (frame + c.pipelineDepth)).isSome = true := by
  rw [data_delivery]
  apply (frame_result_presence c r x frame lanes columns).2
  exact total_inputs_service c x frame lanes columns total ready

theorem data_constant_input_progress (c : Config) (r : ArithmeticResolution)
    (word : Word) (extra : Nat) (lanes : 0 < c.lanes) (columns : 0 < c.columns) :
    (dataExecute c r (fun _ _ _ => some word)
      (c.historyDepth + extra + c.pipelineDepth)).isSome = true := by
  apply data_progress c r _ _ lanes columns
  · intro _ _ _ _; rfl
  · omega

/-- Inverse of the source's folded column path, used only to prove uniqueness
of the input events carried by the real executor's tokens. -/
def recoveredColumn (c : Config) (frame : Nat) (origin : Origin) : Nat :=
  let age := frame - origin.clock
  if age < c.columns then age else c.columns - 1 - (age - c.columns)

def recoveredLane (c : Config) (frame : Nat) (origin : Origin) : Nat :=
  if frame - origin.clock < c.columns then origin.lane else c.lanes - 1 - origin.lane

theorem front_origin_recovers (c : Config) (col lane : Nat) (side : Side) (frame : Nat)
    (bound : col < c.columns) (ready : c.historyDepth ≤ frame) :
    recoveredColumn c frame (frontOrigin col lane side frame) = col ∧
    recoveredLane c frame (frontOrigin col lane side frame) = lane := by
  have age : frame - (frontOrigin col lane side frame).clock = col := by
    have h := front_age_ready c col frame bound ready
    simp only [frontOrigin]
    omega
  unfold recoveredColumn recoveredLane
  rw [age]
  simp [bound, frontOrigin]

theorem back_origin_recovers (c : Config) (col lane : Nat) (side : Side) (frame : Nat)
    (colBound : col < c.columns) (laneBound : lane < c.lanes)
    (folded : c.folded = true) (ready : c.historyDepth ≤ frame) :
    recoveredColumn c frame (backOrigin c col lane side frame) = col ∧
    recoveredLane c frame (backOrigin c col lane side frame) = lane := by
  have age : frame - (backOrigin c col lane side frame).clock = backAge c col := by
    have h := back_age_ready c col frame (by omega) folded ready
    simp only [backOrigin]
    omega
  have after : ¬backAge c col < c.columns := by unfold backAge; omega
  unfold recoveredColumn recoveredLane
  rw [age]
  simp only [ite_eq_right after, backOrigin]
  unfold backAge
  constructor <;> omega

theorem tap_origin_recovers (c : Config) (col lane : Nat) (side : Side) (frame : Nat)
    (colBound : col < c.columns) (laneBound : lane < c.lanes)
    (ready : c.historyDepth ≤ frame) (origin : Origin)
    (member : origin ∈ tapOrigins c col lane side frame) :
    recoveredColumn c frame origin = col ∧ recoveredLane c frame origin = lane ∧
      origin.side = side := by
  cases folded : c.folded with
  | false =>
    simp only [tapOrigins, folded, Bool.false_eq_true, ite_false, List.mem_singleton] at member
    cases member
    have h := front_origin_recovers c col lane side frame colBound ready
    exact ⟨h.1, h.2, rfl⟩
  | true =>
    simp [tapOrigins, folded] at member
    rcases member with member | member
    · cases member
      have h := front_origin_recovers c col lane side frame colBound ready
      exact ⟨h.1, h.2, rfl⟩
    · cases member
      have h := back_origin_recovers c col lane side frame colBound laneBound folded ready
      exact ⟨h.1, h.2, rfl⟩

theorem tap_origins_nodup (c : Config) (col lane : Nat) (side : Side) (frame : Nat)
    (colBound : col < c.columns) (ready : c.historyDepth ≤ frame) :
    (tapOrigins c col lane side frame).Nodup := by
  cases folded : c.folded with
  | false => simp [tapOrigins, folded]
  | true =>
    have different : frontOrigin col lane side frame ≠ backOrigin c col lane side frame := by
      intro equality
      have clocks := congrArg Origin.clock equality
      have frontReady := front_age_ready c col frame colBound ready
      have backReady := back_age_ready c col frame (by omega) folded ready
      simp only [frontOrigin, backOrigin] at clocks
      unfold backAge at backReady clocks
      omega
    simp [tapOrigins, folded, different]

theorem nodup_flatMap_recovered {α β : Type} (items : List α) (leaves : α → List β)
    (recover : β → α) (unique : items.Nodup)
    (localUnique : ∀ a ∈ items, (leaves a).Nodup)
    (recovers : ∀ a ∈ items, ∀ b ∈ leaves a, recover b = a) :
    (items.flatMap leaves).Nodup := by
  revert unique localUnique recovers
  induction items with
  | nil => intro _ _ _; simp
  | cons a rest ih =>
    intro unique localUnique recovers
    have uniqueParts := List.nodup_cons.mp unique
    have tailUnique : ∀ b ∈ rest, (leaves b).Nodup := by
      intro b hb
      exact localUnique b (by simp [hb])
    have tailRecovers : ∀ b ∈ rest, ∀ leaf ∈ leaves b, recover leaf = b := by
      intro b hb leaf hl
      exact recovers b (by simp [hb]) leaf hl
    rw [List.flatMap_cons]
    apply List.nodup_append.mpr
    refine ⟨localUnique a (by simp), ih uniqueParts.2 tailUnique tailRecovers, ?_⟩
    intro first firstMember second secondMember equality
    obtain ⟨b, bMember, secondMember⟩ := List.mem_flatMap.mp secondMember
    have same : a = b := by
      calc
        a = recover first := (recovers a (by simp) first firstMember).symm
        _ = recover second := congrArg recover equality
        _ = b := tailRecovers b bMember second secondMember
    exact uniqueParts.1 (same.symm ▸ bMember)

theorem column_origins_nodup (c : Config) (col : Nat) (side : Side) (frame : Nat)
    (bound : col < c.columns) (ready : c.historyDepth ≤ frame) :
    (columnOrigins c col side frame).Nodup := by
  unfold columnOrigins
  apply nodup_flatMap_recovered _ _ (recoveredLane c frame) List.nodup_range
  · intro lane _
    exact tap_origins_nodup c col lane side frame bound ready
  · intro lane laneMember origin originMember
    exact (tap_origin_recovers c col lane side frame bound
      (List.mem_range.mp laneMember) ready origin originMember).2.1

theorem column_origin_recovers (c : Config) (col : Nat) (side : Side) (frame : Nat)
    (bound : col < c.columns) (ready : c.historyDepth ≤ frame) (origin : Origin)
    (member : origin ∈ columnOrigins c col side frame) :
    recoveredColumn c frame origin = col ∧ origin.side = side := by
  obtain ⟨lane, laneMember, member⟩ := List.mem_flatMap.mp member
  have h := tap_origin_recovers c col lane side frame bound
    (List.mem_range.mp laneMember) ready origin member
  exact ⟨h.1, h.2.2⟩

theorem component_origins_nodup (c : Config) (side : Side) (frame : Nat)
    (ready : c.historyDepth ≤ frame) : (componentOrigins c side frame).Nodup := by
  unfold componentOrigins
  apply nodup_flatMap_recovered _ _ (recoveredColumn c frame) List.nodup_range
  · intro col member
    exact column_origins_nodup c col side frame (List.mem_range.mp member) ready
  · intro col colMember origin originMember
    exact (column_origin_recovers c col side frame (List.mem_range.mp colMember)
      ready origin originMember).1

theorem component_origin_side (c : Config) (side : Side) (frame : Nat)
    (ready : c.historyDepth ≤ frame) (origin : Origin)
    (member : origin ∈ componentOrigins c side frame) : origin.side = side := by
  obtain ⟨col, colMember, member⟩ := List.mem_flatMap.mp member
  exact (column_origin_recovers c col side frame (List.mem_range.mp colMember)
    ready origin member).2

/-- An output's contributing physical events are unique. Events can naturally
contribute again to different FIR frames; this statement concerns one frame. -/
theorem frame_origins_nodup (c : Config) (frame : Nat) (ready : c.historyDepth ≤ frame) :
    (frameOrigins c frame).Nodup := by
  unfold frameOrigins
  apply List.nodup_append.mpr
  refine ⟨component_origins_nodup c .real frame ready,
    component_origins_nodup c .imag frame ready, ?_⟩
  intro realOrigin realMember imagOrigin imagMember equality
  have realSide := component_origin_side c .real frame ready realOrigin realMember
  have imagSide := component_origin_side c .imag frame ready imagOrigin imagMember
  have impossible : Side.real = Side.imag := by
    calc
      Side.real = realOrigin.side := realSide.symm
      _ = imagOrigin.side := congrArg Origin.side equality
      _ = Side.imag := imagSide
  cases impossible

theorem flatMap_length_constant {α β : Type} (items : List α) (leaves : α → List β)
    (size : Nat) (h : ∀ a ∈ items, (leaves a).length = size) :
    (items.flatMap leaves).length = items.length * size := by
  revert h
  induction items with
  | nil => intro _; simp
  | cons a rest ih =>
    intro h
    have hr : ∀ b ∈ rest, (leaves b).length = size := by
      intro b hb
      exact h b (by simp [hb])
    simp only [List.flatMap_cons, List.length_append, h a (by simp), ih hr,
      List.length_cons, Nat.succ_mul]
    omega

theorem tap_origins_length (c : Config) (col lane : Nat) (side : Side) (frame : Nat) :
    (tapOrigins c col lane side frame).length = (if c.folded then 2 else 1) := by
  cases folded : c.folded <;> simp [tapOrigins, folded]

theorem column_origins_length (c : Config) (col : Nat) (side : Side) (frame : Nat) :
    (columnOrigins c col side frame).length = c.lanes * (if c.folded then 2 else 1) := by
  unfold columnOrigins
  rw [flatMap_length_constant _ _ (if c.folded then 2 else 1)]
  · simp
  · intro lane _
    exact tap_origins_length c col lane side frame

theorem component_origins_length (c : Config) (side : Side) (frame : Nat) :
    (componentOrigins c side frame).length = c.lanes * c.originalColumns := by
  unfold componentOrigins
  rw [flatMap_length_constant _ _ (c.lanes * (if c.folded then 2 else 1))]
  · simp [Config.originalColumns, Nat.mul_comm, Nat.mul_left_comm]
  · intro col _
    exact column_origins_length c col side frame

theorem frame_origins_length (c : Config) (frame : Nat) :
    (frameOrigins c frame).length = 2 * c.lanes * c.originalColumns := by
  simp only [frameOrigins, List.length_append, component_origins_length, Nat.mul_assoc]
  omega

theorem data_contributions_unique (c : Config) (r : ArithmeticResolution) (x : Inputs)
    (frame : Nat) (token : Token) (lanes : 0 < c.lanes) (columns : 0 < c.columns)
    (ready : c.historyDepth ≤ frame)
    (output : dataExecute c r x (frame + c.pipelineDepth) = some token) :
    token.origins.Nodup ∧ token.origins.length = 2 * c.lanes * c.originalColumns := by
  have identity := data_identity_exact c r x frame lanes columns token output
  rw [identity]
  exact ⟨frame_origins_nodup c frame ready, frame_origins_length c frame⟩

theorem tap_origin_in_frame (c : Config) (col lane : Nat) (side : Side) (frame : Nat)
    (colBound : col < c.columns) (laneBound : lane < c.lanes) (origin : Origin)
    (member : origin ∈ tapOrigins c col lane side frame) : origin ∈ frameOrigins c frame := by
  have inColumn : origin ∈ columnOrigins c col side frame :=
    List.mem_flatMap.mpr ⟨lane, List.mem_range.mpr laneBound, member⟩
  have inComponent : origin ∈ componentOrigins c side frame :=
    List.mem_flatMap.mpr ⟨col, List.mem_range.mpr colBound, inColumn⟩
  cases side
  · exact List.mem_append.mpr (Or.inl inComponent)
  · exact List.mem_append.mpr (Or.inr inComponent)

/-- Every physical tap contribution is retained even for repeated payloads,
zero coefficients, truncation collisions, or equal final packed values. -/
theorem data_contribution_retained (c : Config) (r : ArithmeticResolution) (x : Inputs)
    (frame : Nat) (token : Token) (lanes : 0 < c.lanes) (columns : 0 < c.columns)
    (output : dataExecute c r x (frame + c.pipelineDepth) = some token)
    (col lane : Nat) (side : Side) (colBound : col < c.columns)
    (laneBound : lane < c.lanes) :
    frontOrigin col lane side frame ∈ token.origins ∧
      (c.folded = true → backOrigin c col lane side frame ∈ token.origins) := by
  rw [data_identity_exact c r x frame lanes columns token output]
  constructor
  · apply tap_origin_in_frame c col lane side frame colBound laneBound
    cases folded : c.folded <;> simp [tapOrigins, folded]
  · intro folded
    apply tap_origin_in_frame c col lane side frame colBound laneBound
    simp [tapOrigins, folded]

/-- The physical ascending-lane leaf order is paired with descending
coefficient indices inside each column. This is the exact serial FIR anchor. -/
theorem ordinary_serial_anchor (c : Config) (col lane frame : Nat)
    (laneBound : lane < c.lanes) (ready : col ≤ frame) :
    (frame - col) * c.lanes + lane + coefficientIndex c col lane =
      frame * c.lanes + (c.lanes - 1) := by
  have split : (frame - col) * c.lanes + col * c.lanes = frame * c.lanes := by
    rw [← Nat.add_mul, Nat.sub_add_cancel ready]
  have reversal : lane + (c.lanes - 1 - lane) = c.lanes - 1 := by omega
  unfold coefficientIndex
  omega

end Casper.DecFir
