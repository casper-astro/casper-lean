import CasperLean.Core.Ports
import CasperLean.Blocks.BitfieldSnapshot

/-! Independent positional packing and clock-indexed wrapper specification,
composed with the accepted child's scalar-equation and last-write specification.
No theorem hypothesis assumes a child result or implementation/spec equality. -/
namespace Casper.Blocks.BitfieldSnapshot

/-- Independent MSB-first positional sum, rather than the executable left fold. -/
def packedSpec : List Chunk → Nat
  | [] => 0
  | x :: xs => x.bits.val * 2 ^ totalWidth xs + packedSpec xs

/-- Direct closed clock index, rather than a register-cascade recursion. -/
def delaySpec {α : Type} (initial : α) (input : Nat → α) (d t : Nat) : α :=
  if t < d then initial else input (t - d)

def payloadSpec (i : Inputs) : Payload where
  data := packedSpec i.data
  dataWidth := totalWidth i.data
  extra := packedSpec i.extra
  write := i.write
  trigger := i.trigger
  stop := i.stop

def delayedSpec (c : CircuitConfig) (u : Nat → Inputs) (t : Nat) : Payload :=
  delaySpec zeroPayload (fun k => payloadSpec (u k)) (effectiveDelay c.raw) t

/-- Independently written scalar source equations. In particular current arm and
current circular mode are not read from the delayed payload. -/
def inputSpec (c : CircuitConfig) (u : Nat → Inputs) (t : Nat) : SnapshotFamily.Inputs where
  data := (delayedSpec c u t).data
  dataWidth := (delayedSpec c u t).dataWidth
  dataSigned := false
  dataBinaryPoint := 0
  value := if c.raw.snapshot.value then (delayedSpec c u t).extra % 2 ^ 32 else 0
  write := (delayedSpec c u t).write
  trigger := (delayedSpec c u t).trigger
  stop := if (childRaw c.raw).circap then (delayedSpec c u t).stop else false
  arm := if (childRaw c.raw).extArm then (u t).arm else false
  circular := if (childRaw c.raw).extCirc then (u t).circular else false
  control := (u t).control
  triggerOffset := (u t).triggerOffset
  dramReady := (u t).dramReady

theorem concatenate_spec (xs : List Chunk) (acc : Nat) :
    concatenate acc xs = acc * 2 ^ totalWidth xs + packedSpec xs := by
  induction xs generalizing acc with
  | nil => simp [concatenate, totalWidth, packedSpec]
  | cons x xs ih =>
    simp [concatenate, ih, totalWidth, packedSpec, Nat.pow_add,
      Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

theorem packing_refinement (xs : List Chunk) : pack xs = packedSpec xs := by
  simpa [pack] using concatenate_spec xs 0

theorem packed_bound (xs : List Chunk) : packedSpec xs < 2 ^ totalWidth xs := by
  induction xs with
  | nil => simp [packedSpec, totalWidth]
  | cons x xs ih =>
    have hp : 0 < 2 ^ totalWidth xs := Nat.two_pow_pos _
    have hb := x.bits.isLt
    have h1 := Nat.add_lt_add_left ih (x.bits.val * 2 ^ totalWidth xs)
    have h2 := Nat.mul_le_mul_right (2 ^ totalWidth xs) (Nat.succ_le_of_lt hb)
    simp only [Nat.succ_mul] at h2
    simpa [packedSpec, totalWidth, Nat.pow_add] using Nat.lt_of_lt_of_le h1 h2

theorem packing_width (xs : List Chunk) : pack xs < 2 ^ totalWidth xs := by
  rw [packing_refinement]
  exact packed_bound xs

theorem totalWidth_append (a b : List Chunk) :
    totalWidth (a ++ b) = totalWidth a + totalWidth b := by
  induction a with
  | nil => simp [totalWidth]
  | cons x xs ih => simp [totalWidth, ih, Nat.add_assoc]

theorem packing_append (a b : List Chunk) :
    pack (a ++ b) = pack a * 2 ^ totalWidth b + pack b := by
  simp only [packing_refinement]
  induction a with
  | nil => simp [packedSpec]
  | cons x xs ih =>
    simp [packedSpec, totalWidth_append, ih, Nat.pow_add, Nat.add_mul,
      Nat.mul_assoc, Nat.add_assoc]

theorem packing_split_high (a b : List Chunk) :
    pack (a ++ b) / 2 ^ totalWidth b = pack a := by
  rw [packing_append, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
  simp [Nat.div_eq_of_lt (packing_width b)]

theorem packing_split_low (a b : List Chunk) :
    pack (a ++ b) % 2 ^ totalWidth b = pack b := by
  rw [packing_append, Nat.mul_add_mod_self_right]
  exact Nat.mod_eq_of_lt (packing_width b)

/-- Every field is recoverable at its exact position, independently of the
values of earlier/later fields and their signed/binary-point interpretations. -/
theorem extract_field (before after : List Chunk) (x : Chunk) :
    (pack (before ++ x :: after) / 2 ^ totalWidth after) % 2 ^ x.width = x.bits.val := by
  have he : before ++ x :: after = (before ++ [x]) ++ after := by simp
  rw [he, packing_split_high]
  have h := packing_split_low before [x]
  simpa [totalWidth, singleton_reinterpret] using h

theorem chunk_reconstruct (x : Chunk) : chunk x.width x.bits.val = x := by
  cases x with
  | mk w bits =>
    cases bits with
    | mk n hn => simp [chunk, Nat.mod_eq_of_lt hn]

theorem field_decode_preserved (before after : List Chunk) (x : Chunk)
    (signed : Bool) (bp : Int) :
    decodeField signed bp
      (chunk x.width ((pack (before ++ x :: after) / 2 ^ totalWidth after) % 2 ^ x.width)) =
      decodeField signed bp x := by
  rw [extract_field, chunk_reconstruct]

theorem totalWidth_cast (xs : List Chunk) :
    (totalWidth xs : Int) = (xs.map (fun x => Int.ofNat x.width)).foldr (· + ·) 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [totalWidth, ih]

theorem fieldsFit_width (f : Fields) (xs : List Chunk) (h : fieldsFit f xs) :
    (totalWidth xs : Int) = fieldWidth f := by
  rw [totalWidth_cast]
  rw [show xs.map (fun x => Int.ofNat x.width) = f.widths from h]
  rfl

theorem packing_fits_width (xs : List Chunk) (w : Nat) (h : totalWidth xs ≤ w) :
    pack xs < 2 ^ w := by
  exact Nat.lt_of_lt_of_le (packing_width xs) (Nat.pow_le_pow_right (by decide) h)

theorem extra_cast_exact (xs : List Chunk) (h : totalWidth xs ≤ 32) :
    pack xs % 2 ^ 32 = pack xs := Nat.mod_eq_of_lt (packing_fits_width xs 32 h)

theorem pipeline_refinement {α : Type} (z : α) (u : Nat → α) (d t : Nat) :
    pipeline z u d t = delaySpec z u d t := by
  induction d generalizing t with
  | zero => simp [pipeline, delaySpec]
  | succ d ih =>
    cases t with
    | zero => simp [pipeline, delaySpec]
    | succ t => simpa [pipeline, delaySpec, Nat.succ_lt_succ_iff] using ih t

theorem pipeline_delivery {α : Type} (z : α) (u : Nat → α) (d t : Nat) :
    pipeline z u d (t + d) = u t := by
  rw [pipeline_refinement]
  have h : ¬ t + d < d := by omega
  simp [delaySpec, h]

theorem pipeline_startup {α : Type} (z : α) (u : Nat → α) (d t : Nat)
    (h : t < d) : pipeline z u d t = z := by
  simp [pipeline_refinement, delaySpec, h]

theorem payload_refinement (i : Inputs) : packPayload i = payloadSpec i := by
  simp [packPayload, payloadSpec, packing_refinement]

theorem delayed_refinement (c : CircuitConfig) (u : Nat → Inputs) (t : Nat) :
    delayedPayload c u t = delayedSpec c u t := by
  simp [delayedPayload, delayedSpec, pipeline_refinement, payload_refinement]

theorem routed_input_refinement (c : CircuitConfig) (u : Nat → Inputs) :
    routedInput c u = inputSpec c u := by
  funext t
  simp [routedInput, route, inputSpec, delayed_refinement]

/-- Every register, logical memory word and observation, at every finite prefix,
agrees with independent packing/indexing and the child's scalar equations. -/
theorem full_contract (c : CircuitConfig) (u : Nat → Inputs) :
    (∀ t r, (run c u t).bank r =
      SnapshotFamily.equationRun (childConfig c) (inputSpec c u) t r) ∧
    (∀ t a, (run c u t).memory a =
      SnapshotFamily.memorySpec (childConfig c) (inputSpec c u) t a) ∧
    (∀ t, observation c u t = SnapshotFamily.observationSpec (childConfig c) t
      (inputSpec c u t) (SnapshotFamily.equationRun (childConfig c) (inputSpec c u) t)) := by
  simp only [run, observation, routed_input_refinement]
  exact ⟨fun t r => congrFun (SnapshotFamily.bank_contract (childConfig c) (inputSpec c u) t) r,
    SnapshotFamily.memory_last_write (childConfig c) (inputSpec c u),
    SnapshotFamily.public_contract (childConfig c) (inputSpec c u)⟩

theorem armOut_contract (c : CircuitConfig) (u : Nat → Inputs) (t : Nat) :
    armOut c u t = SnapshotFamily.sourceArm (childConfig c) (inputSpec c u t) := by
  have h := congrArg SnapshotFamily.Observation.arm ((full_contract c u).2.2 t)
  exact h

theorem resolved_output_contract (binding : FirstOutputBinding) (c : CircuitConfig)
    (u : Nat → Inputs) (t : Nat) :
    resolvedFirstOutput binding c u t =
      (match binding with
       | .namedArm => some (SnapshotFamily.sourceArm (childConfig c) (inputSpec c u t))
       | .dramReady => if SnapshotFamily.isDram (childRaw c.raw) then
           some (u t).dramReady else none) := by
  cases binding with
  | namedArm => simp [resolvedFirstOutput, armOut_contract]
  | dramReady =>
    have h := congrArg SnapshotFamily.Observation.ready ((full_contract c u).2.2 t)
    simpa [resolvedFirstOutput, SnapshotFamily.observationSpec, inputSpec, childConfig] using h

/-- The wrapper selects the named arm signal, independently of every optional port. -/
theorem named_arm_output_contract (c : CircuitConfig) (u : Nat → Inputs) (t : Nat) :
    generatedArmOutput c u t = some (SnapshotFamily.sourceArm (childConfig c) (inputSpec c u t)) ∧
    (plan c.raw).outputChildPort = 1 := by
  constructor
  · simp [generatedArmOutput, resolvedFirstOutput, armOut_contract]
  · exact (planner_public_interface c.raw).2.1

/-- The public source guard excludes DRAM before any field or child construction. -/
theorem source_typed_excludes_dram (c : CircuitConfig) (u : Nat → Inputs)
    (h : SourceTyped c u) : SnapshotFamily.isDram c.raw.snapshot = false := by
  obtain ⟨p, e, hr, _⟩ := h
  exact resolved_not_dram c.raw p e hr

/-- All optional child inputs now have distinct numerical ordinals. -/
theorem child_input_ports_unique (c : RawConfig) :
    ((SnapshotFamily.inputRequests (childRaw c)).map SnapshotFamily.PortRequest.index).Nodup :=
  SnapshotFamily.input_requests_unique (childRaw c)

/-- The latent geometry helper has the same complete bounds as its owning family. -/
theorem latent_dram_geometry_contract (n w : Int) :
    SnapshotFamily.checkDramGeometry n w = .ok (64, n) ↔ 3 ≤ n ∧ n ≤ 27 ∧ w = 64 :=
  SnapshotFamily.dram_geometry_contract n w

theorem pipeline_prefix {α : Type} (z : α) (u v : Nat → α) (d t : Nat)
    (h : ∀ k, k ≤ t → u k = v k) : pipeline z u d t = pipeline z v d t := by
  simp only [pipeline_refinement, delaySpec]
  split
  · rfl
  · exact h _ (Nat.sub_le _ _)

theorem run_prefix (c : CircuitConfig) (u v : Nat → Inputs) (t : Nat)
    (h : ∀ k, k < t → u k = v k) : run c u t = run c v t := by
  apply SnapshotFamily.run_prefix
  intro k hk
  unfold routedInput
  rw [h k hk]
  have hp : delayedPayload c u k = delayedPayload c v k := by
    apply pipeline_prefix
    intro j hj
    rw [h j (by omega)]
  rw [hp]

theorem aligned_payload (c : CircuitConfig) (u : Nat → Inputs) (t : Nat) :
    delayedPayload c u (t + effectiveDelay c.raw) = packPayload (u t) := by
  exact pipeline_delivery zeroPayload (fun k => packPayload (u k)) _ t

theorem undelayed_controls (c : CircuitConfig) (u : Nat → Inputs) (t : Nat) :
    (routedInput c u t).arm = (if (childRaw c.raw).extArm then (u t).arm else false) ∧
    (routedInput c u t).circular = (if (childRaw c.raw).extCirc then (u t).circular else false) ∧
    (routedInput c u t).control = (u t).control ∧
    (routedInput c u t).triggerOffset = (u t).triggerOffset := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem external_origin_delivery (d t : Nat) : externalOrigin d (t + d) = some t := by
  simp [externalOrigin]

/-- The BRAM path reports the original wrapper event even for equal payloads. -/
theorem storage_identity (c : CircuitConfig) (u : Nat → Inputs) (t : Nat)
    (hd : SnapshotFamily.isDram (childRaw c.raw) = false) :
    storageOrigins c u (t + effectiveDelay c.raw + (SnapshotFamily.plan (childRaw c.raw)).delayToStorage)
      = [some t] := by
  have h : (observation c u
      (t + effectiveDelay c.raw + (SnapshotFamily.plan (childRaw c.raw)).delayToStorage)).data.origins =
      [t + effectiveDelay c.raw] := by
    simpa only [observation, childConfig] using
      SnapshotFamily.storage_identity (childConfig c) (routedInput c u)
        (t + effectiveDelay c.raw) hd
  unfold storageOrigins
  rw [h]
  simp [external_origin_delivery]

theorem no_event_duplication (c : CircuitConfig) (u : Nat → Inputs) (t v : Nat)
    (hd : SnapshotFamily.isDram (childRaw c.raw) = false)
    (h : storageOrigins c u (t + effectiveDelay c.raw + (SnapshotFamily.plan (childRaw c.raw)).delayToStorage) =
      storageOrigins c u (v + effectiveDelay c.raw + (SnapshotFamily.plan (childRaw c.raw)).delayToStorage)) :
    t = v := by
  simpa [storage_identity c u t hd, storage_identity c u v hd] using h

theorem event_order (c : CircuitConfig) (a b : Nat) (h : a < b) :
    a + effectiveDelay c.raw + (SnapshotFamily.plan (childRaw c.raw)).delayToStorage <
      b + effectiveDelay c.raw + (SnapshotFamily.plan (childRaw c.raw)).delayToStorage := by omega

theorem storage_delivery (c : CircuitConfig) (u : Nat → Inputs) (t : Nat)
    (hd : SnapshotFamily.isDram (childRaw c.raw) = false) :
    (observation c u (t + effectiveDelay c.raw + (SnapshotFamily.plan (childRaw c.raw)).delayToStorage)).data.bits =
      pack (u t).data % 2 ^ SnapshotFamily.dataBits (childConfig c) := by
  have h : (observation c u
      (t + effectiveDelay c.raw + (SnapshotFamily.plan (childRaw c.raw)).delayToStorage)).data =
      SnapshotFamily.sourceData (childConfig c) (t + effectiveDelay c.raw)
        (routedInput c u (t + effectiveDelay c.raw)) := by
    simpa only [observation, childConfig] using
      SnapshotFamily.storage_latency (childConfig c) (routedInput c u)
        (t + effectiveDelay c.raw) hd
  rw [h]
  simp only [SnapshotFamily.sourceData, SnapshotFamily.narrow, routedInput, route,
    aligned_payload, packPayload]
  rw [Nat.mod_eq_of_lt (packing_width (u t).data)]

theorem storage_no_truncation (c : CircuitConfig) (u : Nat → Inputs) (t : Nat)
    (hd : SnapshotFamily.isDram (childRaw c.raw) = false)
    (hw : totalWidth (u t).data ≤ SnapshotFamily.dataBits (childConfig c)) :
    (observation c u (t + effectiveDelay c.raw + (SnapshotFamily.plan (childRaw c.raw)).delayToStorage)).data.bits =
      pack (u t).data := by
  rw [storage_delivery c u t hd]
  exact Nat.mod_eq_of_lt (packing_fits_width _ _ hw)

theorem source_typed_extra_exact (c : CircuitConfig) (u : Nat → Inputs)
    (h : SourceTyped c u) (p e : Fields)
    (hr : sourceResolution c.raw = .resolved p (some e)) (t : Nat) :
    pack (u t).extra % 2 ^ 32 = pack (u t).extra := by
  rcases h with ⟨p', e', hres, _, _, _, hextra⟩
  rw [hr] at hres
  cases hres
  have hb := resolution_extra_bound c.raw p e hr
  have hf := fieldsFit_width e (u t).extra (hextra.2 t)
  apply extra_cast_exact
  omega

theorem source_typed_storage_exact (c : CircuitConfig) (u : Nat → Inputs)
    (h : SourceTyped c u) (t : Nat)
    (hd : SnapshotFamily.isDram (childRaw c.raw) = false) :
    (observation c u (t + effectiveDelay c.raw + (SnapshotFamily.plan (childRaw c.raw)).delayToStorage)).data.bits =
      pack (u t).data := by
  rcases h with ⟨p, e, hr, _, _, hp, _⟩
  have hb := resolution_primary_bound c.raw p e hr
  have hf := fieldsFit_width p (u t).data (hp t)
  apply storage_no_truncation c u t hd
  change totalWidth (u t).data ≤ (SnapshotFamily.dimensions (childRaw c.raw)).dataWidth.toNat
  simp only [SnapshotFamily.dimensions, SnapshotFamily.effectiveWidth, hd, Bool.false_eq_true,
    ↓reduceIte]
  change totalWidth (u t).data ≤ c.raw.snapshot.dataWidth.toNat
  omega

end Casper.Blocks.BitfieldSnapshot

namespace Casper.Blocks.BitfieldSnapshot
namespace Simulink
open Casper.Simulink

abbrev Gateways := SnapshotFamily.Simulink.Gateways

def extraCount (c : CircuitConfig) : Nat :=
  if c.raw.snapshot.value then c.raw.extra.names.length else 0

inductive Pin (c : CircuitConfig)
  | primary (i : Fin c.raw.primary.names.length)
  | extra (i : Fin (extraCount c))
  | we | trig
  | stop (h : wrapperCircular c.raw = true)
  | arm (h : (childRaw c.raw).extArm = true)
  | circ (h : (childRaw c.raw).extCirc = true)

def fieldTy (f : Fields) (i : Nat) : Casper.HW.Ty :=
  let w := (f.widths.getD i 0).toNat
  let bp := f.bps.getD i 0
  match f.types.getD i 0 with
  | 2 => flagTy
  | 1 => signedTy w bp
  | _ => unsignedTy w bp

def inputs (c : CircuitConfig) : Ports :=
  ⟨Pin c, fun
    | .primary i => fieldTy (normalized c.raw.primary) i.val
    | .extra i => fieldTy (normalized c.raw.extra) i.val
    | _ => flagTy, false⟩

/-- The regenerated wrapper exports the named arm signal. -/
def outputs : Ports := noSync (single flagTy)

def toChunk {w : Nat} (v : BitVec w) : Chunk := ⟨w, v.toFin⟩

def pins {c : CircuitConfig} (g : Nat → Gateways) (x : Stream (inputs c)) (t : Nat) :
    Inputs where
  data := List.ofFn fun i => toChunk ((x t).data (.primary i))
  extra := List.ofFn fun i => toChunk ((x t).data (.extra i))
  write := (x t).data .we == 1
  trigger := (x t).data .trig == 1
  stop := if h : wrapperCircular c.raw then (x t).data (.stop h) == 1 else false
  arm := if h : (childRaw c.raw).extArm then (x t).data (.arm h) == 1 else false
  circular := if h : (childRaw c.raw).extCirc then (x t).data (.circ h) == 1 else false
  control := (g t).control.toNat
  triggerOffset := (g t).offset.toNat
  dramReady := (g t).ready

def block (c : CircuitConfig) (g : Nat → Gateways) : SimulinkBlock (inputs c) outputs :=
  ⟨fun x t => ⟨fun _ => BitVec.ofBool (armOut c (pins g x) t), false⟩⟩

theorem spec (c : CircuitConfig) (g : Nat → Gateways) (x : Stream (inputs c)) (t : Nat) :
    ((block c g).run x t).data () =
      BitVec.ofBool (SnapshotFamily.sourceArm (childConfig c) (inputSpec c (pins g x) t)) :=
  congrArg BitVec.ofBool (congrArg SnapshotFamily.Observation.arm
    ((full_contract c (pins g x)).2.2 t))

end Simulink
end Casper.Blocks.BitfieldSnapshot
