import CasperLean.Mathlib
import CasperLean.Blocks.AdderTreeRunCorrectness
import CasperLean.Blocks.AdderTreeProofs
import CasperLean.Blocks.AdderTreeSource
import CasperLean.Blocks.AdderTreeHistory
import CasperLean.Blocks.AdderTreeFixed
import CasperLean.Blocks.AdderTreeEnabled
import CasperLean.Blocks.AdderTreeFloat

/-!
Public contract for the existing fixed, non-enabled `adderTree` executable.
The mode rejections and negative-latency clamping are exposed explicitly below.
The independent arithmetic specification contains no call to the generator,
node interpreter, or tree-signal implementation.
-/

namespace Casper.Blocks.AdderTreeFamily

open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The physical sample, with the repository's absent-value convention. -/
def sample (streams : Array (Array (Option TV))) (port t : ℕ) : Option TV :=
  ((streams[port]?.bind (·[t]?)).getD none)

/-- Independent mathematical frame sum: every lane is present exactly once. -/
def frameSum (N w : ℕ) (x : Fin N → ℕ → ℕ) (s : ℕ) : ℤ :=
  ∑ i : Fin N, ofBits true w (x i s)

/-- Advertised wall-clock latency, also proved to be the generated loop depth. -/
def latency (N L : ℕ) : ℕ := ceilLog2 N * L

/-- Public arithmetic contract, independent of the executable stage pairing. -/
def dataWord (N L w : ℕ) (bp : ℤ) (x : Fin N → ℕ → ℕ) (t : ℕ) : TV :=
  ⟨{ w := w + ceilLog2 N, arith := .signed, bp := bp },
    toBits (w + ceilLog2 N)
      (if latency N L ≤ t then frameSum N w x (t - latency N L) else 0)⟩

/-- Sync is an ordinary wall-clock delay, not an enable-count or reset signal. -/
def syncWord (N L : ℕ) (ty : Ty) (x : ℕ → ℕ) (t : ℕ) : TV :=
  ⟨ty, if latency N L ≤ t then x (t - latency N L) else 0⟩

/-- Exact public port count and all public samples on a supplied finite prefix. -/
structure SignedContract (N L w : ℕ) (bp : ℤ) (syncTy : Ty)
    (sync : ℕ → ℕ) (x : Fin N → ℕ → ℕ) (T : ℕ)
    (streams : Array (Array (Option TV))) : Prop where
  port_count : streams.size = 2
  data : ∀ t ≤ T, sample streams 1 t = some (dataWord N L w bp x t)
  sideband : ∀ t ≤ T, sample streams 0 t = some (syncWord N L syncTy sync t)

/-- Principal result for the historical supported branch. The hypotheses concern
only positive widths/counts and the supplied input prefix. No child contract,
runner equivalence, output condition, or behavior after T is assumed. -/
theorem signed_sem_contract (N L w : ℕ) (bp : ℤ) (first : Bool) (impl : String)
    (hN : 0 < N) (hw : 0 < w) (ins : Array ATRStream) (fuel T : ℕ)
    (syncTy : Ty) (sync : ℕ → ℕ) (x : Fin N → ℕ → ℕ)
    (hfit : ∀ i t, t ≤ T → x i t < 2 ^ w)
    (hdata : ∀ i : Fin N, ∀ t ≤ T,
      sample ins (i.val + 1) t =
        some ⟨{ w := w, arith := .signed, bp := bp }, x i t⟩)
    (hsync : ∀ t ≤ T, sample ins 0 t = some ⟨syncTy, sync t⟩) :
    SignedContract N L w bp syncTy sync x T
      (Netlist.sem fuel (adderTree (adderTreeParams N L first impl)) ins T) := by
  constructor
  · rw [adderTree_sem N L first impl hN fuel ins T]
    rfl
  · intro t ht
    exact adderTree_sem_value N L w bp first impl hN hw ins fuel T x hfit hdata t ht
  · intro t ht
    exact adderTree_sem_sync_value N L first impl hN ins fuel T syncTy sync hsync t ht

/-- The independent contract applies to the actual generated Netlist.run. -/
theorem signed_run_contract (N L w : ℕ) (bp : ℤ) (first : Bool) (impl : String)
    (hN : 0 < N) (hw : 0 < w) (nl : Netlist AddV)
    (hg : adderTree (adderTreeParams N L first impl) = .ok nl)
    (ins : Array ATRStream) (T : ℕ) (syncTy : Ty) (sync : ℕ → ℕ)
    (x : Fin N → ℕ → ℕ) (hfit : ∀ i t, t ≤ T → x i t < 2 ^ w)
    (hdata : ∀ i : Fin N, ∀ t ≤ T,
      sample ins (i.val + 1) t =
        some ⟨{ w := w, arith := .signed, bp := bp }, x i t⟩)
    (hsync : ∀ t ≤ T, sample ins 0 t = some ⟨syncTy, sync t⟩) :
    SignedContract N L w bp syncTy sync x T (nl.run ins T) := by
  have h := signed_sem_contract N L w bp first impl hN hw ins 0 T
    syncTy sync x hfit hdata hsync
  simpa [hg, Netlist.sem] using h

/-- Decoding the actual produced word yields the exact integer sum itself. -/
theorem decoded_sem (N L w : ℕ) (bp : ℤ) (first : Bool) (impl : String)
    (hN : 0 < N) (hw : 0 < w) (ins : Array ATRStream) (fuel T : ℕ)
    (x : Fin N → ℕ → ℕ) (hfit : ∀ i t, t ≤ T → x i t < 2 ^ w)
    (hdata : ∀ i : Fin N, ∀ t ≤ T,
      sample ins (i.val + 1) t =
        some ⟨{ w := w, arith := .signed, bp := bp }, x i t⟩)
    (t : ℕ) (ht : t ≤ T) :
    (sample (Netlist.sem fuel (adderTree (adderTreeParams N L first impl)) ins T) 1 t).map
      TV.val = some (if latency N L ≤ t then frameSum N w x (t - latency N L) else 0) := by
  exact adderTree_sem_sum N L w bp first impl hN hw ins fuel T x hfit hdata t ht

/-- Every pipeline startup clock is present zero in the final widened type. -/
theorem signed_startup (N L w : ℕ) (bp : ℤ) (first : Bool) (impl : String)
    (hN : 0 < N) (hw : 0 < w) (ins : Array ATRStream) (fuel T : ℕ)
    (x : Fin N → ℕ → ℕ) (hfit : ∀ i t, t ≤ T → x i t < 2 ^ w)
    (hdata : ∀ i : Fin N, ∀ t ≤ T,
      sample ins (i.val + 1) t =
        some ⟨{ w := w, arith := .signed, bp := bp }, x i t⟩)
    (t : ℕ) (ht : t ≤ T) (hstart : t < latency N L) :
    sample (Netlist.sem fuel (adderTree (adderTreeParams N L first impl)) ins T) 1 t =
      some ⟨{ w := w + ceilLog2 N, arith := .signed, bp := bp }, 0⟩ := by
  exact adderTree_sem_startup N L w bp first impl hN hw ins fuel T x hfit hdata t ht hstart

/-- Input-side progress: every frame s is delivered at s+D when the legal input
prefix reaches that clock. No output-side service premise is required. -/
theorem signed_delivery (N L w : ℕ) (bp : ℤ) (first : Bool) (impl : String)
    (hN : 0 < N) (hw : 0 < w) (ins : Array ATRStream) (fuel T : ℕ)
    (x : Fin N → ℕ → ℕ) (hfit : ∀ i t, t ≤ T → x i t < 2 ^ w)
    (hdata : ∀ i : Fin N, ∀ t ≤ T,
      sample ins (i.val + 1) t =
        some ⟨{ w := w, arith := .signed, bp := bp }, x i t⟩)
    (s : ℕ) (hservice : s + latency N L ≤ T) :
    sample (Netlist.sem fuel (adderTree (adderTreeParams N L first impl)) ins T) 1
        (s + latency N L) =
      some ⟨{ w := w + ceilLog2 N, arith := .signed, bp := bp },
        toBits (w + ceilLog2 N) (frameSum N w x s)⟩ := by
  simpa [sample, frameSum, latency, delayed] using
    adderTree_sem_value N L w bp first impl hN hw ins fuel T x hfit hdata
      (s + latency N L) hservice

/-- One-based physical lane and source clock of each contributing term. Labels
are independent of payload equality. -/
def sourceEvent (N L t : ℕ) (i : Fin N) : Option (ℕ × ℕ) :=
  if latency N L ≤ t then some (i.val + 2, t - latency N L) else none

theorem sourceEvent_startup (N L t : ℕ) (ht : t < latency N L) (i : Fin N) :
    sourceEvent N L t i = none := by
  simp [sourceEvent, show ¬ latency N L ≤ t by omega]

theorem sourceEvent_delivery (N L s : ℕ) (i : Fin N) :
    sourceEvent N L (s + latency N L) i = some (i.val + 2, s) := by
  simp [sourceEvent]

/-- Equal payloads cannot identify distinct contributing physical lanes. -/
theorem sourceEvent_injective (N L t : ℕ) (ht : latency N L ≤ t) :
    Function.Injective (sourceEvent N L t) := by
  intro i j hij
  simp only [sourceEvent, ht, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hij
  apply Fin.ext
  omega

theorem delivery_clock_order (N L s r : ℕ) :
    s + latency N L < r + latency N L ↔ s < r := by omega

theorem delivery_clock_injective (N L : ℕ) :
    Function.Injective (fun s => s + latency N L) := by
  intro s r h
  exact Nat.add_right_cancel h

/-- Every lane-clock label is explicit in the actual arithmetic delivery
statement. The universal input valuation prevents a special equal-payload trace
from standing in for the event-indexed arithmetic identity. -/
theorem signed_delivery_events (N L w : ℕ) (bp : ℤ) (first : Bool) (impl : String)
    (hN : 0 < N) (hw : 0 < w) (ins : Array ATRStream) (fuel T : ℕ)
    (x : Fin N → ℕ → ℕ) (hfit : ∀ i t, t ≤ T → x i t < 2 ^ w)
    (hdata : ∀ i : Fin N, ∀ t ≤ T,
      sample ins (i.val + 1) t =
        some ⟨{ w := w, arith := .signed, bp := bp }, x i t⟩)
    (s : ℕ) (hservice : s + latency N L ≤ T) :
    (sample (Netlist.sem fuel (adderTree (adderTreeParams N L first impl)) ins T) 1
      (s + latency N L)).map TV.val = some (∑ i : Fin N, ofBits true w (x i s)) ∧
    (∀ i : Fin N, sourceEvent N L (s + latency N L) i = some (i.val + 2, s)) ∧
    Function.Injective (sourceEvent N L (s + latency N L)) := by
  refine ⟨?_, sourceEvent_delivery N L s, sourceEvent_injective N L _ (by omega)⟩
  simpa [frameSum] using
    decoded_sem N L w bp first impl hN hw ins fuel T x hfit hdata
      (s + latency N L) hservice

/-- The executable ignores fuel. This result covers Netlist.run, and does not
assume an unconditional equivalence to the recursive eval interpreter. -/
theorem sem_fuel_irrelevant (N L : ℕ) (first : Bool) (impl : String)
    (ins : Array ATRStream) (T fuel other : ℕ) :
    Netlist.sem fuel (adderTree (adderTreeParams N L first impl)) ins T =
      Netlist.sem other (adderTree (adderTreeParams N L first impl)) ins T := by
  rfl

/-- Unbounded operation on any legal stream: every observation is proved, with
no fixed upper bound on the operation or hidden assumption about a later cycle. -/
theorem stream_delivery (N L w : ℕ) (bp : ℤ) (first : Bool) (impl : String)
    (hN : 0 < N) (hw : 0 < w) (inp : ℕ → ℕ → Option TV)
    (x : Fin N → ℕ → ℕ) (hfit : ∀ i t, x i t < 2 ^ w)
    (hdata : ∀ i : Fin N, ∀ t,
      inp (i.val + 2) t = some ⟨{ w := w, arith := .signed, bp := bp }, x i t⟩)
    (nl : Netlist AddV) (hg : adderTree (adderTreeParams N L first impl) = .ok nl)
    (fuel s : ℕ) :
    (nl.out inp fuel 2 (s + latency N L)).map TV.val = some (frameSum N w x s) := by
  simpa [latency, frameSum, delayed] using
    adderTree_out_sum N L w bp first impl hN hw inp fuel (s + latency N L) x
      (fun i t _ => hfit i t) (fun i t _ => hdata i t) nl hg

private theorem two_pow_ge_two (w : ℕ) (hw : 0 < w) : 2 ≤ 2 ^ w := by
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
  rw [pow_succ]
  have : 0 < (2 : ℕ) ^ k := by positivity
  omega

private theorem signed_one (w : ℕ) (hw : 2 ≤ w) : ofBits true w 1 = 1 := by
  have hp := two_pow_ge_two (w - 1) (by omega)
  simp [ofBits, show ¬ 2 ^ (w - 1) ≤ (1 : ℕ) by omega]

/-- A productive nonzero witness for every positive N, every latency, and every
signed width at least two. All physical inputs are concrete constant +1 streams. -/
theorem productive_nonzero (N L w : ℕ) (bp : ℤ) (first : Bool) (impl : String)
    (hN : 0 < N) (hw : 2 ≤ w) (fuel : ℕ) :
    ∃ nl : Netlist AddV,
      adderTree (adderTreeParams N L first impl) = .ok nl ∧
      (nl.out (fun _ _ => some ⟨{ w := w, arith := .signed, bp := bp }, 1⟩)
        fuel 2 (latency N L)).map TV.val = some (N : ℤ) ∧
      (N : ℤ) ≠ 0 := by
  let nl := adderTreeDrawing N L first impl
  have hg : adderTree (adderTreeParams N L first impl) = .ok nl :=
    adderTree_generate N L first impl hN
  refine ⟨nl, hg, ?_, by omega⟩
  have hp := two_pow_ge_two w (by omega)
  have h := stream_delivery N L w bp first impl hN (by omega)
    (fun _ _ => some ⟨{ w := w, arith := .signed, bp := bp }, 1⟩)
    (fun _ _ => 1) (by intro i t; omega) (by intros; rfl) nl hg fuel 0
  simpa [frameSum, signed_one w hw] using h

/-- Signed negative values are productive even at width one. This witnesses
every positive-width class, including the class excluded by the +1 witness. -/
theorem productive_negative_all_widths (N L w : ℕ) (bp : ℤ) (first : Bool)
    (impl : String) (hN : 0 < N) (hw : 0 < w) (fuel : ℕ) :
    ∃ nl : Netlist AddV,
      adderTree (adderTreeParams N L first impl) = .ok nl ∧
      (nl.out
        (fun _ _ => some ⟨{ w := w, arith := .signed, bp := bp }, toBits w (-1)⟩)
        fuel 2 (latency N L)).map TV.val = some (-(N : ℤ)) ∧
      (-(N : ℤ)) < 0 := by
  let nl := adderTreeDrawing N L first impl
  have hg : adderTree (adderTreeParams N L first impl) = .ok nl :=
    adderTree_generate N L first impl hN
  have hp : (0 : ℤ) < 2 ^ (w - 1) := by positivity
  have hd : ofBits true w (toBits w (-1)) = -1 :=
    ofBits_toBits_signed w (-1) hw (by omega) (by omega)
  refine ⟨nl, hg, ?_, by omega⟩
  have h := stream_delivery N L w bp first impl hN hw
    (fun _ _ => some ⟨{ w := w, arith := .signed, bp := bp }, toBits w (-1)⟩)
    (fun _ _ => toBits w (-1)) (by intro i t; exact toBits_lt w (-1))
    (by intros; rfl) nl hg fuel 0
  simpa [frameSum, hd] using h

/-- Exact existing-model normalization, recorded as a limitation rather than
endorsed as a rule of the pinned MATLAB initializer. -/
theorem legacy_latency_toNat (p : AdderTreeP) :
    adderTree p = adderTree { p with latency := (p.latency.toNat : ℤ) } := by
  simp only [adderTree, Int.toNat_natCast]

theorem legacy_negative_latency_clamped (p : AdderTreeP) (L : ℤ) (hL : L ≤ 0) :
    adderTree { p with latency := L } = adderTree { p with latency := 0 } := by
  have hz : L.toNat = 0 := by omega
  simp only [adderTree, hz, Int.toNat_zero]

/-- Successful normalization of all positive integer counts in the existing
model's non-enabled, fixed branch, including its integer-latency clamp. -/
theorem legacy_normalized (p : AdderTreeP) (hf : p.floatingPoint = false)
    (hd : p.dvalidEn = false) (hn : 0 < p.nInputs) :
    adderTree p = .ok (adderTreeDrawing p.nInputs.toNat p.latency.toNat
      p.firstStageHdl p.adderImp) := by
  have hc : (p.nInputs.toNat : ℤ) = p.nInputs := Int.toNat_of_nonneg (by omega)
  have hp : { p with latency := (p.latency.toNat : ℤ) } =
      adderTreeParams p.nInputs.toNat p.latency.toNat p.firstStageHdl p.adderImp := by
    cases p
    simp_all [adderTreeParams]
  rw [legacy_latency_toNat p, hp]
  exact adderTree_generate _ _ _ _ (by omega)

/-- Exhaustive actual validation order of the historical executable. The first
two cases are omitted model scope, not source rejection cases. -/
theorem legacy_configuration_partition (p : AdderTreeP) :
    (p.floatingPoint = true ∧
      adderTree p = .error "adder_tree: floating point not modelled") ∨
    (p.floatingPoint = false ∧ p.dvalidEn = true ∧
      adderTree p = .error "adder_tree: dvalid_en not modelled") ∨
    (p.floatingPoint = false ∧ p.dvalidEn = false ∧ p.nInputs < 1 ∧
      adderTree p = .error "adder_tree_init.m: Index exceeds the number of array elements") ∨
    (p.floatingPoint = false ∧ p.dvalidEn = false ∧ 1 ≤ p.nInputs ∧
      adderTree p = .ok (adderTreeDrawing p.nInputs.toNat p.latency.toNat
        p.firstStageHdl p.adderImp)) := by
  rcases Bool.eq_false_or_eq_true p.floatingPoint with hf | hf
  · exact Or.inl ⟨hf, by simp [adderTree, hf]; rfl⟩
  · apply Or.inr
    rcases Bool.eq_false_or_eq_true p.dvalidEn with hd | hd
    · exact Or.inl ⟨hf, hd, by simp [adderTree, hf, hd]; rfl⟩
    · apply Or.inr
      by_cases hn : p.nInputs < 1
      · exact Or.inl ⟨hf, hd, hn, by simp [adderTree, hf, hd, hn]; rfl⟩
      · exact Or.inr ⟨hf, hd, by omega, legacy_normalized p hf hd (by omega)⟩

/-- Even the source singleton bypass is rejected by the old model when either
unsupported mask toggle is on. These witnesses prevent overstating coverage. -/
theorem legacy_singleton_mode_gap :
    adderTree { nInputs := 1, floatingPoint := true } =
      .error "adder_tree: floating point not modelled" ∧
    adderTree { nInputs := 1, dvalidEn := true } =
      .error "adder_tree: dvalid_en not modelled" := by
  constructor <;> rfl

theorem legacy_zero_rejected :
    adderTree { nInputs := 0 } =
      .error "adder_tree_init.m: Index exceeds the number of array elements" := by
  rfl


/-- The checked configuration space includes rejected draws, singletons,
both fixed implementations and floating trees without a parity restriction. -/
def FullFamilyBranch (p : SourceConfig) : Prop :=
  (validation p ≠ none ∧ sourceForConfig p = none) ∨
  (validation p = none ∧
    ((p.nInputs = 1 ∧ sourceForConfig p = some (.input 0) ∧ syncDelayLatency p = 0) ∨
     (2 ≤ p.nInputs ∧ p.floatingPoint = false ∧ p.dvalidEn = false ∧
      ∃ nl, adderTree (adderTreeParams p.nInputs.toNat p.latency.toNat
        (p.adderImp == "on" || p.firstStageHdl) p.adderImp) = .ok nl) ∨
     (2 ≤ p.nInputs ∧ p.floatingPoint = false ∧ p.dvalidEn = true ∧
      RunTopological (adderTreeEnabledNetlist p.nInputs.toNat p.latency.toNat
        (p.adderImp == "on" || p.firstStageHdl) p.adderImp)) ∨
     (2 ≤ p.nInputs ∧ p.floatingPoint = true ∧
      ∃ T, sourceForConfig p = some (.unsignedCast T) ∧
        T.leafCastWrapped = (List.range p.nInputs.toNat).map (fun i => (i, true)))))

theorem full_family_configuration_partition (p : SourceConfig) : FullFamilyBranch p := by
  by_cases hok : validation p = none
  · have hn := ((validation_exact p).mp hok).1
    refine Or.inr ⟨hok, ?_⟩
    by_cases h : p.nInputs = 1
    · left
      simp [h, sourceForConfig, hok, dataSource_one, syncDelayLatency, sourceStages_one]
    right
    cases hf : p.floatingPoint
    · cases hd : p.dvalidEn
      · exact Or.inl ⟨by omega, rfl, rfl, _, adderTree_generate _ _ _ _ (by omega)⟩
      · exact Or.inr (Or.inl ⟨by omega, rfl, rfl, adderTreeEnabledNetlist_topological _ _ _ _ (by omega)⟩)
    · obtain ⟨T, ht, hc⟩ := floating_all_cast p hf p.nInputs.toNat (by omega)
      exact Or.inr (Or.inr ⟨by omega, rfl, T, by simp [sourceForConfig, hok, ht], hc⟩)
  · exact Or.inl ⟨hok, rejected_no_source p hok⟩

/-- **Complete fixed, non-enabled contract for a resolved `SourceConfig`.** The generated
netlist is the legacy executable for the very same mask values (latency not clamped), the
Simulink ports resolve to `sync, din1..dinN` / `sync_out, dout`, both physical outputs are the
exact optional-data semantics, and the general fixed-point contract holds on `nl.run`. -/
theorem full_family_disabled_fixed_contract (p : SourceConfig) (hf : p.floatingPoint = false)
    (hd : p.dvalidEn = false) (hn : 0 < p.nInputs) (hL : 0 ≤ p.latency) :
    ∃ nl : Netlist AddV,
      adderTree (adderTreeParams p.nInputs.toNat p.latency.toNat
        (p.adderImp == "on" || p.firstStageHdl) p.adderImp) = .ok nl ∧
      adderTree ⟨p.nInputs, p.latency, p.adderImp == "on" || p.firstStageHdl, p.adderImp,
        p.dvalidEn, p.floatingPoint⟩ = .ok nl ∧
      (p.latency.toNat : ℤ) = p.latency ∧
      simulinkResolveInports [] p p.nInputs.toNat = .sync :: dinPorts p.nInputs.toNat ∧
      simulinkResolveOutports [] = [.syncOut, .dout] ∧
      (∀ (ins : Array ATRStream) (T t : ℕ), t ≤ T →
        ((nl.run ins T)[1]?.bind (·[t]?)).getD none =
          evalOptFixedTree p.latency.toNat ((List.range p.nInputs.toNat).map
            fun i => fun u => (ins[i+1]?.bind (·[u]?)).getD none) t ∧
        ((nl.run ins T)[0]?.bind (·[t]?)).getD none =
          optDelayStep (ceilLog2 p.nInputs.toNat * p.latency.toNat)
            (fun u => (ins[0]?.bind (·[u]?)).getD none) t) ∧
      (∀ (tys : Fin p.nInputs.toNat → Ty) (syncTy : Ty) (sync : ℕ → ℕ)
        (x : Fin p.nInputs.toNat → ℕ → ℕ) (T : ℕ) (ins : Array ATRStream),
        (∀ i, ∀ t ≤ T, FixedFitted ⟨tys i, x i t⟩) →
        (∀ t ≤ T, (ins[0]?.bind (·[t]?)).getD none = some ⟨syncTy, sync t⟩) →
        (∀ i : Fin p.nInputs.toNat, ∀ t ≤ T,
          (ins[i.val+1]?.bind (·[t]?)).getD none = some ⟨tys i, x i t⟩) →
        GeneralFixedContract p.nInputs.toNat p.latency.toNat tys syncTy sync x T
          (nl.run ins T)) := by
  have hN : 0 < p.nInputs.toNat := by omega
  have hg := adderTree_generate p.nInputs.toNat p.latency.toNat
    (p.adderImp == "on" || p.firstStageHdl) p.adderImp hN
  have hnc : (p.nInputs.toNat : ℤ) = p.nInputs := Int.toNat_of_nonneg (by omega)
  have hlc : (p.latency.toNat : ℤ) = p.latency := Int.toNat_of_nonneg hL
  refine ⟨_, hg, ?_, hlc, resolved_inports_fresh_disabled p hd _, resolved_outports_always.1,
    fun ins T t ht => adderTree_run_optional_exact _ _ _ _ hN _ hg ins T t ht,
    fun tys syncTy sync x T ins hfit hsync hx =>
      general_fixed_run_contract _ _ _ _ hN _ hg tys syncTy sync x T ins hfit hsync hx⟩
  rw [hf, hd, ← hnc, ← hlc]
  exact hg

/-- **Complete fixed, enabled contract for a resolved `SourceConfig`.** The enabled netlist is
run-topological, its inport/outport numbers agree with Simulink's resolved port tables
(`dv_in, sync, din1..dinN` for every positive count; `sync_out, dout`), fixed mode
uses no floating fraction, and the master all-count enabled contract holds on `Netlist.run`. -/
theorem full_family_enabled_fixed_contract (p : SourceConfig) (hf : p.floatingPoint = false)
    (hd : p.dvalidEn = true) (hn : 0 < p.nInputs) (hL : 0 ≤ p.latency) :
    (p.latency.toNat : ℤ) = p.latency ∧
    selectedFraction p = 24 ∧
    RunTopological (adderTreeEnabledNetlist p.nInputs.toNat p.latency.toNat
      (p.adderImp == "on" || p.firstStageHdl) p.adderImp) ∧
    (2 ≤ p.nInputs.toNat →
      simulinkResolveInports [] p p.nInputs.toNat = .dvIn :: .sync :: dinPorts p.nInputs.toNat) ∧
    (p.nInputs.toNat = 1 → simulinkResolveInports [] p p.nInputs.toNat = [.dvIn, .sync, .din 0]) ∧
    simulinkResolveOutports [] = [.syncOut, .dout] ∧
    (∀ k (hk : k < (simulinkResolveInports [] p p.nInputs.toNat).length),
      (adderTreeEnabledNetlist p.nInputs.toNat p.latency.toNat
        (p.adderImp == "on" || p.firstStageHdl) p.adderImp).prim
          (portBlock (simulinkResolveInports [] p p.nInputs.toNat)[k]) =
        some (.inport (k + 1))) ∧
    (∀ k (hk : k < (simulinkResolveOutports []).length),
      (adderTreeEnabledNetlist p.nInputs.toNat p.latency.toNat
        (p.adderImp == "on" || p.firstStageHdl) p.adderImp).prim
          (portBlock (simulinkResolveOutports [])[k]) =
        some (.outport (k + 1))) ∧
    (∀ (tys : Fin p.nInputs.toNat → Ty) (syncTy : Ty) (sync : ℕ → ℕ) (en : ℕ → Bool)
      (x : Fin p.nInputs.toNat → ℕ → ℕ) (T : ℕ) (ins : Array EStream),
      (∀ i, ∀ t ≤ T, FixedFitted ⟨tys i, x i t⟩) →
      (∀ t ≤ T, syncInput p.nInputs.toNat ins t = some ⟨syncTy, sync t⟩) →
      (2 ≤ p.nInputs.toNat → 0 < p.latency.toNat →
        ∀ u < T, enBit ((ins[0]?.bind (·[u]?)).getD none) = some (en u)) →
      (∀ i : Fin p.nInputs.toNat, ∀ t ≤ T,
        (ins[i.val + enHdr p.nInputs.toNat + 1]?.bind (·[t]?)).getD none =
          some ⟨tys i, x i t⟩) →
      EnabledAllCountContract p.nInputs.toNat p.latency.toNat tys syncTy sync en x T
        ((adderTreeEnabledNetlist p.nInputs.toNat p.latency.toNat
          (p.adderImp == "on" || p.firstStageHdl) p.adderImp).run ins T)) := by
  have hN : 0 < p.nInputs.toNat := by omega
  obtain ⟨hin, hout⟩ := adderTreeEnabledNetlist_ports_resolved p.nInputs.toNat p.latency.toNat
    (p.adderImp == "on" || p.firstStageHdl) p.adderImp hN p hd
  refine ⟨Int.toNat_of_nonneg hL, fixed_fraction p hf,
    adderTreeEnabledNetlist_topological _ _ _ _ hN,
    fun h2 => resolved_inports_fresh_enabled_multi p hd _ h2,
    fun h1 => by rw [h1]; exact resolved_inports_fresh_enabled_one p hd,
    resolved_outports_always.1, hin, hout,
    fun tys syncTy sync en x T ins hfit hsync hen hx =>
      enabled_all_count_run_contract _ _ _ _ hN tys syncTy sync en x T ins hfit hsync hen hx⟩

/-! ## Physical drawing at ae0a1f9e. The stream netlists above normalize
zero-register enables and bypasses. Here the pins describe the exact drawing.
All drivers have a single output. The sink form of Assert has no output. -/

inductive Device where
  | input (port : Nat)
  | output (port : Nat)
  | delay (cycles : Int) (retime enabled : Bool)
  | add (settings : AddSettings) (pipeline rpm : Bool)
  | unsigned (bp : Int)
  | width (bits : Nat) (outputOn : Bool)
  | floatIn (bp : Int)
  | terminator
  deriving DecidableEq, Repr

structure Component where
  name : String
  device : Device
  drivers : List String
  deriving DecidableEq, Repr

def enablePin (p : SourceConfig) : List String := if gate p then ["dv_in"] else []

def syncDraw (p : SourceConfig) : List Component :=
  if syncDelayLatency p = 0 then
    [⟨"sync_out", .output 1, ["sync"]⟩] ++
      if p.dvalidEn then [⟨"dv_term", .terminator, ["dv_in"]⟩] else []
  else
    [⟨"sync_delay", .delay (syncDelayLatency p) true (gate p), "sync" :: enablePin p⟩,
     ⟨"sync_out", .output 1, ["sync_delay"]⟩]

def laneDraw (p : SourceConfig) (i : Nat) : List Component :=
  let suffix := toString (i+1)
  let din := "din" ++ suffix
  let raw := "raw" ++ suffix
  let check := "width" ++ suffix
  let multi := decide (1 < p.nInputs)
  if p.floatingPoint then
    let (front, driver) := match packedWidth p with
      | none => ([], din)
      | some w => (([⟨raw, .unsigned 0, [din]⟩, ⟨check, .width w multi, [raw]⟩] : List Component), check)
    front ++ if multi then [⟨"reint" ++ suffix, .floatIn (selectedFraction p), [driver]⟩] else []
  else []

def operand (p : SourceConfig) (o : Nat) : String :=
  let n := p.nInputs.toNat
  if o < n then
    (if p.floatingPoint && 1 < n then "reint" else "din") ++ toString (o+1)
  else (if isAdderOp n o then "addr" else "dly") ++ toString (o-n+1)

def operation (p : SourceConfig) (o : Nat) : Component :=
  let n := p.nInputs.toNat
  let l := leftOp n o
  if isAdderOp n o then
    ⟨operand p o, .add (addSettings p (decide (o < n + adderStageCount n))) true true,
      operand p l :: operand p (l+1) :: enablePin p⟩
  else ⟨operand p o, .delay p.latency true (gate p), operand p l :: enablePin p⟩

def outputDraw (p : SourceConfig) : List Component :=
  let last := operand p (adderOps p.nInputs.toNat - 1)
  if p.floatingPoint && 1 < p.nInputs then
    [⟨"reint_out", .unsigned 0, [last]⟩, ⟨"dout", .output 2, ["reint_out"]⟩]
  else [⟨"dout", .output 2, [last]⟩]

def generatedNodes (p : SourceConfig) : List Component :=
  let n := p.nInputs.toNat
  (inportRequests p n).map (fun r => ⟨r.port.name, .input (r.explicitPort.getD 0), []⟩) ++
    syncDraw p ++ (List.range n).flatMap (laneDraw p) ++
    (List.range' n (adderOps n - n)).map (operation p) ++ outputDraw p

abbrev Connection := String × Nat × String × Nat

def generatedWires (p : SourceConfig) : List Connection :=
  (generatedNodes p).flatMap fun c =>
    c.drivers.zipIdx.map fun kv => (kv.1, 1, c.name, kv.2+1)

theorem wires_exact (p : SourceConfig) (src dst : String) (a b : Nat) :
    (src,a,dst,b) ∈ generatedWires p ↔
      a = 1 ∧ ∃ c ∈ generatedNodes p, c.name = dst ∧ ∃ j, b = j+1 ∧ c.drivers[j]? = some src := by
  simp only [generatedWires, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨c, hc, ⟨s,j⟩, h, rfl, rfl, rfl, rfl⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
    rw [List.getElem?_zipIdx, Nat.zero_add] at hi
    obtain ⟨v,hv,he⟩ := Option.map_eq_some_iff.mp hi
    cases he
    exact ⟨rfl, c, hc, rfl, j, rfl, hv⟩
  · rintro ⟨rfl, c, hc, rfl, j, rfl, hj⟩
    refine ⟨c,hc,(src,j),List.mem_iff_getElem?.mpr ⟨j, ?_⟩,rfl,rfl,rfl,rfl⟩
    simp [List.getElem?_zipIdx, hj]

theorem sync_draw_exact (p : SourceConfig) :
    let d := (Nat.clog 2 p.nInputs.toNat : Int) * p.latency
    syncDraw p =
      if d = 0 then
        if p.dvalidEn then [⟨"sync_out", .output 1, ["sync"]⟩, ⟨"dv_term", .terminator, ["dv_in"]⟩]
        else [⟨"sync_out", .output 1, ["sync"]⟩]
      else if p.dvalidEn = true ∧ 0 < p.latency then
        [⟨"sync_delay", .delay d true true, ["sync","dv_in"]⟩, ⟨"sync_out", .output 1, ["sync_delay"]⟩]
      else [⟨"sync_delay", .delay d true false, ["sync"]⟩, ⟨"sync_out", .output 1, ["sync_delay"]⟩] := by
  cases h : p.dvalidEn <;> by_cases hl : 0 < p.latency <;>
    simp [syncDraw, total_latency_exact, enablePin, gate, h, hl]

theorem lane_draw_exact (p : SourceConfig) (i : Nat) :
    let s := toString (i+1)
    laneDraw p i =
      if p.floatingPoint then
        if p.floatType = 2 then
          [⟨"raw" ++ s, .unsigned 0, ["din" ++ s]⟩,
           ⟨"width" ++ s, .width (p.expWidth + p.fracWidth).toNat (decide (1 < p.nInputs)), ["raw" ++ s]⟩] ++
          (if 1 < p.nInputs then [⟨"reint" ++ s, .floatIn p.fracWidth, ["width" ++ s]⟩] else [])
        else if 1 < p.nInputs then [⟨"reint" ++ s, .floatIn 24, ["din" ++ s]⟩] else []
      else [] := by
  cases h : p.floatingPoint <;> by_cases ht : p.floatType = 2 <;>
    simp [laneDraw, h, packedWidth, selectedFraction, ht]

theorem operand_exact (p : SourceConfig) (o : Nat) :
    let n := p.nInputs.toNat
    operand p o =
      if o < n then
        if p.floatingPoint = true ∧ 1 < p.nInputs then "reint" ++ toString (o+1)
        else "din" ++ toString (o+1)
      else match nodeInfo n o with
        | some (true, _) => "addr" ++ toString (o-n+1)
        | _ => "dly" ++ toString (o-n+1) := by
  dsimp only
  unfold operand isAdderOp
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  simp only [show 1 < p.nInputs.toNat ↔ 1 < p.nInputs by omega]
  by_cases ho : o < p.nInputs.toNat
  · simp only [ho, ↓reduceIte]; split <;> rfl
  · simp only [ho, ↓reduceIte]
    rcases nodeInfo p.nInputs.toNat o with _ | ⟨_ | _, _⟩ <;> rfl

theorem operation_exact (p : SourceConfig) (o l : Nat) (b : Bool)
    (h : nodeInfo p.nInputs.toNat o = some (b,l)) :
    let n := p.nInputs.toNat
    let g := decide (p.dvalidEn = true ∧ 0 < p.latency)
    let suffix := toString (o-n+1)
    operation p o =
      if b then
        ⟨"addr" ++ suffix, .add (addSettings p (decide (o-n < (n+1)/2))) true true,
          [operand p l, operand p (l+1)] ++ if g then ["dv_in"] else []⟩
      else ⟨"dly" ++ suffix, .delay p.latency true g,
          [operand p l] ++ if g then ["dv_in"] else []⟩ := by
  have hn := (nodeInfo_spec _ _ _ _ h).1
  have hc : o < p.nInputs.toNat + adderStageCount p.nInputs.toNat ↔
      o-p.nInputs.toNat < (p.nInputs.toNat+1)/2 := by unfold adderStageCount; omega
  dsimp only
  unfold operation
  rw [operand_exact p o]
  cases b <;> simp [isAdderOp, leftOp, h, Nat.not_lt.mpr hn, gate, enablePin, hc]

theorem output_exact (p : SourceConfig) :
    let r := operand p (adderOps p.nInputs.toNat - 1)
    outputDraw p =
      if p.floatingPoint = true ∧ 1 < p.nInputs then
        [⟨"reint_out", .unsigned 0, [r]⟩, ⟨"dout", .output 2, ["reint_out"]⟩]
      else [⟨"dout", .output 2, [r]⟩] := by simp [outputDraw]

theorem generated_nodes_exact (p : SourceConfig) :
    let n := p.nInputs.toNat
    let names := (if p.dvalidEn then [PortId.dvIn, .sync] else [.sync]) ++ (List.range n).map PortId.din
    generatedNodes p =
      names.zipIdx.map (fun kv => ⟨kv.1.name, .input (kv.2+1), []⟩) ++
      syncDraw p ++ (List.range n).flatMap (laneDraw p) ++
      (List.range' n (adderOps n-n)).map (operation p) ++ outputDraw p := by
  simp only [generatedNodes, inportRequests, List.map_map, Function.comp_def, Option.getD_some]
  cases hd : p.dvalidEn <;> simp [desiredInputs, hd, dinPorts]

theorem singleton_pins (p : SourceConfig) (h : p.nInputs = 1) (hd : p.dvalidEn = true) :
    ("dv_in",1,"dv_term",1) ∈ generatedWires p ∧
    ("sync",1,"sync_out",1) ∈ generatedWires p ∧
    ("din1",1,"dout",1) ∈ generatedWires p := by
  have hi : operand p 0 = "din1" := by simp [operand, h]; rfl
  have ho : outputDraw p = [⟨"dout", .output 2, ["din1"]⟩] := by
    simp [outputDraw, h, adderOps_of_le, hi]
  have hs : syncDraw p = [⟨"sync_out", .output 1, ["sync"]⟩, ⟨"dv_term", .terminator, ["dv_in"]⟩] := by
    simp [syncDraw, syncDelayLatency, h, sourceStages_one, hd]
  simp only [generatedWires, generatedNodes, hs, ho, List.flatMap_append, List.mem_append]
  simp

/-! ## Cache decisions, redraw and failure cut points -/

inductive Event where
  | munge (mode : Option Argument)
  | invalidate | deleteLines | prune (ports : List PortId)
  | draw (nodes : List Component) (wires : List Connection)
  | clean | annotate (s : String) | persist (key : StateKey)
  deriving DecidableEq, Repr

structure Result where
  error : Option DrawError
  cache : Option Cache
  trace : List Event
  deriving DecidableEq, Repr

def initializeTree (mask : String) (a : Arguments) (hashcell : StateKey → Nat) (old : Option Cache)
    (ports : List PortId) (library : Bool) (emptyError childError : Option DrawError) : Result :=
  let p := readConfig a
  if mask ≠ "adder_tree" then ⟨some .mask, old, []⟩
  else match (validation p).or emptyError with
  | some e => ⟨some e, old, []⟩
  | none =>
    if sameState hashcell old a then ⟨none, old, []⟩
    else
      let start := (if library then [] else [Event.munge (firstValue "munge" a)]) ++
        [.invalidate, .deleteLines, .prune (obsoleteInputs ports p p.nInputs.toNat)]
      match childError with
      | some e => ⟨some e, old.map (fun c => { c with hash := none }), start⟩
      | none =>
        ⟨none, if library then none else some ⟨3, some (hashcell (stateArgs a)), stateArgs a⟩,
          start ++ [.draw (generatedNodes p) (generatedWires p), .clean,
            .annotate ("latency " ++ toString (syncDelayLatency p)), .persist (stateArgs a)]⟩

theorem preflight_exact (mask : String) (a : Arguments) (f : StateKey → Nat)
    (c : Option Cache) (ports : List PortId) (lib : Bool) (err fault : Option DrawError)
    (h : mask ≠ "adder_tree" ∨ validation (readConfig a) ≠ none ∨ err ≠ none) :
    initializeTree mask a f c ports lib err fault =
      ⟨if mask = "adder_tree" then (validation (readConfig a)).or err else some .mask, c, []⟩ := by
  by_cases hm : mask = "adder_tree"
  · cases hv : validation (readConfig a) <;> cases err <;> simp_all [initializeTree]
  · simp [initializeTree, hm]

theorem hit_exact (a : Arguments) (f : StateKey → Nat) (ports : List PortId)
    (lib : Bool) (fault : Option DrawError) (h : validation (readConfig a) = none) :
    let saved := some (Cache.mk 3 (some (f (stateArgs a))) (stateArgs a))
    initializeTree "adder_tree" a f saved ports lib none fault = ⟨none,saved,[]⟩ := by
  simp [initializeTree, h, sameState]

theorem miss_exact (a : Arguments) (f : StateKey → Nat) (ports : List PortId)
    (lib : Bool) (c : Option Cache) (h : validation (readConfig a) = none)
    (hm : c ≠ some ⟨3, some (f (stateArgs a)), stateArgs a⟩) (fault : Option DrawError) :
    let p := readConfig a
    let before := (if lib then [] else [Event.munge (firstValue "munge" a)]) ++
      [.invalidate, .deleteLines, .prune (obsoleteInputs ports p p.nInputs.toNat)]
    initializeTree "adder_tree" a f c ports lib none fault =
      match fault with
      | some e => ⟨some e, c.map (fun prev => ⟨prev.version, none, prev.snapshot⟩), before⟩
      | none => ⟨none, if lib then none else some ⟨3, some (f (stateArgs a)), stateArgs a⟩,
          before ++ [.draw (generatedNodes p) (generatedWires p), .clean,
            .annotate ("latency " ++ toString ((Nat.clog 2 p.nInputs.toNat : Int) * p.latency)),
            .persist (stateArgs a)]⟩ := by
  cases fault <;> simp [initializeTree, h, cache_exact, hm, total_latency_exact]

/-! ## Cross-check each stage against indexed adjacent pairs -/

theorem stage_indexed (p : SourceConfig) (first : Bool) (xs : List SourceTree)
    (j : Nat) (h : j < (xs.length+1)/2) (d : SourceTree) :
    let cast := fun a => if p.floatingPoint = true ∧ first = true
      then SourceTree.floatCast (selectedFraction p) (packedWidth p) a else a
    (sourceStage p first xs).getD j d =
      if j < xs.length/2 then .add (addSettings p first)
        (cast (xs.getD (2*j) d)) (cast (xs.getD (2*j+1) d))
      else .delay p.latency (decide (p.dvalidEn = true ∧ 0 < p.latency)) (cast (xs.getD (2*j) d)) := by
  let f := fun a b => SourceTree.add (addSettings p first) (firstInput p first a) (firstInput p first b)
  let g := fun a => SourceTree.delay p.latency (gate p) (firstInput p first a)
  have he (ts : List SourceTree) : sourceStage p first ts = pairMap f g ts := by
    induction ts using List.twoStepInduction with
    | nil => rfl
    | singleton => rfl
    | cons_cons a b rest ih => rw [sourceStage, pairMap, ih]
  rw [he, pairMap_getD _ _ _ _ _ (by unfold adderStageCount; omega)]
  simp [f,g,firstInput,gate]

theorem reduction_step (p : SourceConfig) (b : Bool) (x y : SourceTree) (rest : List SourceTree) :
    reduceSource p b [] = none ∧ reduceSource p b [x] = some x ∧
    reduceSource p b (x::y::rest) = reduceSource p false (sourceStage p b (x::y::rest)) := by
  rw [reduceSource, reduceSource, reduceSource]; exact ⟨rfl,rfl,rfl⟩

theorem stable_origins (n l t : ℕ) (en : ℕ → Bool) (i : Fin n) :
    leafClock n l en i t =
      if Nat.clog 2 n * l = 0 then some t
      else ((List.range t).filter en).reverse[Nat.clog 2 n * l - 1]? := by
  rw [leafClock_aligned, ceilLog2_eq_clog]; rfl

theorem fixed_aligned_run (N L : ℕ) (first : Bool) (impl : String) (hN : 0 < N)
    (tys : Fin N → Ty) (sy : Ty) (sync : ℕ → ℕ) (en : ℕ → Bool) (x : Fin N → ℕ → ℕ) (T : ℕ)
    (ins : Array EStream) (hfit : ∀ i, ∀ t ≤ T, FixedFitted ⟨tys i, x i t⟩)
    (hsync : ∀ t ≤ T, (ins[1]?.bind (·[t]?)).getD none = some ⟨sy,sync t⟩)
    (hen : 2 ≤ N → 0 < L → ∀ u < T, enBit ((ins[0]?.bind (·[u]?)).getD none) = some (en u))
    (hx : ∀ i : Fin N, ∀ t ≤ T,
      (ins[i.val+2]?.bind (·[t]?)).getD none = some ⟨tys i,x i t⟩) (t : ℕ) (ht : t ≤ T) :
    let r := (adderTreeEnabledNetlist N L first impl).run ins T
    let d := Nat.clog 2 N * L
    let o := if d = 0 then some t else ((List.range t).filter en).reverse[d-1]?
    sample r 0 t = some ⟨sy, (o.map sync).getD 0⟩ ∧
    (sample r 1 t).map TV.val = some ((o.map (generalFrameSum N tys x)).getD 0) := by
  have c := enabled_all_count_run_contract N L first impl hN tys sy sync en x T ins hfit hsync hen hx
  dsimp only [sample]
  rw [c.sync_out t ht, c.dout t ht, Option.map_some, c.dout_val t ht, fixed_frame_aligned, ceilLog2_eq_clog]
  change _ = some (TV.mk sy (((enabledOriginStep (Nat.clog 2 N * L) en t).map sync).getD 0)) ∧
    _ = some (((enabledOriginStep (Nat.clog 2 N * L) en t).map (generalFrameSum N tys x)).getD 0)
  unfold enabledDelaySpec
  cases enabledOriginStep (Nat.clog 2 N * L) en t <;> exact ⟨rfl,rfl⟩

theorem custom_failure_order (p : SourceConfig) (h : p.floatingPoint = true) (ht : p.floatType = 2)
    (hn : 1 ≤ p.nInputs ∧ p.nInputs ≤ 9007199254740992)
    (hl : 0 ≤ p.latency ∧ p.latency ≤ 9007199254740992) :
    validation p =
      if ¬ (1 ≤ p.expWidth ∧ p.expWidth < 2147483648) then some .exponent
      else if ¬ (1 ≤ p.fracWidth ∧ p.fracWidth < 2147483648) then some .fraction
      else if p.nInputs < 2 then none
      else if ¬ (4 ≤ p.expWidth ∧ p.expWidth ≤ 16) then some .exponent
      else if ¬ (4 ≤ p.fracWidth ∧ p.fracWidth ≤ 64) then some .fraction
      else if 2 ^ (p.expWidth.toNat - 1) < p.fracWidth.toNat + 3 then some .normalize else none := by
  have he := Nat.lt_clog_iff_pow_lt (b := 2) (by decide : 1 < (2:Nat))
    (x := p.fracWidth.toNat + 3) (y := p.expWidth.toNat - 1)
  simp [validation, h, ht]
  split_ifs <;> first | rfl | omega


/-! ## Saved selectors, numeric decoding and failure propagation -/

def savedChoices : List (String × List String) :=
  [("adder_imp", ["Behavioral","Fabric","DSP48"]), ("float_type", ["single","custom"])]

def savedSelectors : List (String × String) :=
  [("mode","Addition"), ("precision","Full"), ("arith_type","Unsigned"),
   ("n_bits","16"), ("bin_pt","14"), ("quantization","Truncate"), ("overflow","Wrap"),
   ("use_carryin","off"), ("use_carryout","off"), ("rst","off"), ("dbl_ovrd","off"),
   ("DataTypeOverride","UseLocalSettings"), ("DataTypeOverrideAppliesTo","AllNumericTypes")]

theorem saved_controls :
    savedChoices.map Prod.fst = ["adder_imp","float_type"] ∧
    savedChoices.map Prod.snd = [["Behavioral","Fabric","DSP48"],["single","custom"]] ∧
    savedSelectors.map Prod.fst = ["mode","precision","arith_type","n_bits","bin_pt","quantization",
      "overflow","use_carryin","use_carryout","rst","dbl_ovrd","DataTypeOverride","DataTypeOverrideAppliesTo"] ∧
    savedSelectors.map Prod.snd = ["Addition","Full","Unsigned","16","14","Truncate","Wrap",
      "off","off","off","off","UseLocalSettings","AllNumericTypes"] ∧
    maskCall = [("n_inputs", .number "double" 2), ("csp_latency", .number "double" 1),
      ("adder_imp", .text "Fabric"), ("dvalid_en", .logical false), ("floating_point", .logical false),
      ("float_type", .number "double" 1), ("exp_width", .number "double" 0),
      ("frac_width", .number "double" 0), ("first_stage_hdl", .text "on")] := by decide

theorem saved_graph :
    generatedNodes maskDefaults =
     [⟨"sync",.input 1,[]⟩, ⟨"din1",.input 2,[]⟩, ⟨"din2",.input 3,[]⟩,
      ⟨"sync_delay",.delay 1 true false,["sync"]⟩, ⟨"sync_out",.output 1,["sync_delay"]⟩,
      ⟨"addr1",.add ⟨1,false,true,"Fabric"⟩ true true,["din1","din2"]⟩,
      ⟨"dout",.output 2,["addr1"]⟩] ∧
    generatedWires maskDefaults =
     [("sync",1,"sync_delay",1),("sync_delay",1,"sync_out",1),
      ("din1",1,"addr1",1),("din2",1,"addr1",2),("addr1",1,"dout",1)] := by decide +kernel

theorem decoded_fields (f : FloatFormat) (w : Nat) :
    let u := 2^(f.precision-1)
    let e := (w/u) % (2^f.exponent)
    let s := decide (w / 2^(f.exponent + f.precision - 1) % 2 = 1)
    let n := ((u + w%u) * 2^(e-1) : Nat)
    floatDecode f w = if e = 2^f.exponent-1 then
      (if w%u = 0 then .infinity s else .nan)
      else if e = 0 then .zero s else .finite (if s then -(n:Int) else (n:Int)) := by
  dsimp only
  unfold floatDecode floatMagnitude floatSign floatFraction floatExponent FloatFormat.sentinel
    FloatFormat.signBit FloatFormat.width FloatFormat.fracUnit FloatFormat.fracBits
  dsimp only
  split_ifs <;> rfl

theorem float_wire_exact (a b : WireVal) (p : Int) :
    reinterpretToFloat p a =
      (if p.toNat + 2 ≤ a.ty.width ∧ 2 ≤ p then
        some ⟨.float ⟨a.ty.width-p.toNat,p.toNat⟩,a.bits⟩ else none) ∧
    reinterpretToUnsigned a = ⟨.fixed a.ty.width false 0,a.bits⟩ ∧
    evalFloatAddWire a b =
      (match a.ty with
       | .fixed .. => none
       | .float f => if b.ty = .float f then some ⟨.float f,addFloat f a.bits b.bits⟩ else none) := by
  refine ⟨?_, rfl, ?_⟩
  · unfold reinterpretToFloat
    dsimp only
    split_ifs <;> first | rfl | omega
  · cases a with | mk x m =>
      cases b with | mk y n =>
        cases x <;> cases y <;> simp [evalFloatAddWire, eq_comm]

/-- Every node strictly propagates an unavailable operand, even when the
selected register has no service history and needs a startup type. -/
def unavailable (en : ℕ → Bool) (ins : ℕ → ℕ → Option WireVal) (a : SourceTree) :=
  ∀ t, evalFloatSourceTree en ins a t = none

theorem failure_step (en : ℕ → Bool) (ins : ℕ → ℕ → Option WireVal)
    (p : SourceConfig) (xs : List SourceTree) (first : Bool)
    (bad : ∃ a ∈ xs, unavailable en ins (firstInput p first a)) :
    ∃ a ∈ sourceStage p first xs, unavailable en ins a := by
  induction xs using List.twoStepInduction with
  | nil => simp at bad
  | singleton a =>
    simp only [List.mem_singleton, exists_eq_left, unavailable] at bad
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    intro t
    simp only [evalFloatSourceTree]
    split <;> [split <;> simp [bad]; rfl]
  | cons_cons a b xs ih =>
    obtain ⟨v,hv,hbad⟩ := bad
    simp only [List.mem_cons] at hv
    unfold unavailable at hbad
    rw [sourceStage]
    rcases hv with rfl | rfl | tail
    · refine ⟨_, List.mem_cons_self, ?_⟩
      intro t
      rw [evalFloatSourceTree]
      split <;> [split <;> simp [hbad]; rfl]
    · refine ⟨_, List.mem_cons_self, ?_⟩
      intro t
      rw [evalFloatSourceTree]
      split <;> [split <;> simp [hbad]; rfl]
    · obtain ⟨c,hc,h⟩ := ih ⟨v, tail, hbad⟩
      exact ⟨c,List.mem_cons_of_mem _ hc,h⟩

theorem failure_root (en : ℕ → Bool) (ins : ℕ → ℕ → Option WireVal)
    (p : SourceConfig) (xs : List SourceTree) (bad : ∃ a ∈ xs, unavailable en ins a) :
    ∃ a, reduceSource p false xs = some a ∧ unavailable en ins a := by
  match xs with
  | [] => simp at bad
  | [a] => simpa [reduceSource] using bad
  | a::b::xs =>
    rw [reduceSource]
    exact failure_root en ins p _ (failure_step en ins p _ false (by simpa [firstInput] using bad))
termination_by xs.length
decreasing_by rw [sourceStage_length]; simp; omega

theorem bad_lane_rejected (p : SourceConfig) (hf : p.floatingPoint = true)
    (ok : validation p = none) (en : ℕ → Bool) (ins : ℕ → ℕ → Option WireVal)
    (i : Nat) (hi : i < p.nInputs.toNat)
    (bad : ∀ t v, ins i t = some v → ∃ w, packedWidth p = some w ∧ v.ty.width ≠ w) (t : Nat) :
    evalFloatForConfig p en ins t = none := by
  have h (s : Nat) : (ins i s).bind (widthCheck (packedWidth p)) = none := by
    cases he : ins i s with
    | none => rfl
    | some v =>
      obtain ⟨w, hw, hne⟩ := bad s v he
      simp [hw, widthCheck, hne]
  by_cases one : p.nInputs = 1
  · have : i = 0 := by omega
    subst i
    simpa [evalFloatForConfig, sourceForConfig, ok, one, dataSource_one] using h t
  let xs := (List.range p.nInputs.toNat).map SourceTree.input
  have len : 2 ≤ xs.length := by simp [xs]; omega
  have hin : SourceTree.input i ∈ xs := List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  have hb : unavailable en ins (firstInput p true (.input i)) := by
    intro s
    simp [firstInput, hf, evalFloatSourceTree, h]
  obtain ⟨a, ha, hu⟩ := failure_root en ins p _ (failure_step en ins p xs true ⟨_,hin,hb⟩)
  unfold evalFloatForConfig sourceForConfig dataSource
  rw [ite_eq_left ok, reduceSource_true_eq p xs len, ha]
  simp [hf, show 1 < p.nInputs.toNat by omega, one, evalFloatSourceTree, hu t]

/-- The runner starts with current MaskValues. Warnings do not add slots. -/
def updateMask (render : Argument → String) (old : List (String × String)) (a : Arguments) :=
  (old.map (fun kv => (kv.1, loadSlot render kv.1 kv.2 a)),
   (a.map Prod.fst).filter fun k => !(old.map Prod.fst).contains k)

theorem update_mask_exact (render : Argument → String) (old : List (String × String))
    (a : Arguments) (k v : String) (i : Nat) (hi : old[i]? = some (k,v)) :
    (updateMask render old a).1[i]? =
      some (k, match firstValue k a.reverse with
        | none => v | some (.text s) => s | some x => render x) ∧
    (updateMask render old a).2 = (a.map Prod.fst).filter (fun s => decide (s ∉ old.map Prod.fst)) ∧
    (updateMask render maskValues a).1 = loadMask render a := by
  have hs (xs : Arguments) (prev : String) :
      loadSlot render k prev xs = match firstValue k xs.reverse with
        | none => prev | some (.text s) => s | some x => render x := by
    induction xs using List.reverseRecOn with
    | nil => rfl
    | append_singleton xs kv ih =>
      rcases kv with ⟨name,arg⟩
      rw [List.reverse_append, List.reverse_singleton, List.singleton_append, (first_value_exact ..).1]
      by_cases ne : name = k
      · subst name
        rw [ite_eq_left rfl, loader_last]
        cases arg <;> rfl
      · rw [ite_eq_right ne]
        have skip (ys : Arguments) (u : String) :
            loadSlot render k u (ys ++ [(name,arg)]) = loadSlot render k u ys := by
          induction ys generalizing u with
          | nil => simp [loadSlot, ne]
          | cons p ps h => simp [loadSlot, h]
        rw [skip, ih]
  simp [updateMask, hi, hs, loadMask]

inductive LinkChange where
  | disableLink | clearInitialization | disableParameters | freezeTuning | literalVariables | removeMask
  deriving DecidableEq, Repr

def linkChanges (library : Bool) (a : Arguments) : List LinkChange :=
  if library then [] else .disableLink :: match firstValue "munge" a with
    | some (.text "dumbdown") => [.clearInitialization,.disableParameters,.freezeTuning,.literalVariables]
    | some (.text "unmask") => [.removeMask]
    | _ => []

theorem link_changes_exact (lib : Bool) (a : Arguments) :
    linkChanges lib a = if lib then [] else if firstValue "munge" a = some (.text "unmask") then
      [.disableLink,.removeMask] else if firstValue "munge" a = some (.text "dumbdown") then
      [.disableLink,.clearInitialization,.disableParameters,.freezeTuning,.literalVariables]
    else [.disableLink] := by
  unfold linkChanges
  split <;> [rfl; split <;> simp_all]

/-- Repeated fields overwrite only the user-data parameter table. -/
def backPopulate (a : Arguments) (k : String) : Option (Arguments ⊕ Argument) :=
  match firstValue k (stateArgs a).2.reverse with
  | some v => some (.inr v)
  | none => if k = (stateArgs a).1.1 then some (.inl (stateArgs a).1.2) else none

theorem saved_parameters (a : Arguments) (k s : String) (v : Argument) :
    backPopulate (a ++ [(s,v)]) k = (if s = k then some (.inr v) else backPopulate a k) ∧
    backPopulate [] "defaults" = some (.inl directDefaults) ∧
    backPopulate [] "adder_tree_draw_version" = some (.inr (.number "double" 5)) ∧
    backPopulate [] "draw_version" = some (.inr (.number "double" 3)) := by
  refine ⟨?_,rfl,rfl,rfl⟩
  have h : (stateArgs (a ++ [(s,v)])).2 = (stateArgs a).2 ++ [(s,v)] := rfl
  unfold backPopulate
  rw [h, List.reverse_append, List.reverse_singleton, List.singleton_append, (first_value_exact ..).1]
  by_cases hs : s = k <;> simp only [hs, ↓reduceIte]; rfl

theorem delay_recovery :
    delaySample 1 #[none, witnessEnable 0, witnessEnable 1] witnessA 2 = none ∧
    delaySample 1 #[none, witnessEnable 0, witnessEnable 1] witnessA 3 = witnessA[2]?.getD none ∧
    delaySample 0 #[] witnessA 2 = witnessA[2]?.getD none := by decide +kernel

/-! ## Independent physical and arithmetic regressions -/

theorem direct_enable (args : Arguments) (n : Nat) :
    let p := readConfig (("dvalid_en",.text "on") :: args)
    p.dvalidEn = true ∧ simulinkResolveInports libraryTemplateInports p n =
      [.dvIn,.sync] ++ (List.range n).map PortId.din := by
  dsimp only
  rw [physical_inputs]
  simp only [read_config_exact, (first_value_exact ..).1, ↓reduceIte]
  exact ⟨rfl,rfl⟩

theorem enabled_implementation (p : SourceConfig) :
    enHw p.adderImp = (addSettings p true).hardware ∧
    enFirst p.firstStageHdl p.adderImp = (addSettings p true).behavioral ∧
    enBeh p.adderImp = (addSettings p false).behavioral := by
  rw [settings_exact, settings_exact]
  simp [enHw, enFirst, enBeh]

theorem complete_three_wiring :
    let p : SourceConfig := { nInputs := 3, floatingPoint := true, floatType := 2,
                              expWidth := 5, fracWidth := 11, dvalidEn := true }
    generatedWires p =
     [("sync",1,"sync_delay",1),("dv_in",1,"sync_delay",2),("sync_delay",1,"sync_out",1),
      ("din1",1,"raw1",1),("raw1",1,"width1",1),("width1",1,"reint1",1),
      ("din2",1,"raw2",1),("raw2",1,"width2",1),("width2",1,"reint2",1),
      ("din3",1,"raw3",1),("raw3",1,"width3",1),("width3",1,"reint3",1),
      ("reint1",1,"addr1",1),("reint2",1,"addr1",2),("dv_in",1,"addr1",3),
      ("reint3",1,"dly2",1),("dv_in",1,"dly2",2),
      ("addr1",1,"addr3",1),("dly2",1,"addr3",2),("dv_in",1,"addr3",3),
      ("addr3",1,"reint_out",1),("reint_out",1,"dout",1)] := by decide +kernel

def stalledHalf (n t : Nat) : Option Nat × Option Nat :=
  let p : SourceConfig := { nInputs := n, floatingPoint := true, floatType := 2,
                             expWidth := 5, fracWidth := 11, dvalidEn := true }
  let en := fun u => decide (u ≠ 1)
  let x := fun (_ u : Nat) => some (WireVal.mk (.fixed 16 true 3) (if u = 0 then 15360 else 16384))
  let s := fun u => some (WireVal.mk (.fixed 8 false 0) (u+1))
  ((evalFloatForConfig p en x t).map WireVal.bits, (evalFloatSyncForConfig p en s t).map WireVal.bits)

theorem floating_stall_results :
    stalledHalf 3 3 = (some 16896, some 1) ∧
    stalledHalf 4 3 = (some 17408, some 1) ∧
    stalledHalf 6 4 = (some 17920, some 1) ∧
    stalledHalf 10 5 = (some 18688, some 1) := by decide +kernel

theorem executable_settings (L : Nat) (beh : Bool) (hw : String) :
    (delayPrimitive L).kind = "xbsIndex_r4/Delay" ∧
    (delayPrimitive L).arity = 2 ∧
    (delayPrimitive L).params = [("latency",toString L),("reg_retiming","on"),("en","on")] ∧
    (Prim.enabled (.addTree L beh hw)).params =
      [("mode","Addition"), ("precision","Full"), ("latency",toString L), ("pipelined","on"),
       ("use_behavioral_HDL",if beh then "on" else "off"), ("use_rpm","on"),
       ("hw_selection",hw), ("en","on")] := by
  cases beh <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem executable_names (n L i : Nat) (first : Bool) (hw : String) :
    let g := adderTreeEnabledNetlist n L first hw
    [g.name .dvIn,g.name .sync,g.name .syncDelay,g.name .syncOut,g.name (.din i),
     g.name (.addr i),g.name (.dly i),g.name .dout] =
    ["dv_in","sync","sync_delay","sync_out","din" ++ toString i,
     "addr" ++ toString i,"dly" ++ toString i,"dout"] := rfl

theorem executable_wires (n L : Nat) (first : Bool) (hw : String) :
    let g := adderTreeEnabledNetlist n L first hw
    g.blocks.map Prod.fst = (List.range (adderOps n + 5)).map (enId n) ∧
    g.wires.map (fun w => (w.src,w.sp,w.dst,w.dp)) =
      (List.range (adderOps n + 5)).flatMap fun k =>
        (List.range (enSrcs n k).length).map fun j =>
          (enId n ((enSrcs n k).getD j 0),1,enId n k,j+1) := by
  have hs : enSize n = adderOps n + 5 := by unfold enSize enHdr; omega
  simp [adderTreeEnabledNetlist, hs, enWires, List.map_flatMap, Function.comp_def]
end Casper.Blocks.AdderTreeFamily
