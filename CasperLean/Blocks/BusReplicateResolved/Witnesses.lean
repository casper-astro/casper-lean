import CasperLean.Blocks.BusReplicateResolved.Identity

namespace Casper.Blocks.BusReplicateResolved
open Casper.HW

/-- Finite input prefixes of two independently chosen, unbounded histories. -/
def historyInputs (T : ℕ) (data misc : History) : Array (Array (Option TV)) :=
  #[«prefix» T data, «prefix» T misc]

theorem historyInputs_data (T t : ℕ) (data misc : History) (ht : t ≤ T) :
    inputSample (historyInputs T data misc) 0 t = data t := by
  simpa [inputSample,historyInputs] using prefix_at T t data ht

theorem historyInputs_misc (T t : ℕ) (data misc : History) (ht : t ≤ T) :
    inputSample (historyInputs T data misc) 1 t = misc t := by
  simpa [inputSample,historyInputs] using prefix_at T t misc ht

/-- Exactly the public input arity of an active drawing, including misc-off. -/
def activeInputs (p : P) (T : ℕ) (data misc : History) : Array (Array (Option TV)) :=
  if p.misc then historyInputs T data misc else #[«prefix» T data]

theorem activeInputs_size (p : P) (T : ℕ) (data misc : History) :
    (activeInputs p T data misc).size = (if p.misc then 2 else 1) := by
  cases hm : p.misc <;> simp [activeInputs,historyInputs,hm]

theorem activeInputs_data (p : P) (T t : ℕ) (data misc : History) (ht : t ≤ T) :
    inputSample (activeInputs p T data misc) 0 t = data t := by
  cases hm : p.misc <;> simpa [activeInputs,historyInputs,inputSample,hm] using prefix_at T t data ht

theorem activeInputs_misc (p : P) (T t : ℕ) (data misc : History) (ht : t ≤ T) :
    inputSample (activeInputs p T data misc) 1 t = if p.misc then misc t else none := by
  cases hm : p.misc
  · simp [activeInputs,inputSample,hm]
  · simpa [activeInputs,historyInputs,inputSample,hm] using prefix_at T t misc ht

/-- Actual execution of any finite prefix agrees with the independent history
contract. The history may have arbitrary absences and changing word types. -/
theorem active_history_data (c : Config) (p : P) (hc : classify c = .active p)
    (fuel T t : ℕ) (data misc : History) (ht : t ≤ T) :
    inputSample (Netlist.sem fuel («initialize» c) (historyInputs T data misc) T) 0 t =
      dataSpec p.replication p.latency data t := by
  rw [active_data c p hc fuel T t _ ht]
  apply dataSpec_causal
  intro u hu
  exact historyInputs_data T u data misc (le_trans hu ht)

theorem active_history_misc (c : Config) (p : P) (hc : classify c = .active p)
    (fuel T t : ℕ) (data misc : History) (ht : t ≤ T) :
    inputSample (Netlist.sem fuel («initialize» c) (historyInputs T data misc) T) 1 t =
      if p.misc then miscSpec p.latency misc t else none := by
  rw [active_misc c p hc fuel T t _ ht]
  by_cases hm : p.misc = true
  · simp only [hm,ite_true]
    apply miscSpec_causal
    intro u hu
    exact historyInputs_misc T u data misc (le_trans hu ht)
  · simp [hm]

/-- No finite horizon limits the theorem: extending a supplied input prefix
preserves every earlier output on both public ports. -/
theorem active_prefix_consistency (c : Config) (p : P) (hc : classify c = .active p)
    (nl : Netlist BR) (hg : «initialize» c = .ok nl)
    (T U t : ℕ) (data misc : History) (ht : t ≤ T) (hu : t ≤ U) :
    inputSample (nl.run (historyInputs T data misc) T) 0 t =
      inputSample (nl.run (historyInputs U data misc) U) 0 t ∧
    inputSample (nl.run (historyInputs T data misc) T) 1 t =
      inputSample (nl.run (historyInputs U data misc) U) 1 t := by
  have hdT := active_history_data c p hc 0 T t data misc ht
  have hdU := active_history_data c p hc 0 U t data misc hu
  have hmT := active_history_misc c p hc 0 T t data misc ht
  have hmU := active_history_misc c p hc 0 U t data misc hu
  rw [hg] at hdT hdU hmT hmU
  exact ⟨hdT.trans hdU.symm,hmT.trans hmU.symm⟩

/-- Fixed-type hardware-style input histories have exact zero startup and
L-cycle delivery at every clock, for both data and the optional misc port. -/
theorem active_fixed_type (c : Config) (p : P) (hc : classify c = .active p)
    (fuel T t : ℕ) (dataTy miscTy : Ty) (dataBits miscBits : ℕ → ℕ) (ht : t ≤ T) :
    let ins := historyInputs T (fun u => some ⟨dataTy,dataBits u⟩)
      (fun u => some ⟨miscTy,miscBits u⟩)
    inputSample (Netlist.sem fuel («initialize» c) ins T) 0 t =
      some ⟨{w := p.replication*dataTy.w},
        if p.latency ≤ t then packedBits p.replication dataTy.w (dataBits (t-p.latency)) else 0⟩ ∧
    inputSample (Netlist.sem fuel («initialize» c) ins T) 1 t =
      if p.misc then some ⟨miscTy,if p.latency ≤ t then miscBits (t-p.latency) else 0⟩ else none := by
  dsimp only
  rw [active_history_data c p hc fuel T t _ _ ht,
    active_history_misc c p hc fuel T t _ _ ht,
    dataSpec_fixed_type,miscSpec_fixed_type]
  exact ⟨rfl,rfl⟩

/-- Every active configuration has a fitted, nonzero productive execution of
the actual initialized netlist, at every event clock and any sufficient horizon.
The conclusion includes the complete numerical/metadata/lane contract. -/
theorem active_productive_witness (c : Config) (p : P) (hc : classify c = .active p)
    (event T : ℕ) (ht : event+p.latency ≤ T) :
    ∃ nl, «initialize» c = .ok nl ∧
      (activeInputs p T (fun _ => some witnessWord) (fun _ => some witnessWord)).size =
        (if p.misc then 2 else 1) ∧
      inputSample (nl.run (activeInputs p T (fun _ => some witnessWord)
        (fun _ => some witnessWord)) T) 0 (event+p.latency) =
          some (packedWord p.replication witnessWord) ∧
      inputSample (nl.run (activeInputs p T (fun _ => some witnessWord)
        (fun _ => some witnessWord)) T) 1 (event+p.latency) =
          (if p.misc then some witnessWord else none) ∧
      Fitted witnessWord ∧ 0 < (packedWord p.replication witnessWord).bits ∧
      WordContract p.replication witnessWord (packedWord p.replication witnessWord) := by
  obtain ⟨nl,hg,_⟩ := active_structure c p hc
  let ins := activeInputs p T (fun _ => some witnessWord) (fun _ => some witnessWord)
  have hdata : ∀ t ≤ T, inputSample ins 0 t = some witnessWord := by
    intro t ht
    exact activeInputs_data p T t _ _ ht
  have hw : PresentWindow p.latency (inputSample ins 0) (event+p.latency) := by
    intro t _ hhi
    exact ⟨witnessWord,hdata t (le_trans hhi ht)⟩
  have hd := active_delivery c p hc 0 T event ins witnessWord ht hw (hdata event (by omega))
  have hmout := active_misc c p hc 0 T (event+p.latency) ins ht
  rw [hg] at hd hmout
  simp only [Netlist.sem] at hd hmout
  have hmvalue : inputSample (nl.run ins T) 1 (event+p.latency) =
      (if p.misc then some witnessWord else none) := by
    rw [hmout]
    by_cases hm : p.misc = true
    · simp only [hm,ite_true]
      apply miscSpec_delivery
      · simpa [ins,hm] using activeInputs_misc p T event
          (fun _ => some witnessWord) (fun _ => some witnessWord) (by omega)
      · refine ⟨witnessWord,?_⟩
        simpa [ins,hm] using activeInputs_misc p T (event+p.latency)
          (fun _ => some witnessWord) (fun _ => some witnessWord) ht
    · simp [hm]
  have hf : Fitted witnessWord := by change (1 : ℕ) < 2^1; decide
  exact ⟨nl,hg,activeInputs_size p T _ _,hd,hmvalue,hf,
    packedBits_one_positive p.replication 1 (active_parameters c p hc).2.1,
    packedWord_contract _ _ hf⟩

/-- A resolved-model family of productive configurations at all positive sizes
and arbitrary latency/mode settings. Unit fanouts are a satisfiability witness;
they are not asserted to be MATLAB root results for arbitrary replication. -/
def witnessConfig (R L : ℕ) (misc behavioral : Bool) : Config :=
  ⟨some (Int.ofNat R),Int.ofNat L,if misc then "on" else "off",
    if behavioral then "behavioral" else "core",1,1⟩

theorem witnessConfig_active (R L : ℕ) (hR : 0 < R) (misc behavioral : Bool) :
    classify (witnessConfig R L misc behavioral) =
      .active ⟨R,L,misc,behavioral,1,1⟩ := by
  cases misc <;> cases behavioral <;>
    simp [classify,witnessConfig,Config.resolve,P.Usable,Nat.ne_of_gt hR]

/-- Source-root-shaped arbitrary-latency witness: R=1 has floor/ceil fanout 1. -/
theorem one_lane_arbitrary_latency (L : ℕ) (misc behavioral : Bool) :
    classify (witnessConfig 1 L misc behavioral) =
      .active ⟨1,L,misc,behavioral,1,1⟩ :=
  witnessConfig_active 1 L (by decide) misc behavioral

/-- No fanout is consumed by the final forced stage at latency one, so zero
resolved fanouts are legal here for every positive replication count. -/
theorem one_cycle_any_positive_size (R : ℕ) (hR : 0 < R) (misc implementation : String)
    (first later : ℕ) :
    classify ⟨some (Int.ofNat R),1,misc,implementation,first,later⟩ =
      .active ⟨R,1,misc == "on",implementation == "behavioral",first,later⟩ := by
  simp [classify,Config.resolve,P.Usable,Nat.ne_of_gt hR]

theorem initializer_fallback_active :
    classify initializerFallbacks = .active ⟨8,4,true,false,1,2⟩ := by
  rfl

theorem library_default_empty : classify libraryDefaults = .empty := by rfl

/-- A concrete actual-run witness exposes a plausible but false L-cycle data
model that ignores intermediate missing samples. Misc remains present. -/
theorem active_hole_witness (R : ℕ) (hR : 0 < R) :
    inputSample (Netlist.sem 0 («initialize» (witnessConfig R 2 true false))
      (historyInputs 2 holeHistory holeHistory) 2) 0 2 = none ∧
    inputSample (Netlist.sem 0 («initialize» (witnessConfig R 2 true false))
      (historyInputs 2 holeHistory holeHistory) 2) 1 2 = some witnessWord := by
  have hc := witnessConfig_active R 2 hR true false
  rw [active_history_data _ _ hc 0 2 2 _ _ (by omega),
    active_history_misc _ _ hc 0 2 2 _ _ (by omega)]
  simpa using hole_distinguishes_data_misc R

end Casper.Blocks.BusReplicateResolved
