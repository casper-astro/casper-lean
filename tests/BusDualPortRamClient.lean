import CasperLean.Candidates

namespace Casper.BusDualPortRam.Client

#check Casper.BusDualPortRam.configuration_coverage
#check Casper.BusDualPortRam.source_domain_contract
#check Casper.BusDualPortRam.refines_logical_dual_ram
#check Casper.BusDualPortRam.source_refines_logical_dual_ram

open Casper.BusDualPortRam

/-- The public import exposes the full raw frontend and the circuit contract. -/
example {M : Type} (raw : RawConfig) (zero : M) (initial : InitialMemory)
    (input : Nat → PublicInput M) (time : Nat) :
    rawExecute raw zero initial input time = rawSpec raw zero initial input time :=
  rawExecute_eq_spec raw zero initial input time

/-- Runtime correctness applies to an arbitrary prefix and arbitrary memory. -/
example {M : Type} (c : Config) (zero : M) (initial : InitialMemory)
    (input : Nat → PublicInput M) (time : Nat) :
    execute c zero initial input time = publicSpec c zero initial input time :=
  (complete_family_contract c zero initial input time).1

/-- A user of a source-classified block gets the independent logical RAM;
the only hypothesis is the frontend classification. -/
example {M : Type} (raw : RawConfig) (c : Config) (resolved : classify raw = .resolved c)
    (zero : M) (rows : Nat → Nat) (input : Nat → PublicInput M) (time : Nat) :
    observe c input time (execute c zero (sourceInitialMemory c rows) input time) =
      logicalOutput c zero rows input time :=
  (source_refines_logical_dual_ram raw c resolved zero rows input time).2

/-- An accepted read (`dvalid` high) carries the logical word. -/
example {M : Type} (c : Config) (legal : c.Legal) (zero : M) (rows : Nat → Nat)
    (input : Nat → PublicInput M) (time : Nat)
    (valid : (execute c zero (sourceInitialMemory c rows) input time).dvalidA = some true) :
    ∃ w, (execute c zero (sourceInitialMemory c rows) input time).a = some w ∧
      logicalReadA c rows input time = .word w := by
  obtain ⟨_, ht, token⟩ := (port_valid_iff_read_token c legal zero _ input time).1.mp valid
  have ha : (logicalEvent c input (time - c.ramLatency)).addrA < c.depth := by
    simp only [logicalEvent, Bool.and_eq_true, decide_eq_true_eq] at token
    exact token.2
  exact ⟨_, readA_word c legal zero rows input time ht ha,
    logicalReadA_word c rows input time ht ha⟩

/-- Every bank of a resolved three-bank memory, including the last, holds
addresses of both ports. -/
example {M : Type} (zero : M) (rows : Nat → Nat) (input : Nat → PublicInput M) (bank : Nat)
    (hb : bank < 3) :
    (∃ x, x < 393216 ∧ x / maxA { initializerDefaults with depth := 393216 } = bank) ∧
    (∃ y, y < depthB { initializerDefaults with depth := 393216 } ∧
      y / bankRowsB { initializerDefaults with depth := 393216 } = bank) := by
  have legal := classify_resolved_legal _ _ multibank_mode_witnesses.2.2.2.2
  have banks : bankCount { initializerDefaults with depth := 393216 } = 3 :=
    multibank_mode_witnesses.2.1
  obtain ⟨⟨x, hx, hxb, _⟩, ⟨y, hy, hyb, _⟩⟩ :=
    every_bank_readable_both_ports _ legal zero rows input bank (by rw [banks]; exact hb)
  exact ⟨⟨x, hx, hxb⟩, ⟨y, hy, hyb⟩⟩

/-- Regression examples of the PR-05 repairs: a depth-one memory and a
partially filled final bank resolve, and the per-bank decode writes exactly
the selected bank for three and five banks and nothing when WE is low. -/
example : classify { rawInitializerDefaults with depth := 1 } =
    .resolved { initializerDefaults with depth := 1 } :=
  depth_one_port_ready.1

example : bankCount { initializerDefaults with depth := 131073 } = 2 :=
  partial_final_bank_examples.2.1

example : (List.range 3).countP (bankWrite 2 true) = 1 ∧
    (List.range 5).countP (bankWrite 4 true) = 1 ∧
    (List.range 5).countP (bankWrite 4 false) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [decode_defined_for_every_bank_count] <;> decide

example {α : Type} (widths : List Nat) (word : Bits α widths.sum) :
    joinFields widths (splitFields widths word) = word :=
  join_splitFields widths word

example (widthBelowSign : Nat) (binaryPoint : Int) (value : Initialization.RationalMagnitude) :
    Initialization.decodeSigned widthBelowSign
      (Initialization.encode widthBelowSign binaryPoint value) =
      Initialization.saturate widthBelowSign
        (Initialization.roundedUnits (Initialization.scale binaryPoint value)) :=
  (Initialization.resolved_initialization_contract widthBelowSign binaryPoint value).2.2

/-- A deep wrapper can project the selected A word with one real RAM
response per tile, all issued at the same clock. -/
example {M : Type} (c : Config) (legal : c.Legal) (zero : M) (initial : InitialMemory)
    (input : Nat → PublicInput M) (t : Nat)
    (valid : (execute c zero initial input t).dvalidA = some true) :
    ∃ o, responseOriginA c initial input t = some o ∧
      (execute c zero initial input t).a = some (o.word (totalWidth c) (aLaneOf c)) ∧
      o.identities.length = chunkCount c ∧
      ∀ k < chunkCount c, (o.identities[k]?).map ReadIdentity.clock = some (t - c.ramLatency) := by
  obtain ⟨o, ho, hw, _, hl, hid⟩ := (valid_implies_identity c legal zero initial input t).1 valid
  exact ⟨o, ho, hw, hl, hid⟩

example (c : Config) (legal : c.Legal) (n : SourceNode) (hn : n ∈ generatedNodes c)
    (i : Nat) (hi : i < inputCount n.primitive) :
    ∃ d, (nodeDrivers c n.id)[i]? = some d ∧ Available c d ∧ SoleDriver c n.id (i+1) d :=
  generated_single_driver c legal n hn i hi

/-- Literal checks span both sides of the short leading tile. -/
example :
    let small := { initializerDefaults with
      depth := 16, widths := [40], binaryPoints := [0], ratioBits := -1, bDataOrder := .tile }
    let wide := { small with ratioBits := 1 }
    (bLane small 1 17, bLane small 1 18) = (35, 38) ∧
    (bLane wide 0 71, bLane wide 0 72) = (75, 36) ∧
    (bLane wide 0 75, bLane wide 0 76) = (39, 76) := by decide

example (r : RawConfig) (c : Config) (h : classify r = .resolved c) :
    totalWidth c < 2^53 ∧ ∀ p ∈ r.binaryPoints, p.natAbs < 2^53 :=
  (classify_resolved_checked r c h).2

example (hash : KeyHash) (a b : DrawingKey) :
    cacheHit hash (saveDrawing hash a) b = true ↔ a = b := saved_hit_iff hash a b

example (code offset take : Nat) (h : take ≤ 64) :
    ((code / 2^offset) &&& Initialization.lowBitsMask take) = (code / 2^offset) % 2^take :=
  Initialization.masked_chunk code offset take h

example : Initialization.encode 53 0 ⟨true, 1, 1⟩ = 18014398509481983 ∧
    Initialization.packedChunk (2^52 * 2^55) 104 4 = 8 := by decide

end Casper.BusDualPortRam.Client
