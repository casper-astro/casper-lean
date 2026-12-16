import CasperLean.Blocks.WhiteGaussianNoiseContract

namespace Casper.WhiteGaussianNoise

/-- Constant resolved images realize productive examples for every generator
history. These are model witnesses, not asserted MATLAB table evaluations. -/
theorem constant_image_delivery (c : Config) (input : Nat → Input)
    (radial phase t : Nat) :
    output c (Casper.U2n.constantImages radial phase) input (t+10) =
      (some (Casper.U2n.pack (childConfig c) (Casper.U2n.fullProduct c.logWidth radial phase)),
       some (Casper.U2n.pack (childConfig c) (Casper.U2n.fullProduct c.logWidth radial phase))) := by
  rw [filled_contract]
  simp [presentPair, productPair, radialLookup, phaseLookup, cosineLookup,
    Casper.U2n.constantImages, Casper.U2n.radialRaw, Casper.U2n.sineRaw,
    Casper.U2n.productWordSpec, Casper.U2n.fullProduct, Casper.U2n.signed8,
    Casper.U2n.pack, childConfig]

theorem negative_productive_history (c : Config) (hc : 0 < c.logWidth)
    (input : Nat → Input) (t : Nat) :
    output c (Casper.U2n.constantImages 1 255) input (t+10) =
      (some (Casper.U2n.pack (childConfig c) (Casper.U2n.fullProduct c.logWidth 1 255)),
       some (Casper.U2n.pack (childConfig c) (Casper.U2n.fullProduct c.logWidth 1 255))) ∧
    Casper.U2n.signedDecode (c.logWidth+8) (Casper.U2n.fullProduct c.logWidth 1 255) = -1 ∧
    Casper.U2n.fullProduct c.logWidth 1 255 ≠ 0 :=
  ⟨constant_image_delivery c input 1 255 t, Casper.U2n.negative_witness c.logWidth hc⟩

theorem positive_productive_history (c : Config) (hc : 0 < c.logWidth)
    (input : Nat → Input) (t : Nat) :
    output c (Casper.U2n.constantImages 1 127) input (t+10) =
      (some (Casper.U2n.pack (childConfig c) (Casper.U2n.fullProduct c.logWidth 1 127)),
       some (Casper.U2n.pack (childConfig c) (Casper.U2n.fullProduct c.logWidth 1 127))) ∧
    Casper.U2n.signedDecode (c.logWidth+8) (Casper.U2n.fullProduct c.logWidth 1 127) = 127 ∧
    Casper.U2n.fullProduct c.logWidth 1 127 ≠ 0 :=
  ⟨constant_image_delivery c input 1 127 t, Casper.U2n.positive_witness c.logWidth hc⟩

theorem zero_image_delivery (c : Config) (input : Nat → Input) (phase t : Nat) :
    output c (Casper.U2n.constantImages 0 phase) input (t+10) =
      (some (Casper.U2n.pack (childConfig c) 0), some (Casper.U2n.pack (childConfig c) 0)) := by
  simpa only [Casper.U2n.fullProduct_zero_left] using constant_image_delivery c input 0 phase t

/-- Nonvacuity covers all positive integer widths, every binary point and every
nonzero resolved mask seed, with an unbounded nonzero-output witness. -/
theorem admissible_productive (seed : Seed) (hs : seed ≠ 0) (width bp : Int)
    (hw : 0 < width) :
    Admissible ⟨seed, width, bp⟩ ∧
    resolveRadial ⟨seed, width, bp⟩ = .ok ⟨seed, width.toNat, bp⟩ ∧
    (∀ input : Nat → Input, ∀ t : Nat,
      output ⟨seed, width.toNat, bp⟩ (Casper.U2n.constantImages 1 255) input (t+10) =
        (some (Casper.U2n.pack (childConfig ⟨seed, width.toNat, bp⟩)
          (Casper.U2n.fullProduct width.toNat 1 255)),
         some (Casper.U2n.pack (childConfig ⟨seed, width.toNat, bp⟩)
          (Casper.U2n.fullProduct width.toNat 1 255)))) ∧
    Casper.U2n.signedDecode (width.toNat+8) (Casper.U2n.fullProduct width.toNat 1 255) = -1 ∧
    Casper.U2n.fullProduct width.toNat 1 255 ≠ 0 := by
  refine ⟨⟨hs, hw⟩, ?_, ?_, Casper.U2n.negative_witness width.toNat (by omega)⟩
  · simp [resolveRadial, show ¬width ≤ 0 by omega]
  · intro input t
    exact constant_image_delivery _ input 1 255 t

theorem resolved_boundary_witnesses :
    seedCallback 0 = .error .zeroSeed ∧
    resolveRadial ⟨1, 0, 0⟩ = .error .outsideResolvedDomain ∧
    resolveRadial ⟨1, -1, 0⟩ = .error .outsideResolvedDomain ∧
    resolveRadial ⟨1, 1, -7⟩ = .ok ⟨1, 1, -7⟩ := by decide

/-- The design-time callback cannot forbid the real runtime zero-load case. -/
theorem runtime_zero_seed (c : Config) (input : Nat → Input) (t : Nat)
    (hl : (input t).ld = true) (hz : (input t).seed = 0) :
    (uniformState c input (t+1)).lfsr = 0 ∧ uniformWord c input (t+28) = 0 := by
  constructor
  · simpa [hz] using (runtime_load c input t hl).1
  · rw [reload_delivery c input t hl, hz, Casper.Blocks.Tt800Uprng.temper_zero]

/-- The total resolved machine retains the all-zero initial-seed behavior for
review, while seedCallback separately rejects that design-time mask value. -/
theorem zero_initial_stream (width : Nat) (bp : Int) (t : Nat) :
    uniformWord ⟨0, width, bp⟩ Casper.Blocks.Tt800Uprng.noLoad t = 0 :=
  Casper.Blocks.Tt800Uprng.zero_seed_output t

/-- Zero generator startup does not imply a 38-clock zero normal output for
arbitrary resolved table images: constant nonzero tables already respond at10. -/
theorem startup_boundary_witness (c : Config) (hc : 0 < c.logWidth)
    (input : Nat → Input) :
    uniformWord c input 0 = 0 ∧
    output c (Casper.U2n.constantImages 1 255) input 10 =
      (some (Casper.U2n.pack (childConfig c) (Casper.U2n.fullProduct c.logWidth 1 255)),
       some (Casper.U2n.pack (childConfig c) (Casper.U2n.fullProduct c.logWidth 1 255))) ∧
    Casper.U2n.fullProduct c.logWidth 1 255 ≠ 0 := by
  exact ⟨uniform_initial_28 c input 0 (by decide),
    constant_image_delivery c input 1 255 0, (Casper.U2n.negative_witness c.logWidth hc).2⟩

theorem equal_payload_distinct_events (c : Config) (input : Nat → Input) (t : Nat) :
    output c (Casper.U2n.constantImages 1 255) input (t+36) =
      output c (Casper.U2n.constantImages 1 255) input (t+37) ∧
    radialOrigin (t+36) = some t ∧ radialOrigin (t+37) = some (t+1) ∧
    radialOrigin (t+36) ≠ radialOrigin (t+37) := by
  have h0 := (injection_role_delivery t).1
  have h1 : radialOrigin (t+37) = some (t+1) := by
    simpa [Nat.add_assoc] using (injection_role_delivery (t+1)).1
  refine ⟨?_, h0, h1, ?_⟩
  · rw [show t+36 = (t+26)+10 by omega,
      show t+37 = (t+27)+10 by omega,
      constant_image_delivery, constant_image_delivery]
  · rw [h0, h1]
    simp

theorem unequal_event_witness :
    outputOrigins 36 = ([some 0, some 4],
      [some 0, some 4, some 4, some 4, some 5]) ∧
    (outputOrigins 36).1 ≠ [some 0, some 0] := by
  constructor
  · exact composition_event_identity 0
  · rw [composition_event_identity 0]
    decide

/-- Resolved seeds producing the two chosen phase words through the actual
accepted TT800 tempering circuit, checked by the Lean kernel. -/
theorem witness_temper_words :
    Casper.Blocks.Tt800Uprng.temper 0x00800100 = 256 ∧
    Casper.Blocks.Tt800Uprng.temper 0x00800180 = 384 := by decide

/-- Every load is asserted; zero seeds outside clocks4/5 are intentional legal
runtime data. No arbitrary u2n input is substituted for the generator output. -/
def defectInput (t : Nat) : Input :=
  ⟨if t = 4 then 0x00800100 else if t = 5 then 0x00800180 else 0, true⟩

theorem defect_uniform_words (c : Config) :
    uniformWord c defectInput 28 = 0 ∧ uniformWord c defectInput 32 = 256 ∧
    uniformWord c defectInput 33 = 384 := by
  refine ⟨?_, ?_, ?_⟩
  · exact (reload_delivery c defectInput 0 rfl).trans Casper.Blocks.Tt800Uprng.temper_zero
  · exact (reload_delivery c defectInput 4 rfl).trans witness_temper_words.1
  · exact (reload_delivery c defectInput 5 rfl).trans witness_temper_words.2

/-- A reachable parent execution exposes the inherited mismatched radial/phase
events and cosine low-bit bypass. The three resolved table words are in range
for the catalog width9; proving MATLAB's transcendental evaluation is separate. -/
theorem source_defect_output (c : Config) (hc : 9 ≤ c.logWidth) :
    output c Casper.U2n.sourceCounterexampleImages defectInput 38 =
      (some (Casper.U2n.pack (childConfig c) (Casper.U2n.fullProduct c.logWidth 500 91)),
       some (Casper.U2n.pack (childConfig c) (Casper.U2n.fullProduct c.logWidth 500 49))) := by
  have hr : 500 % 2 ^ c.logWidth = 500 :=
    Nat.mod_eq_of_lt (lt_of_lt_of_le (by norm_num)
      (Nat.pow_le_pow_right (by norm_num) hc))
  rw [show 38 = 28+10 by decide, filled_contract,
    (defect_uniform_words c).1, (defect_uniform_words c).2.1, (defect_uniform_words c).2.2]
  simp [presentPair, productPair, radialLookup, phaseLookup, cosineLookup,
    Casper.U2n.sourceCounterexampleImages, Casper.U2n.counterexampleImages,
    Casper.U2n.radialRaw, Casper.U2n.sineRaw, Casper.U2n.cosineAddress,
    Casper.U2n.productWordSpec, Casper.U2n.fullProduct, Casper.U2n.signed8,
    Casper.U2n.pack, childConfig, hr]

theorem source_defect_values (c : Config) (hc : 9 ≤ c.logWidth) :
    output c Casper.U2n.sourceCounterexampleImages defectInput 38 =
      (some (Casper.U2n.pack (childConfig c) (Casper.U2n.fullProduct c.logWidth 500 91)),
       some (Casper.U2n.pack (childConfig c) (Casper.U2n.fullProduct c.logWidth 500 49))) ∧
    Casper.U2n.signedDecode (c.logWidth+8) (Casper.U2n.fullProduct c.logWidth 500 91) = 45500 ∧
    Casper.U2n.signedDecode (c.logWidth+8) (Casper.U2n.fullProduct c.logWidth 500 49) = 24500 ∧
    Casper.U2n.cosineAddress 256 384 = 896 ∧ Casper.U2n.cosineAddress 256 256 = 768 := by
  exact ⟨source_defect_output c hc,
    (Casper.U2n.source_counterexample_output (childConfig c) hc).2⟩

/-- The accepted child's reset-over-new-edge priority remains observable in
the parent state, while the immediate level-sensitive load still takes effect. -/
theorem overlapping_load_witness :
    (uniformState defaultConfig Casper.Blocks.Tt800Uprng.collisionInput 55).extension = false ∧
    (uniformState defaultConfig Casper.Blocks.Tt800Uprng.collisionInput 55).seedEnable = true ∧
    (uniformState defaultConfig Casper.Blocks.Tt800Uprng.collisionInput 56).seedEnable = false ∧
    (uniformState defaultConfig Casper.Blocks.Tt800Uprng.collisionInput 55).lfsr =
      Casper.Blocks.Tt800Uprng.defaultSeed := by
  simp only [uniformState, Casper.Blocks.Tt800Uprng.state_refinement]
  decide

end Casper.WhiteGaussianNoise
