import CasperLean.Blocks.GaussianRandomNumberGeneratorLfsr

/-! Exact resolved configuration of pinned SLX SID 10637.  Every table entry is
checked against the source snapshot by the family checker.  Bit zero is register
stage zero; the original MATLAB seed vectors are retained separately from the
actual repeated-seed(18) register initialization. -/

namespace Casper.GaussianRandomNumberGenerator

abbrev Lane := Fin 8
abbrev Component := Fin 14

def rawSeedWords : List (List Nat) :=
  [ [12804, 242496, 180805, 222609, 77228, 87818, 65972, 242492, 63590, 248054, 36488, 189982, 137422, 97969],
    [222303, 233426, 493796, 486709, 342553, 71437, 213835, 15828, 217853, 338325, 242575, 107234, 231574, 488282],
    [83732, 34595, 391575, 424433, 624969, 635550, 577318, 474094, 5938, 47582, 441160, 270719, 130004, 655242],
    [381525, 553759, 1817734, 260911, 260911, 1635157, 187291, 1808499, 877633, 995947, 1358201, 322993, 704043, 1133685],
    [3112838, 3877877, 2235438, 1716615, 3499689, 899269, 611136, 2581327, 4000713, 2826202, 1803426, 2110616, 3032541, 478014],
    [4025334, 1268072, 2077204, 588730, 2944917, 3701021, 1150117, 8292350, 6398534, 6012232, 2416768, 5728200, 8026504, 2706817],
    [3640997, 2223590, 3339171, 6319382, 10789689, 14555370, 9087177, 12029311, 4825314, 8396687, 8674975, 9694889, 4720589, 12570908],
    [21921466, 29094645, 16088541, 24658661, 15129644, 710238, 29905264, 18334306, 12784994, 248516, 21454294, 10106083, 9546862, 21019389] ]

def loadedSeedWords : List (List Nat) :=
  [ [12804, 242496, 180805, 222609, 77228, 87818, 65972, 242492, 63590, 248054, 36488, 189982, 137422, 97969],
    [484447, 495570, 493796, 486709, 80409, 71437, 475979, 15828, 479997, 76181, 504719, 107234, 493718, 488282],
    [83732, 34595, 129431, 948721, 100681, 111262, 53030, 998382, 5938, 47582, 965448, 8575, 130004, 130954],
    [119381, 29471, 2079878, 2095919, 2095919, 62293, 2022299, 2070643, 91201, 2044523, 47481, 60849, 2014763, 85109],
    [4161414, 4140021, 4070446, 4075911, 91817, 112837, 86848, 4154191, 68553, 4136922, 4162722, 13464, 4081117, 4148030],
    [93174, 8345960, 8368660, 64442, 61333, 31005, 101541, 8292350, 107078, 8371528, 57472, 8349640, 8288648, 85377],
    [16748197, 126438, 16708515, 27926, 41785, 16652522, 16689353, 16747903, 106722, 8079, 24223, 16772777, 1997, 16765212],
    [33455802, 33551093, 97757, 17125, 33479724, 33478238, 20848, 33538658, 33494370, 33540804, 33512918, 33436899, 109678, 47869] ]

def tap2Words : List (List Nat) :=
  [ [2, 2],
    [2, 3],
    [4, 5],
    [5, 7],
    [2, 3],
    [2, 3],
    [2, 3],
    [2, 3] ]

def tap3Words : List (List Nat) :=
  [ [8, 5],
    [5, 9],
    [6, 9],
    [10, 11],
    [11, 12],
    [7, 5],
    [17, 16],
    [3, 17] ]

def rawSeedWord (lane : Lane) (component : Component) : Nat :=
  (rawSeedWords.getD lane.val []).getD component.val 0

def loadedSeedWord (lane : Lane) (component : Component) : Nat :=
  (loadedSeedWords.getD lane.val []).getD component.val 0

def sourceTap2 (lane : Lane) (component : Component) : Nat :=
  (tap2Words.getD lane.val []).getD (if component.val < 7 then 0 else 1) 0

def sourceTap3 (lane : Lane) (component : Component) : Nat :=
  (tap3Words.getD lane.val []).getD (if component.val < 7 then 0 else 1) 0

def registerLength (lane : Lane) : Nat := 18 + lane.val

def shortPipeline (lane : Lane) : Bool := lane.val == 3

def pipelineLatency (lane : Lane) : Nat := if shortPipeline lane then 2 else 4

def publicNames : List String :=
  ["Noise_Out11", "Noise_Out12", "Noise_Out13", "Noise_Out14",
   "Noise_Out21", "Noise_Out22", "Noise_Out23", "Noise_Out24"]

theorem source_taps_in_bounds : ∀ (lane : Lane) (component : Component),
    sourceTap2 lane component + 3 < registerLength lane ∧
    sourceTap3 lane component + 3 < registerLength lane := by decide

def sourceConfig (lane : Lane) (component : Component) : LfsrConfig where
  length := registerLength lane
  tap0 := 0
  tap1 := 1
  tap2 := sourceTap2 lane component
  tap3 := sourceTap3 lane component
  tap0_bound := by dsimp [registerLength]; omega
  tap1_bound := by dsimp [registerLength]; omega
  tap2_bound := (source_taps_in_bounds lane component).1
  tap3_bound := (source_taps_in_bounds lane component).2
  seed := fun i => (loadedSeedWord lane component).testBit i.val

/-- All stored seed expressions resolve to bits.  Stages 18..25 repeat the
18th seed element exactly as wired, even when later raw seed elements differ. -/
theorem source_seed_loading : ∀ (lane : Lane) (component : Component)
    (i : Fin (registerLength lane)),
    (sourceConfig lane component).seed i =
      (rawSeedWord lane component).testBit (min i.val 17) := by
  have h : ∀ (lane : Lane) (component : Component) (i : Fin 25),
      i.val < registerLength lane →
      (loadedSeedWord lane component).testBit i.val =
        (rawSeedWord lane component).testBit (min i.val 17) := by decide
  intro lane component i
  have hi : i.val < 25 := by
    have := i.isLt
    have := lane.isLt
    dsimp [registerLength] at *
    omega
  exact h lane component ⟨i.val, hi⟩ i.isLt

def representedBlockCount : Nat :=
  11 + 2 * 9 + 8 * (21 + 30) + 14 *
    ((5*18+44)+(5*19+44)+(5*20+44)+(5*21+44)+
     (5*22+44)+(5*23+44)+(5*24+44)+(5*25+44))

theorem source_configuration_inventory :
    representedBlockCount = 17405 ∧ 1 + 2 + 8 + 8 + 112 = 131 ∧
    8 * 14 = 112 ∧ 14 * (18+19+20+21+22+23+24+25) = 2408 ∧
    publicNames.length = 8 := by decide

/-- There is one public configuration and no public mask parameter or callback.
The internal 112 seed masks are fixed source data, not caller inputs. -/
def PublicConfiguration := Unit

theorem configurations_exhaustive (c : PublicConfiguration) : c = () := by
  cases c
  rfl

theorem source_lane_latency : ∀ lane : Lane,
    pipelineLatency lane = if lane.val = 3 then 2 else 4 := by decide

theorem source_duplicated_components :
    sourceConfig (3 : Lane) (3 : Component) =
      sourceConfig (3 : Lane) (4 : Component) := rfl

theorem source_discarded_seed_suffix_witness :
    (rawSeedWord (1 : Lane) (0 : Component)).testBit 18 = false ∧
    (sourceConfig (1 : Lane) (0 : Component)).seed ⟨18, by decide⟩ = true := by
  decide

end Casper.GaussianRandomNumberGenerator
