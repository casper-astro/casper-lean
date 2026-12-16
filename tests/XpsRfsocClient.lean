import CasperLean.Candidates

namespace XpsRfsocPublicClient

open Casper.Blocks.XpsRfsoc

theorem initialization (input : InitInput) (state : RequestState) :
    InitContract input state (runInit input state) :=
  run_init_contract input state

theorem callbacks (events : List Callback) (state : RequestState) (start : Nat) :
    HistoryContract start state events (runCallbacks events state start) :=
  run_callbacks_contract events state start

theorem all_menu_choices (board : Hardware) (tool : SynthesisTool)
    (rate plRate period : String) (state : RequestState) :
    (runInit (menuInput board tool rate plRate period) state).status = .configured := by
  rw [menu_init_exact]

theorem jasper_requests {α : Type} (config : Jasper.Config α)
    (initial : Jasper.InitState α) (top : Jasper.TopState) :
    Jasper.InitSpec config initial (Jasper.initializeXsg config initial) ∧
    Jasper.ChildrenSpec config (Jasper.genChildren config) ∧
    Jasper.TopSpec config.platformName config.clkSrc top (Jasper.modifyTop config top) :=
  Jasper.family_contract config initial top

theorem period_requests (parse : String → Float) (ws : List (String × Timing.Value))
    (clock : Timing.Value) (sample : Option Timing.Value) :
    Timing.VmcSpec (Timing.platformValue parse ws "clk_rate" clock)
      (Timing.sampleValue parse ws sample) (Timing.vmc parse ws clock sample) :=
  Timing.vmc_contract parse ws clock sample

theorem revision (major minor : Nat) (hi : major < 65536) (lo : minor < 65536) :
    Revision.revRegister major minor = .formatHex (major * 2^16 + minor) :=
  (Revision.numeric_revision_contract major minor hi lo).1

end XpsRfsocPublicClient
