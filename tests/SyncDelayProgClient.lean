import CasperLean.Candidates

/- Public client: principal APIs and executable source-shaped runner witnesses. -/
open Casper.Blocks Casper.HW

#check @syncDelayProgDrawing_run_complete
#check @syncDelayProg_sem_complete
#check @syncDelayProg_out_complete
#check @syncDelayProg_complete_present
#check @syncDelayProg_event_identity
#check @syncDelayProg_physical_event_iff
#check @syncDelayProg_events_exact
#check @syncDelayProg_no_duplicate
#check @syncDelayProg_order
#check @syncDelayProg_unbounded_progress
#check @syncDelayProg_service_satisfiable
#check @syncDelayProg_saved_nodes
#check @syncDelayProg_saved_routes
#check @syncDelayProg_contracts_agree
#check @syncDelayProg_zero_width_productive

-- One sync loading two emits precisely at t=2, then clears.
#guard (((syncDelayProgDrawing 4).run
    #[#[some (syncTV true),some (syncTV false),some (syncTV false),some (syncTV false)],
      #[some (⟨{w := 4},2⟩ : TV),some (⟨{w := 4},7⟩ : TV),
        some (⟨{w := 4},0⟩ : TV),some (⟨{w := 4},0⟩ : TV)]] 3)[0]?.getD #[]).toList.map
      (Option.map TV.bits) = [some 0,some 0,some 1,some 0]

-- Zero-width modeled startup is true; absent input poisons only the next state.
#guard (((syncDelayProgDrawing 0).run #[] 1)[0]?.getD #[]).toList.map
      (Option.map TV.bits) = [some 1,none]

-- A second trigger at t=1 cancels the equal-load event from t=0.
#guard SyncDelayProgContract 2 (fun t => decide (t = 0 ∨ t = 1))
    (fun _ => (⟨{w := 2},2⟩ : TV)) 2 = false
#guard SyncDelayProgContract 2 (fun t => decide (t = 0 ∨ t = 1))
    (fun _ => (⟨{w := 2},2⟩ : TV)) 3 = true

example (w : Nat) (hw : 0 < w) (D u fuel : Nat) (hD : 0 < D) (hfit : D < 2^w) :
    (syncDelayProgDrawing w).out
      (fun p t => if p = 1 then some (syncTV (syncImpulse u t))
        else some (⟨{w := w},D⟩ : TV)) fuel 1 (u+D) = some (syncTV true) :=
  syncDelayProg_productive w hw D u fuel hD hfit

#check @syncDelayProg_maximum
#check @syncDelayProg_saved_step
#check @syncDelayProg_saved_sampling
#check @syncDelayProg_saved_countdown
#check @syncDelayProg_saved_zero
#check @ProgrammableInit.compare_saved
#check @ProgrammableInit.nodes
#check @ProgrammableInit.routes
#check @ProgrammableInit.history
#check @ProgrammableInit.stall

-- A saved zero load on an old due clock preserves the old pulse and clears.
#guard (((syncDelayProgDrawing 4).run
    #[#[some (syncTV true), some (syncTV true), some (syncTV false)],
      #[some (⟨{w := 4},1⟩ : TV), some (⟨{w := 4},0⟩ : TV),
        some (⟨{w := 4},1⟩ : TV)]] 2)[0]?.getD #[]).toList.map
      (Option.map TV.bits) = [some 0, some 1, some 0]

-- A zero program at startup distinguishes the two sources.
#guard (((syncDelayProgDrawing 4).run
    #[#[some (syncTV true)], #[some (⟨{w := 4},0⟩ : TV)]] 1)[0]?.getD #[]).toList.map
      (Option.map TV.bits) = [some 0, some 0]

open Casper.Fixed.SyncDelay in
example (k : Storage) (n : Nat) (e : Bool) :
    output (ProgrammableInit.config k n e) (fun _ => ⟨true,true,0⟩) 0 = .bit true :=
  (ProgrammableInit.zero_reload k n e _ 0 rfl (by intros; rfl) rfl).1
