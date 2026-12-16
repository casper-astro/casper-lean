/- Actual all-branch enclosing butterfly runner and generated library semantics. -/
import CasperLean.Blocks.ButterflyRunCore
import CasperLean.Blocks.ButterflyGenerator

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

set_option maxHeartbeats 1000000 in
private theorem bf_collect (p : ButterflyP) (quant ofl : ℤ)
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV))) (T : ℕ) (st : RunState) :
    runCollect (butterflyRaw p quant ofl twSem) T st =
      #[(st[4]!.bind (·[0]?)).getD (Array.replicate (T+1) none),
        (st[5]!.bind (·[0]?)).getD (Array.replicate (T+1) none),
        (st[6]!.bind (·[0]?)).getD (Array.replicate (T+1) none),
        (st[7]!.bind (·[0]?)).getD (Array.replicate (T+1) none)] := by
  cases hb : p.bitgrowth <;> cases hh : p.hardcodeShifts <;> cases hd : p.downshift <;>
    simp [runCollect,butterflyRaw_blocks,butterflyRunNodes,butterflyRunPrims,hb,hh,hd,
      List.findIdx?_cons,List.range_succ]

/-- Actual original scheduler, all shift branches and all optional/type-varying streams.
Every child is evaluated by its own actual library semantics. -/
theorem butterflyRaw_run (p : ButterflyP) (quant ofl : ℤ)
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (butterflyRaw p quant ofl twSem).run ins T = butterflyRunStreams p quant ofl twSem ins T := by
  rw [run_eq_schedule,butterflyRunSchedule,bf_collect]
  have ha := butterflyRunTable_get p quant ofl twSem ins T .apbw (by simp [butterflyRunNodes])
  have hb := butterflyRunTable_get p quant ofl twSem ins T .ambw (by simp [butterflyRunNodes])
  have ho := butterflyRunTable_get p quant ofl twSem ins T .of (by simp [butterflyRunNodes])
  have hs := butterflyRunTable_get p quant ofl twSem ins T .syncOut (by simp [butterflyRunNodes])
  simp only [butterflyRunIndex] at ha hb ho hs
  have ha' : (butterflyRunTable p quant ofl twSem ins T)[4] = butterflyRunValue p quant ofl twSem ins T .apbw := by
    simpa only [Array.getElem?_eq_getElem (by simp : 4<(butterflyRunTable p quant ofl twSem ins T).size),
      Option.some.injEq] using ha
  simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,ha',hb,ho,hs,butterflyRunValue,butterflyRunStreams]

/-- Source-resolved generation includes the proved unchanged cleanup. -/
theorem butterfly_generate_clean (p : ButterflyP) (ha : p.async=false)
    (hn : p.nInputs≠0) (hf : p.FFTSize≠0) (htt : p.twiddleType≠"twiddle_coeff_1")
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))
    (htw : subSem (twiddle p.twiddleType (butterflyTwiddleParams p)) = .ok twSem)
    (quant ofl : ℤ) (hq : butterflyQuantCode p.quantization = .ok quant)
    (ho : butterflyOverflowCode p.overflow = .ok ofl) :
    butterfly p = .ok (butterflyRaw p quant ofl twSem) := by
  rw [butterfly_generate_resolved p ha hn hf htt twSem htw quant ofl hq ho,butterflyRaw_clean]

/-- The library semantics of the actual initializer, with its actual resolved twiddle child. -/
theorem butterfly_sem_resolved (p : ButterflyP) (ha : p.async=false)
    (hn : p.nInputs≠0) (hf : p.FFTSize≠0) (htt : p.twiddleType≠"twiddle_coeff_1")
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))
    (htw : subSem (twiddle p.twiddleType (butterflyTwiddleParams p)) = .ok twSem)
    (quant ofl : ℤ) (hq : butterflyQuantCode p.quantization = .ok quant)
    (ho : butterflyOverflowCode p.overflow = .ok ofl)
    (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (butterfly p) ins T = butterflyRunStreams p quant ofl twSem ins T := by
  rw [butterfly_generate_clean p ha hn hf htt twSem htw quant ofl hq ho]
  exact butterflyRaw_run p quant ofl twSem ins T

def butterflyRunOutInputs (inp : ℕ → ℕ → Option TV) (T : ℕ) : Array (Array (Option TV)) :=
  (List.range 4).toArray.map fun k => (List.range (T+1)).toArray.map fun t => inp (k+1) t

set_option maxHeartbeats 1000000 in
private theorem bf_input_ports (p : ButterflyP) (quant ofl : ℤ)
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV))) :
    (butterflyRaw p quant ofl twSem).blocks.filterMap (fun x => match x.2 with
      | .inport n => some n | _ => none) = [1,2,3,4] := by
  cases hb : p.bitgrowth <;> cases hh : p.hardcodeShifts <;> cases hd : p.downshift <;>
    simp [butterflyRaw_blocks,butterflyRunNodes,butterflyRunPrims,hb,hh,hd]

/-- Exact physical output API for every source layout and arbitrary optional inputs. -/
theorem butterflyRaw_out (p : ButterflyP) (quant ofl : ℤ)
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))
    (inp : ℕ → ℕ → Option TV) (fuel n t : ℕ) :
    (butterflyRaw p quant ofl twSem).out inp fuel n t =
      ((butterflyRunStreams p quant ofl twSem (butterflyRunOutInputs inp t) t)[n-1]?.bind (·[t]?)).getD none := by
  have h : (butterflyRaw p quant ofl twSem).out inp fuel n t =
      (((butterflyRaw p quant ofl twSem).run (butterflyRunOutInputs inp t) t)[n-1]?.bind (·[t]?)).getD none := by
    unfold Netlist.out
    apply congrArg (fun source => (((butterflyRaw p quant ofl twSem).run source t)[n-1]?.bind (·[t]?)).getD none)
    change (List.range (((butterflyRaw p quant ofl twSem).blocks.filterMap (fun x => match x.2 with
      | .inport k => some k | _ => none)).foldl max 0)).toArray.map
        (fun k => (List.range (t+1)).toArray.map (fun s => inp (k+1) s)) = _
    rw [bf_input_ports]
    rfl
  rw [h,butterflyRaw_run]

end Casper.Blocks
