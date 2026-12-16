/- Actual synchronous BRAM stage context with arbitrary translated initial
words. This is an alternate graph; the frozen initializer still binds zero. -/
import CasperLean.Blocks.FftStageNSyncBramInitPresent

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- The actual static stage graph with both memory instances bound to the
same initialized bank implementation. Sync and butterfly retain source children. -/
def fftStageNSyncBramInitialized (p : FftStageNP) (word : ℕ) (init : ℕ → Ty → List ℕ) :
    FftStageNSyncBramContext :=
  {p:=p,
    ram:=Netlist.sem 64 (.ok (busSpramInitRaw (fftStageNBramParams p) word init).clean),
    sync:=Netlist.sem 64 (syncDelay "sync_delay" (fftStageNDepth p)),
    butterfly:=Netlist.sem 64 (butterfly (fftStageNButterfly p))}

/-- Bits at the original first RAM port, including its arbitrary startup. -/
def fsbInitFirst (p : FftStageNP) (word : ℕ) (init : ℕ → Ty → List ℕ)
    (ins : Array FSBStream) (T t : ℕ) : ℕ :=
  (((fsbDelay0 (fftStageNSyncBramInitialized p word init) ins T)[0]?.bind (·[t]?)).getD none).map TV.bits |>.getD 0

section Inputs
variable (p : FftStageNP) (word : ℕ) (h : FftStageNSyncBramDataDomain p word)
  (init : ℕ → Ty → List ℕ) (ins : Array FSBStream) (T : ℕ) (x y : ℕ → ℕ) (rst : ℕ → Bool)
  (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=fsdPackedWidth p},x s⟩)
  (hy : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨{w:=fsdPackedWidth p},y s⟩)
  (hr : ∀ s≤T, (ins[3]?.bind (·[s]?)).getD none=some (syncTV (rst s)))
include h hx hy hr

omit x hx hr in
/-- Before and after washout, the first RAM's actual output is present with
the source packed tag. Its startup bits are not assumed to be zero. -/
theorem fsbInitFirst_value (t : ℕ) (ht : t≤T) :
    ((fsbDelay0 (fftStageNSyncBramInitialized p word init) ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},fsbInitFirst p word init ins T t⟩ := by
  let c := fftStageNSyncBramInitialized p word init
  have hp := fsbRam_init_sem_present p word h init T t
    (fsbAt (fsbAddr0 c ins T) T 0) (fsbInput ins T 1) (fsbAt (fsbWe0 c ins T) T 0) y
    (by intro s hs; simpa [fsbAt_sample,c,fftStageNSyncBramInitialized] using fsbAddr0_value c ins T s hs)
    (by intro s hs; simpa only [fsbInput_sample _ _ _ _ hs] using hy s hs)
    (by intro s hs; simpa [fsbAt_sample] using fsbWe0_value c ins T s hs) ht
  have hv : ∃ bits, ((fsbDelay0 c ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},bits⟩ := by
    unfold fsbDelay0 fsbStep
    simp only [fsbPrim,c,fftStageNSyncBramInitialized]
    rw [run_lib_sample _ _ _ _ _ _ _ _ 0 t (by omega)]
    exact hp
  obtain ⟨bits,hbits⟩ := hv
  simp [fsbInitFirst,c,hbits]

omit x hx hr in
/-- The first RAM forgets its initial contents after a complete physical tour. -/
theorem fsbInitFirst_after (t : ℕ) (ht : t≤T)
    (hsettled : fftStageNDepth p+fftStageNFanLatency p+p.bramLatency≤t) :
    fsbInitFirst p word init ins T t=fsbRamDelay p y t := by
  let c := fftStageNSyncBramInitialized p word init
  have hp := fsbRam_init_sem_after p word h init T t
    (fsbAt (fsbAddr0 c ins T) T 0) (fsbInput ins T 1) (fsbAt (fsbWe0 c ins T) T 0) y
    (by intro s hs; simpa [fsbAt_sample,c,fftStageNSyncBramInitialized] using fsbAddr0_value c ins T s hs)
    (by intro s hs; simpa only [fsbInput_sample _ _ _ _ hs] using hy s hs)
    (by intro s hs; simpa [fsbAt_sample] using fsbWe0_value c ins T s hs) ht hsettled
  have hv : ((fsbDelay0 c ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},fsbRamDelay p y t⟩ := by
    unfold fsbDelay0 fsbStep
    simp only [fsbPrim,c,fftStageNSyncBramInitialized]
    rw [run_lib_sample _ _ _ _ _ _ _ _ 0 t (by omega)]
    exact hp
  simp [fsbInitFirst,c,hv]

/-- Exact mux bit stream using the actual first-RAM startup and source selector. -/
def fsbInitMuxBits (p : FftStageNP) (swap : Bool) (x : ℕ → ℕ) (rst : ℕ → Bool)
    (first : ℕ → ℕ) : ℕ → ℕ :=
  delayed (fftStageNMuxLatency p) 0 (fun s =>
    if fsbSelect p rst s=0 then (if swap then first s else fsbFront p x s)
    else (if swap then fsbFront p x s else first s))

/-- The source's second-RAM input mux uses real initialized first-RAM bits. -/
theorem fsbInitMux1_value (t : ℕ) (ht : t≤T) :
    ((fsbMux1 (fftStageNSyncBramInitialized p word init) ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},fsbInitMuxBits p false x rst (fsbInitFirst p word init ins T) t⟩ := by
  apply fsdMux_run_value ins T _ _ _ _ _ (fsbSelect p rst) (fsbFront p x) (fsbInitFirst p word init ins T)
  · intro s hs
    simpa only [fsbAt_sample,fftStageNSyncBramInitialized] using
      fsbSlice1_value (fftStageNSyncBramInitialized p word init) ins T rst hr s hs
  · intro s hs
    simpa only [fsbAt_sample,fftStageNSyncBramInitialized,fsbFront] using
      fsbDin1_value (fftStageNSyncBramInitialized p word init) ins T _ x hx s hs
  · intro s hs
    simpa only [fsbAt_sample] using fsbInitFirst_value p word h init ins T y hy s hs
  · intro s _; exact fsbSelect_lt p rst s
  · exact ht

/-- The other mux exchanges the two source data inputs. -/
theorem fsbInitMux0_value (t : ℕ) (ht : t≤T) :
    ((fsbMux0 (fftStageNSyncBramInitialized p word init) ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},fsbInitMuxBits p true x rst (fsbInitFirst p word init ins T) t⟩ := by
  apply fsdMux_run_value ins T _ _ _ _ _ (fsbSelect p rst) (fsbInitFirst p word init ins T) (fsbFront p x)
  · intro s hs
    simpa only [fsbAt_sample,fftStageNSyncBramInitialized] using
      fsbSlice1_value (fftStageNSyncBramInitialized p word init) ins T rst hr s hs
  · intro s hs
    simpa only [fsbAt_sample] using fsbInitFirst_value p word h init ins T y hy s hs
  · intro s hs
    simpa only [fsbAt_sample,fftStageNSyncBramInitialized,fsbFront] using
      fsbDin1_value (fftStageNSyncBramInitialized p word init) ins T _ x hx s hs
  · intro s _; exact fsbSelect_lt p rst s
  · exact ht

omit hx hr in
/-- Both muxes agree with the zero-initialized stage once the first RAM has
washed out and the actual mux register has propagated that sample. -/
theorem fsbInitMuxBits_after (swap : Bool) (t : ℕ) (ht : t≤T)
    (hsettled : fftStageNDepth p+fftStageNFanLatency p+p.bramLatency+
      fftStageNMuxLatency p≤t) :
    fsbInitMuxBits p swap x rst (fsbInitFirst p word init ins T) t=
      fsbMuxBits p swap x y rst t := by
  have hram := fsbInitFirst_after p word h init ins T y hy (t-fftStageNMuxLatency p)
    (by omega) (by omega)
  simp [fsbInitMuxBits,fsbMuxBits,delayed,show fftStageNMuxLatency p≤t by omega,hram]

/-- The source's aligned B input agrees after the first RAM and mux have
settled and the bypass register has propagated the result. -/
theorem fsbInitDmux0_after (t : ℕ) (ht : t≤T)
    (hsettled : 2*(fftStageNDepth p+fftStageNFanLatency p+p.bramLatency)+
      fftStageNMuxLatency p≤t) :
    ((fsbDmux0 (fftStageNSyncBramInitialized p word init) ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},fsbDataB p x y rst t⟩ := by
  let c := fftStageNSyncBramInitialized p word init
  have hv := cosinRunDelay_value ins T (fftStageNFanLatency p+p.bramLatency) true
    (fsbAt (fsbMux0 c ins T) T 0) {w:=fsdPackedWidth p}
    (fsbInitMuxBits p true x rst (fsbInitFirst p word init ins T))
    (fun s hs => by simpa only [fsbAt_sample,c] using
      fsbInitMux0_value p word h init ins T x y rst hx hy hr s hs) t ht
  have hm := fsbInitMuxBits_after p word h init ins T x y rst hy true
    (t-(fftStageNFanLatency p+p.bramLatency)) (by omega) (by omega)
  have he : delayed (fftStageNFanLatency p+p.bramLatency) 0
      (fsbInitMuxBits p true x rst (fsbInitFirst p word init ins T)) t=
      fsbDataB p x y rst t := by
    simp [fsbDataB,delayed,show fftStageNFanLatency p+p.bramLatency≤t by omega,hm]
  change ((fsbDmux0 c ins T)[0]?.bind (·[t]?)).getD none=_ at hv
  simpa [he,c] using hv

/-- The second initialized RAM agrees after its own washout and after the
first RAM's settled mux sample has made one complete second-memory tour. -/
theorem fsbInitDelay1_after (t : ℕ) (ht : t≤T)
    (hsettled : 2*(fftStageNDepth p+fftStageNFanLatency p+p.bramLatency)+
      fftStageNMuxLatency p≤t) :
    ((fsbDelay1 (fftStageNSyncBramInitialized p word init) ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},fsbDataA p x y rst t⟩ := by
  let c := fftStageNSyncBramInitialized p word init
  let data := fsbInitMuxBits p false x rst (fsbInitFirst p word init ins T)
  have hv := fsbRam_init_sem_after p word h init T t
    (fsbAt (fsbAddr1 c ins T) T 0) (fsbAt (fsbMux1 c ins T) T 0)
    (fsbAt (fsbWe1 c ins T) T 0) data
    (by intro s hs; simpa [fsbAt_sample,c,fftStageNSyncBramInitialized] using fsbAddr1_value c ins T s hs)
    (by intro s hs; simpa only [fsbAt_sample,data,c] using
      fsbInitMux1_value p word h init ins T x y rst hx hy hr s hs)
    (by intro s hs; simpa [fsbAt_sample] using fsbWe1_value c ins T s hs)
    ht (by omega)
  have hm := fsbInitMuxBits_after p word h init ins T x y rst hy false
    (t-(fftStageNDepth p+fftStageNFanLatency p+p.bramLatency)) (by omega) (by omega)
  have he : fsbRamDelay p data t=fsbDataA p x y rst t := by
    simp [fsbRamDelay,fsbDataA,data,delayed,
      show fftStageNDepth p+fftStageNFanLatency p+p.bramLatency≤t by omega,hm]
  unfold fsbDelay1 fsbStep
  simp only [fsbPrim,fftStageNSyncBramInitialized]
  rw [run_lib_sample _ _ _ _ _ _ _ _ 0 t (by omega)]
  simpa [he,c,fftStageNSyncBramInitialized] using hv

end Inputs
end Casper.Blocks
