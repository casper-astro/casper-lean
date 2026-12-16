/- Physical outputs of the actual static general-twiddle butterfly hierarchy. -/
import CasperLean.Blocks.ButterflyGeneralStaticInputs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

private theorem bgs_quant (q : BusConvertQuant) :
    butterflyQuantCode (twiddleGeneralQuantString q) = .ok q.code := by
  cases q <;> rfl

private theorem bgs_overflow (p : ButterflyP) (q : BusConvertQuant) (o : Ovf) :
    butterflyOverflowCode (twiddleGeneralOverflowString o) =
      .ok (butterflyGrowthLane p q o).overflowCode := by
  cases o <;> rfl

def butterflyGeneralStaticGrowthLatency (p : ButterflyP) : ℕ :=
  p.multLatency + 2*butterflyPassAddL p + 2*p.convLatency

theorem butterflyGeneralStaticGrowthLatency_sync (p : ButterflyP) (hg : p.bitgrowth=true) :
    butterflyGeneralStaticLatency p + butterflySyncLatency p =
      butterflyGeneralStaticGrowthLatency p := by
  cases hd : p.dsp48Adders <;>
    simp [butterflyGeneralStaticLatency,butterflySyncLatency,
      butterflyGeneralStaticGrowthLatency,butterflyPassAddL,hg,hd] <;> omega

/-- Width, fit and presence conditions on the three physical input ports.
Input metadata may vary; the synchronous branch does not require port four. -/
structure ButterflyGeneralStaticPhysicalPrefix (p : ButterflyP)
    (inp : ℕ → ℕ → Option TV) (T : ℕ) (a b s : ℕ → TV) : Prop where
  aWidth : ∀ u≤T, (a u).ty.w = 2*p.nInputs*p.inputBitWidth
  bWidth : ∀ u≤T, (b u).ty.w = 2*p.nInputs*p.inputBitWidth
  sWidth : ∀ u≤T, (s u).ty.w = 1
  aFit : ∀ u≤T, (a u).bits < 2^(2*p.nInputs*p.inputBitWidth)
  bFit : ∀ u≤T, (b u).bits < 2^(2*p.nInputs*p.inputBitWidth)
  sFit : ∀ u≤T, (s u).bits < 2
  aPresent : ∀ u≤T, inp 1 u = some (a u)
  bPresent : ∀ u≤T, inp 2 u = some (b u)
  sPresent : ∀ u≤T, inp 3 u = some (s u)

theorem butterflyGeneralStatic_physical_prefix (p : ButterflyP) (ha : p.async=false)
    (inp : ℕ → ℕ → Option TV) (T : ℕ) (a b s : ℕ → TV)
    (H : ButterflyGeneralStaticPhysicalPrefix p inp T a b s) :
    TwiddleGeneralInputPrefix (butterflyTwiddleParams p) (butterflyRunOutInputs inp T)
      T a b s (fun _ => ⟨{w:=1,bool:=true},0⟩) := by
  have hsample : ∀ k<4, ∀ u≤T,
      ((butterflyRunOutInputs inp T)[k]?.bind (·[u]?)).getD none = inp (k+1) u := by
    intro k hk u hu
    simp [butterflyRunOutInputs,hk,show u<T+1 by omega]
  refine ⟨H.aWidth,H.bWidth,H.sWidth,?_,H.aFit,H.bFit,H.sFit,?_,?_,?_,?_,?_⟩
  · intro u hu he
    simp [butterflyTwiddleParams,ha] at he
  · intro u hu he
    simp [butterflyTwiddleParams,ha] at he
  · intro u hu
    rw [hsample 0 (by omega) u hu]
    exact H.aPresent u hu
  · intro u hu
    rw [hsample 1 (by omega) u hu]
    exact H.bPresent u hu
  · intro u hu
    rw [hsample 2 (by omega) u hu]
    exact H.sPresent u hu
  · intro u hu he
    simp [butterflyTwiddleParams,ha] at he

section Generated

variable (p : ButterflyP) (k : ℤ) (ha : p.async=false)
  (htype : p.twiddleType="twiddle_general") (hcoeff : p.coeffs=[k])
  (hn : 0<p.nInputs) (hf : 0<p.FFTSize) (hw : 0<p.inputBitWidth)
  (hc : 0<p.coeffBitWidth) (hbp : 0≤p.binPtIn ∧ p.binPtIn≤p.inputBitWidth)
  (hfan : 0<p.maxFanout) (q : BusConvertQuant) (o : Ovf)
  (hq : p.quantization=twiddleGeneralQuantString q)
  (ho : p.overflow=twiddleGeneralOverflowString o)

include ha htype hcoeff hn hf hw hc hbp hfan hq ho

/-- Actual source generation, including original cleanup and child dispatch. -/
theorem butterflyGeneralStatic_generate :
    butterfly p = .ok (butterflyRaw p q.code (butterflyGrowthLane p q o).overflowCode
      (butterflyGeneralStaticTwSem p k q o)) := by
  exact butterfly_generate_clean p ha (by omega) (by omega) (by simp [htype])
    (butterflyGeneralStaticTwSem p k q o)
    (butterflyGeneralStatic_subSem p k htype hcoeff hn hf hw hc hbp.2 hfan q o hq ho)
    q.code (butterflyGrowthLane p q o).overflowCode
    (by rw [hq]; exact bgs_quant q) (by rw [ho]; exact bgs_overflow p q o)

/-- Both data outputs, from the finite prefix at the physical input boundary.
The B operand is the actual encoded coefficient product and requantization. -/
theorem butterflyGeneralStaticGrowth_sem_data (hg : p.bitgrowth=true)
    (fuel T t port : ℕ) (ins : Array TGStream) (a b s en : ℕ → TV)
    (H : TwiddleGeneralInputPrefix (butterflyTwiddleParams p) ins T a b s en)
    (ht : t≤T) (hport : port<2) :
    ((Netlist.sem fuel (butterfly p) ins T)[port]?.bind (·[t]?)).getD none =
      some ⟨{w:=2*p.nInputs*(p.inputBitWidth+1)},
        field [2*p.nInputs*(p.inputBitWidth+1),2*p.nInputs*(p.inputBitWidth+1)]
          (butterflyGrowthData p q o (butterflyGeneralStaticA p a)
            (butterflyGeneralStaticB p k q o b) t).bits port⟩ := by
  exact butterflyGrowth_sem_data_value p ha hg hn hw hbp.2 (by omega)
    (by simp [htype]) q o (butterflyGeneralStaticTwSem p k q o)
    (butterflyGeneralStatic_subSem p k htype hcoeff hn hf hw hc hbp.2 hfan q o hq ho)
    (by rw [hq]; exact bgs_quant q) (by rw [ho]; exact bgs_overflow p q o)
    fuel T t ins _ _ (butterflyGeneralStaticA p a) (butterflyGeneralStaticB p k q o b)
    (butterflyGeneralStatic_prefix p k ha htype hn hw hc hbp.2 hfan q o ins T a b s en H)
    ht port hport

/-- General B has an extra bit; the physical flag port retains the original
stock flag predicate and comparison register. It is not assumed to be zero. -/
theorem butterflyGeneralStaticGrowth_sem_flags (hg : p.bitgrowth=true)
    (fuel T t : ℕ) (ins : Array TGStream) (a b s en : ℕ → TV)
    (H : TwiddleGeneralInputPrefix (butterflyTwiddleParams p) ins T a b s en)
    (ht : t≤T) :
    ((Netlist.sem fuel (butterfly p) ins T)[2]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.nInputs},Casper.concat ((List.range p.nInputs).map fun i =>
        (delayed 1 0 (fun u => if butterflyFlagPair p.nInputs
          (butterflyGrowthFlags p q o (butterflyGeneralStaticA p a)
            (butterflyGeneralStaticB p k q o b) u).bits i ≠ 0 then 1 else 0) t,1))⟩ := by
  exact butterflyGrowth_sem_flags_value p ha hg hn hw hbp.2 (by omega)
    (by simp [htype]) q o (butterflyGeneralStaticTwSem p k q o)
    (butterflyGeneralStatic_subSem p k htype hcoeff hn hf hw hc hbp.2 hfan q o hq ho)
    (by rw [hq]; exact bgs_quant q) (by rw [ho]; exact bgs_overflow p q o)
    fuel T t ins _ _ (butterflyGeneralStaticA p a) (butterflyGeneralStaticB p k q o b)
    (butterflyGeneralStatic_prefix p k ha htype hn hw hc hbp.2 hfan q o ins T a b s en H) ht

/-- Child sync followed by the actual parent register, for all shift layouts. -/
theorem butterflyGeneralStatic_sem_sync
    (fuel T t : ℕ) (ins : Array TGStream) (a b s en : ℕ → TV)
    (H : TwiddleGeneralInputPrefix (butterflyTwiddleParams p) ins T a b s en)
    (ht : t≤T) :
    ((Netlist.sem fuel (butterfly p) ins T)[3]?.bind (·[t]?)).getD none =
      some ⟨{w:=1,bool:=true},delayed
        (butterflyGeneralStaticLatency p+butterflySyncLatency p) 0 (fun u => (s u).bits) t⟩ := by
  have h := butterfly_sem_sync_value p ha hn (by omega) (by simp [htype])
    (butterflyGeneralStaticTwSem p k q o)
    (butterflyGeneralStatic_subSem p k htype hcoeff hn hf hw hc hbp.2 hfan q o hq ho)
    q.code (butterflyGrowthLane p q o).overflowCode
    (by rw [hq]; exact bgs_quant q) (by rw [ho]; exact bgs_overflow p q o)
    fuel T t ins ht {w:=1,bool:=true}
    (delayed (butterflyGeneralStaticLatency p) 0 (fun u => (s u).bits))
    (butterflyGeneralStatic_sync_prefix p k ha hn hw hc hbp.2 hfan q o ins T a b s en H)
  rw [h,delayed_delayed,Nat.add_comm (butterflySyncLatency p)]

/-- The actual generated physical `out` API uses the same normalized input prefix. -/
theorem butterflyGeneralStatic_out (nl : Netlist BF) (hgen : butterfly p=.ok nl)
    (inp : ℕ → ℕ → Option TV) (fuel port t : ℕ) :
    nl.out inp fuel port t =
      ((Netlist.sem fuel (butterfly p) (butterflyRunOutInputs inp t) t)[port-1]?.bind
        (·[t]?)).getD none := by
  have heq := butterflyGeneralStatic_generate p k ha htype hcoeff hn hf hw hc hbp hfan q o hq ho
  rw [heq] at hgen
  cases Except.ok.inj hgen
  rw [butterflyRaw_out,heq]
  change _ = (((butterflyRaw p q.code (butterflyGrowthLane p q o).overflowCode
    (butterflyGeneralStaticTwSem p k q o)).run (butterflyRunOutInputs inp t) t)[port-1]?.bind
      (·[t]?)).getD none
  rw [butterflyRaw_run]

theorem butterflyGeneralStaticGrowth_out_data (hg : p.bitgrowth=true)
    (nl : Netlist BF) (hgen : butterfly p=.ok nl)
    (inp : ℕ → ℕ → Option TV) (fuel t port : ℕ) (hport : port<2)
    (a b s : ℕ → TV) (H : ButterflyGeneralStaticPhysicalPrefix p inp t a b s) :
    nl.out inp fuel (port+1) t =
      some ⟨{w:=2*p.nInputs*(p.inputBitWidth+1)},
        field [2*p.nInputs*(p.inputBitWidth+1),2*p.nInputs*(p.inputBitWidth+1)]
          (butterflyGrowthData p q o (butterflyGeneralStaticA p a)
            (butterflyGeneralStaticB p k q o b) t).bits port⟩ := by
  rw [butterflyGeneralStatic_out p k ha htype hcoeff hn hf hw hc hbp hfan q o hq ho
    nl hgen inp fuel (port+1) t]
  simp only [Nat.add_sub_cancel_right]
  exact butterflyGeneralStaticGrowth_sem_data p k ha htype hcoeff hn hf hw hc hbp hfan q o hq ho
    hg fuel t t port (butterflyRunOutInputs inp t) a b s _
    (butterflyGeneralStatic_physical_prefix p ha inp t a b s H) (by omega) hport

theorem butterflyGeneralStaticGrowth_out_flags (hg : p.bitgrowth=true)
    (nl : Netlist BF) (hgen : butterfly p=.ok nl)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ)
    (a b s : ℕ → TV) (H : ButterflyGeneralStaticPhysicalPrefix p inp t a b s) :
    nl.out inp fuel 3 t =
      some ⟨{w:=p.nInputs},Casper.concat ((List.range p.nInputs).map fun i =>
        (delayed 1 0 (fun u => if butterflyFlagPair p.nInputs
          (butterflyGrowthFlags p q o (butterflyGeneralStaticA p a)
            (butterflyGeneralStaticB p k q o b) u).bits i ≠ 0 then 1 else 0) t,1))⟩ := by
  rw [butterflyGeneralStatic_out p k ha htype hcoeff hn hf hw hc hbp hfan q o hq ho
    nl hgen inp fuel 3 t]
  exact butterflyGeneralStaticGrowth_sem_flags p k ha htype hcoeff hn hf hw hc hbp hfan q o hq ho
    hg fuel t t (butterflyRunOutInputs inp t) a b s _
    (butterflyGeneralStatic_physical_prefix p ha inp t a b s H) (by omega)

theorem butterflyGeneralStaticGrowth_out_sync (hg : p.bitgrowth=true)
    (nl : Netlist BF) (hgen : butterfly p=.ok nl)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ)
    (a b s : ℕ → TV) (H : ButterflyGeneralStaticPhysicalPrefix p inp t a b s) :
    nl.out inp fuel 4 t =
      some ⟨{w:=1,bool:=true},delayed (butterflyGeneralStaticGrowthLatency p)
        0 (fun u => (s u).bits) t⟩ := by
  rw [butterflyGeneralStatic_out p k ha htype hcoeff hn hf hw hc hbp hfan q o hq ho
    nl hgen inp fuel 4 t]
  rw [← butterflyGeneralStaticGrowthLatency_sync p hg]
  exact butterflyGeneralStatic_sem_sync p k ha htype hcoeff hn hf hw hc hbp hfan q o hq ho
    fuel t t (butterflyRunOutInputs inp t) a b s _
    (butterflyGeneralStatic_physical_prefix p ha inp t a b s H) (by omega)

end Generated
end Casper.Blocks
