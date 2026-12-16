import CasperLean.Blocks.DelayBramValueProofs
import CasperLean.Blocks.DelayBramEnabledValueProofs

namespace Casper.DelayBram

open Casper.HW Casper.Blocks

/-- Resolved integer mask parameters. The defaults here are the saved SLX mask,
not the initializer fallback. Neither integer parameter silently drops negatives. -/
structure Config where
  delayLen : ℤ := 4
  bramLatency : ℤ := 2
  useDsp48 : Bool := false
  async : Bool := false
  deriving DecidableEq, Repr

def maskDefaults : Config := {}
def fallbackDefaults : Config := { delayLen := 0 }

def flint : ℤ := 2^53
def sourceError := "delay must exceed BRAM latency by at least two clocks"
def addressError := "invalid DelayLen"
def latencyError := "invalid bram_latency"

def nodeName : DelayBramV → String
  | .din => "din" | .en => "en" | .const => "constant"
  | .counter => "counter" | .ram => "ram" | .dout => "dout" | .d k => s!"d{k}"

def emptyDrawing : Netlist DelayBramV := Netlist.mk [] [] nodeName

/-- The RAM itself is stage zero. In particular no wire may refer to d0. -/
def directDrawing (D : ℕ) (dsp : Bool) : Netlist DelayBramV :=
  Netlist.mk
    [(.din,.inport 1),(.en,.inport 2),
     (.counter,delayBramEnabledCounter D 1 dsp),(.ram,delayBramEnabledRam D),
     (.dout,.outport 1)]
    [⟨.counter,1,.ram,1⟩,⟨.din,1,.ram,2⟩,⟨.en,1,.counter,1⟩,
     ⟨.en,1,.ram,3⟩,⟨.en,1,.ram,4⟩,⟨.ram,1,.dout,1⟩] nodeName

/-- The counter implementation is observable in the block parameters even
though DSP48 and Fabric execute the same stream function. -/
theorem direct_counter (D : ℕ) (dsp : Bool) :
    (directDrawing D dsp).prim .counter = some (delayBramEnabledCounter D 1 dsp) := rfl

def drawing (D L : ℕ) (dsp gated : Bool) : Netlist DelayBramV :=
  if gated then
    if L = 1 then directDrawing D dsp else delayBramEnabledDrawing D L dsp
  else delayBramSyncDrawing D L dsp

def addressCount (d l : ℤ) : ℤ :=
  if l < 1 ∨ d - l < 2 then 0 else d - l

/-- Standalone resolved initializer. Error strings denote diagnostic categories. -/
def checked (p : Config) : Except String (Netlist DelayBramV) :=
  if p.delayLen < 0 ∨ flint < p.delayLen then .error addressError
  else if p.delayLen = 0 then .ok emptyDrawing
  else if p.bramLatency < 1 ∨ flint < p.bramLatency then .error latencyError
  else if addressCount p.delayLen p.bramLatency = 0 then .error sourceError
  else .ok (drawing p.delayLen.toNat p.bramLatency.toNat p.useDsp48 p.async)

inductive ConfigClass
  | empty | sourceRejected | addressDomain | latencyDomain | productive
  deriving DecidableEq, Repr

def classify (p : Config) : ConfigClass :=
  if p.delayLen = 0 then .empty
  else if p.delayLen < 0 ∨ flint < p.delayLen then .addressDomain
  else if p.bramLatency ≤ 0 ∨ flint < p.bramLatency then .latencyDomain
  else if p.delayLen - p.bramLatency < 2 then .sourceRejected
  else .productive

def HasOutput (p : Config) : Prop :=
  0 < p.delayLen ∧ p.bramLatency + 1 < p.delayLen ∧
  1 ≤ p.bramLatency ∧ p.delayLen ≤ 2^53

instance (p : Config) : Decidable (HasOutput p) :=
  inferInstanceAs (Decidable (0 < p.delayLen ∧ p.bramLatency + 1 < p.delayLen ∧
    1 ≤ p.bramLatency ∧ p.delayLen ≤ 2^53))

def legacy (p : Config) : DelayBramP :=
  ⟨p.delayLen, p.bramLatency.toNat, p.useDsp48, p.async⟩

theorem checked_zero (p : Config) (h : p.delayLen = 0) :
    checked p = .ok emptyDrawing := by simp [checked,h,flint]

theorem checked_source_rejected (p : Config) (hd : 0 < p.delayLen ∧ p.delayLen ≤ flint)
    (hl : 1 ≤ p.bramLatency ∧ p.bramLatency ≤ flint)
    (h : p.delayLen - p.bramLatency < 2) : checked p = .error sourceError := by
  unfold checked addressCount
  split_ifs <;> first | rfl | omega

theorem checked_address_domain (p : Config) (h : p.delayLen < 0 ∨ flint < p.delayLen) :
    checked p = .error addressError := by simp [checked,h]

theorem checked_latency_domain (p : Config) (hd : 0 < p.delayLen ∧ p.delayLen ≤ flint)
    (h : p.bramLatency ≤ 0 ∨ flint < p.bramLatency) :
    checked p = .error latencyError := by
  unfold checked
  split_ifs <;> first | rfl | omega

theorem checked_active (p : Config) (hp : HasOutput p) :
    checked p = .ok (drawing p.delayLen.toNat p.bramLatency.toNat p.useDsp48 p.async) := by
  unfold HasOutput at hp
  unfold checked addressCount flint
  split_ifs <;> first | rfl | omega

/-- The old runner is reused only where its topology agrees. -/
theorem checked_legacy (p : Config) (hp : HasOutput p)
    (ha : p.async = true → 2 ≤ p.bramLatency) :
    checked p = delayBram (legacy p) := by
  rw [checked_active p hp]
  unfold HasOutput at hp
  have hd : (p.delayLen.toNat : ℤ) = p.delayLen := by omega
  have hb : p.bramLatency.toNat+1 < p.delayLen.toNat := by omega
  cases h : p.async with
  | false =>
    simpa [legacy,delayBramSyncParams,h,hd,drawing] using
      (delayBramSync_generate _ _ p.useDsp48 hb).symm
  | true =>
    have hl : 2 ≤ p.bramLatency.toNat := by have := ha h; omega
    simpa [legacy,delayBramEnabledParams,h,hd,drawing,show p.bramLatency.toNat ≠ 1 by omega]
      using (delayBramEnabled_generate _ _ p.useDsp48 hl hb).symm

theorem classify_productive_iff (p : Config) :
    classify p = .productive ↔ HasOutput p := by
  unfold classify HasOutput flint
  split_ifs <;> simp only [true_iff, false_iff] <;> omega

/-- Ordered partition and exact outcome, including both DSP choices and modes. -/
theorem configuration_coverage (p : Config) :
    ((p.delayLen < 0 ∨ 2^53 < p.delayLen) ∧ classify p = .addressDomain ∧
      checked p = .error addressError) ∨
    (p.delayLen = 0 ∧ classify p = .empty ∧ checked p = .ok emptyDrawing) ∨
    (0 < p.delayLen ∧ p.delayLen ≤ 2^53 ∧ (p.bramLatency ≤ 0 ∨ 2^53 < p.bramLatency) ∧
      classify p = .latencyDomain ∧ checked p = .error latencyError) ∨
    (0 < p.delayLen ∧ p.delayLen ≤ 2^53 ∧ 1 ≤ p.bramLatency ∧ p.bramLatency ≤ 2^53 ∧
      p.delayLen - p.bramLatency < 2 ∧ classify p = .sourceRejected ∧
      checked p = .error sourceError) ∨
    (HasOutput p ∧ classify p = .productive ∧
      checked p = .ok (drawing p.delayLen.toNat p.bramLatency.toNat p.useDsp48 p.async)) := by
  by_cases hd : p.delayLen < 0 ∨ flint < p.delayLen
  · have hz : p.delayLen ≠ 0 := by unfold flint at hd; omega
    exact .inl ⟨hd,by simp [classify,hz,hd],checked_address_domain p hd⟩
  right
  by_cases hz : p.delayLen = 0
  · exact .inl ⟨hz,by simp [classify,hz],checked_zero p hz⟩
  right
  have d : 0 < p.delayLen ∧ p.delayLen ≤ flint := by omega
  by_cases hl : p.bramLatency ≤ 0 ∨ flint < p.bramLatency
  · exact .inl ⟨d.1,d.2,hl,by simp [classify,hz,hd,hl],checked_latency_domain p d hl⟩
  right
  have l : 1 ≤ p.bramLatency ∧ p.bramLatency ≤ flint := by omega
  by_cases hr : p.delayLen - p.bramLatency < 2
  · exact .inl ⟨d.1,d.2,l.1,l.2,hr,by simp [classify,hz,hd,hl,hr],checked_source_rejected p d l hr⟩
  have hp : HasOutput p := ⟨d.1,by omega,l.1,d.2⟩
  exact .inr ⟨hp,(classify_productive_iff p).mpr hp,checked_active p hp⟩

theorem defaults_distinct :
    maskDefaults = (⟨4,2,false,false⟩ : Config) ∧
    fallbackDefaults = (⟨0,2,false,false⟩ : Config) ∧
    classify maskDefaults = .productive ∧ classify fallbackDefaults = .empty := by decide

theorem zero_priority (L : ℤ) (a dsp : Bool) :
    checked ⟨0,L,dsp,a⟩ = .ok emptyDrawing := checked_zero _ rfl

theorem rejected_boundary (L : ℕ) (hL : 1 ≤ L ∧ L+1 ≤ 2^53) (a dsp : Bool) :
    checked ⟨(L:ℤ)+1,L,dsp,a⟩ = .error sourceError := by
  apply checked_source_rejected <;> dsimp [flint] <;> omega

theorem two_addresses (L : ℕ) (hl : 1 ≤ L) (hd : L+2 ≤ 2^53) (a dsp : Bool) :
    addressCount (L+2) L = 2 ∧
    checked ⟨↑(L+2 : ℕ),L,dsp,a⟩ = .ok (drawing (L+2) L dsp a) := by
  constructor
  · unfold addressCount
    split <;> omega
  · exact checked_active _ (by dsimp [HasOutput]; omega)

theorem negative_witnesses :
    checked ⟨-1,2,false,false⟩ = .error addressError ∧
    checked ⟨-1,-4,false,false⟩ = .error addressError ∧
    checked ⟨4,-1,false,false⟩ = .error latencyError ∧
    checked ⟨4,0,false,true⟩ = .error latencyError := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl

end Casper.DelayBram
