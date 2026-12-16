import CasperLean.Contracts.CmacStream

namespace Casper.Contracts.Cmac
open Casper.Generated Casper.Program
open scoped ComplexConjugate

/-- Every possible signed4 nibble, including the negative endpoint. -/
theorem nibble_bound (x : BitVec 4) : |x.toInt| ≤ 8 := by
  have lo := BitVec.le_toInt x
  have hi := BitVec.toInt_lt (x:=x)
  norm_num at lo hi
  exact abs_le.mpr ⟨lo,by omega⟩

theorem decode4_bound (x : BitVec 8) : |(decode4 x).1| ≤ 8 ∧ |(decode4 x).2| ≤ 8 :=
  ⟨nibble_bound _,nibble_bound _⟩

/-- The sign is A times conjugate(B), not its conjugate. -/
theorem product_orientation (i : Input) :
    iq (product i) = iq (decode4 i.a) * conj (iq (decode4 i.b)) := by
  exact vis_orientation (decode4 i.a) (decode4 i.b)

theorem intervalSum_eq_sum (p : Nat → Int) (start n : Nat) :
    CmacWindow.intervalSum p start n = ∑ j ∈ Finset.range n, p (start+j) := by
  induction n with
  | zero => simp [CmacWindow.intervalSum]
  | succ n ih => simp [CmacWindow.intervalSum,Finset.sum_range_succ,ih]

def frameComponent (input : Nat → Input) (f : Nat) (imag : Bool) : Int :=
  CmacWindow.intervalSum (fun t => if imag then (product (input t)).2 else
    (product (input t)).1) (10+8*f) 8

/-- Eight exact full-scale signed4 complex products fit both signed12 fields.
This discharges the headroom condition for every raw a/b word, not a catalog. -/
theorem frame_fits (input : Nat → Input) (f : Nat) (imag : Bool) :
    |frameComponent input f imag| ≤ 1024 := by
  let a := fun j => decode4 (input (10+8*f+j)).a
  let b := fun j => decode4 (input (10+8*f+j)).b
  have bounds : ∀ t<8, ∀ z ∈ [(a t).1,(a t).2,(b t).1,(b t).2], |z| ≤ 8 := by
    intro t _ z hz
    have ha := decode4_bound (input (10+8*f+t)).a
    have hb := decode4_bound (input (10+8*f+t)).b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact ha.1
    · exact ha.2
    · exact hb.1
    · exact hb.2
  simpa [frameComponent,intervalSum_eq_sum,product,vis,a,b] using
    cmac_sum_fits a b bounds imag

/-- Consequently, encoding the local result causes no wrap or saturation. -/
theorem frame_encoding_exact (input : Nat → Input) (f : Nat) (imag : Bool) :
    (BitVec.ofInt 12 (frameComponent input f imag)).toInt = frameComponent input f imag := by
  have h := abs_le.mp (frame_fits input f imag)
  apply BitVec.toInt_ofInt_eq_self (by decide)
  · norm_num
    omega
  · norm_num
    omega

/-- The two components constitute exactly the BP6 cross-visibility sum of the
ordered eight BP3 input samples, so the numerical error is zero. -/
theorem decoded_visibility (input : Nat → Input) (f : Nat) :
    iq (frameComponent input f false,frameComponent input f true)/64 =
      ∑ j ∈ Finset.range 8,
        (iq (decode4 (input (10+8*f+j)).a)/8) *
          conj (iq (decode4 (input (10+8*f+j)).b)/8) := by
  have sum_iq : iq (frameComponent input f false,frameComponent input f true) =
      ∑ j ∈ Finset.range 8, iq (product (input (10+8*f+j))) := by
    apply Complex.ext <;> simp [frameComponent,intervalSum_eq_sum,iq]
  rw [sum_iq,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [product_orientation]
  simp only [map_div₀,map_ofNat]
  ring

/-- Public packed word has high real/low imaginary fields, without aliasing. -/
theorem pack_fields (re im : BitVec 12) :
    BitVec.ofNat 12 ((pack re im).toNat/4096) = re ∧
      BitVec.ofNat 12 (pack re im).toNat = im := by
  have hr : re.toNat < 4096 := re.isLt
  have hi : im.toNat < 4096 := im.isLt
  have hp : 4096*re.toNat+im.toNat < 16777216 := by omega
  simp only [pack,BitVec.toNat_ofNat,Nat.reducePow]
  rw [Nat.mod_eq_of_lt hp]
  constructor
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat,Nat.reducePow]
    omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat,Nat.reducePow]
    omega

def decodeOutput (out : CmacWindow.Out) : IQ :=
  ((BitVec.ofNat 12 (out.data.toNat/4096)).toInt,
    (BitVec.ofNat 12 out.data.toNat).toInt)

/-- Decode the actual formal output word: both signed12 fields equal the exact
specified sums for every frame, with no wrap and no output equality hypothesis. -/
theorem local_decoded (input : Nat → Input) (initial : ProductRegs) (f : Nat)
    (sync : ∀ t, (input t).sync = coldSync t) :
    decodeOutput (output input initial (23+8*f)) =
      (frameComponent input f false,frameComponent input f true) := by
  have out : output input initial (23+8*f) =
      ⟨pack (BitVec.ofInt 12 (frameComponent input f false))
        (BitVec.ofInt 12 (frameComponent input f true)),true⟩ := by
    simpa [frameComponent] using local_result input initial f sync
  rw [out]
  simp only [decodeOutput]
  have fields := pack_fields (BitVec.ofInt 12 (frameComponent input f false))
    (BitVec.ofInt 12 (frameComponent input f true))
  rw [fields.1,fields.2,frame_encoding_exact,frame_encoding_exact]

/-- Complete post-fill local contract: productive valid, exact source-frame
identity, natural signed BP6 values, and zero numerical error. -/
theorem complete_local_contract (input : Nat → Input) (initial : ProductRegs) (f : Nat)
    (sync : ∀ t, (input t).sync = coldSync t) :
    (output input initial (23+8*f)).valid = true ∧
    decodeOutput (output input initial (23+8*f)) =
      (frameComponent input f false,frameComponent input f true) ∧
    iq (decodeOutput (output input initial (23+8*f)))/64 =
      ∑ j ∈ Finset.range 8,
        (iq (decode4 (input (10+8*f+j)).a)/8) *
          conj (iq (decode4 (input (10+8*f+j)).b)/8) := by
  refine ⟨?_,local_decoded input initial f sync,?_⟩
  · exact congrArg CmacWindow.Out.valid (local_result input initial f sync)
  · rw [local_decoded input initial f sync]
    exact decoded_visibility input f

end Casper.Contracts.Cmac
