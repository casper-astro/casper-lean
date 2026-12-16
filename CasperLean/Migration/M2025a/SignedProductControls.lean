import CasperLean.Migration.M2025a.SignedProduct
namespace Casper.Migration.M2025a.SignedProduct
open Casper.Fixed

theorem minimum_times_minimum :
    ofBits true 36 (toBits 36 (ofBits true 18 131072 * ofBits true 18 131072)) = 17179869184 := by decide +kernel

theorem wrong_width_changes_minimum_product :
    ofBits true 35 (toBits 35 (ofBits true 18 131072 * ofBits true 18 131072)) = -17179869184 := by decide +kernel

theorem unsigned_operand_changes_sign :
    ofBits true 18 131072 * ofBits true 18 1 = -131072 ∧
    ofBits false 18 131072 * ofBits true 18 1 = 131072 := by decide +kernel

#print axioms minimum_times_minimum
#print axioms wrong_width_changes_minimum_product
#print axioms unsigned_operand_changes_sign
end Casper.Migration.M2025a.SignedProduct
