import OrdersCrossingResponse

/-! Read the same frequency before and after mixing the
public columns. Both inequalities use the same filtered disk. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p : ℕ} [Fact (Nat.Prime p)] (f : ZMod p → ℂ)
variable {T : ℕ}
variable {ε α : ℝ}


lemma response_lower {U V : ZMod p → ℂ} (hu : Bdd U) {j : ZMod p}
    (hα : 0 ≤ α) (hε : 0 ≤ ε) (hj : α ≤ ‖hat U j‖) (hv : isolated V j α ε) :
    α^2/2 ≤ ‖response U V‖ + ε := by
  have he := response_error hu hv.2 hε
  have hb := norm_sub_norm_le (hat U j * conj (hat V j)) (response U V)
  rw [norm_sub_rev,norm_mul,Complex.norm_conj] at hb
  have hm := mul_le_mul hj hv.1 (div_nonneg hα (by norm_num)) (norm_nonneg _)
  linarith only [he,hb,hm]

lemma frequency_lower {H V : ZMod p → ℂ} (hh : Bdd H) (hv : Bdd V) {j : ZMod p}
    (hε : 0 ≤ ε) (ht : otherEnergy V j ≤ ε^2) :
    (response H V).re ≤ ‖hat H j‖ + ε := by
  have he := response_error hh ht hε
  have hb := norm_sub_norm_le (response H V) (hat H j * conj (hat V j))
  rw [norm_mul,Complex.norm_conj] at hb
  have hm := mul_le_of_le_one_right (norm_nonneg (hat H j)) (hat_bdd hv j)
  exact (Complex.re_le_norm _).trans (by linarith only [hb,he,hm])

#print axioms response_lower
#print axioms frequency_lower

end Cyclic.Orders.Joint.Crossing
end
