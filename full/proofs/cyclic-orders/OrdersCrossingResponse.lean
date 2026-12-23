import OrdersCrossingIsolation

/-! Correlations with any disk see the isolated frequency
up to the square root of the remaining energy. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p : ℕ} [Fact (Nat.Prime p)] (f : ZMod p → ℂ)
variable {T : ℕ}
variable {ε α : ℝ}


def response (U V : ZMod p → ℂ) := 𝔼 y, U y * conj (V y)

lemma response_bdd {U V : ZMod p → ℂ} (hu : Bdd U) (hv : Bdd V) :
    ‖response U V‖ ≤ 1 := by
  unfold response
  refine (RCLike.norm_expect_le (K:=ℂ)).trans (expect_le univ_nonempty ?_)
  intro y _
  rw [norm_mul,Complex.norm_conj]
  exact mul_le_one₀ (hu y) (norm_nonneg _) (hv y)

lemma response_expansion (U V : ZMod p → ℂ) :
    response U V = ∑ l, hat U l * conj (hat V l) := by
  calc
    _ = 𝔼 y, U y * conj (∑ l, hat V l * chi l y) := by simp only [response,inversion]
    _ = _ := by
      simp only [map_sum,map_mul,mul_sum,expect_sum_comm]
      refine sum_congr rfl fun l _ => ?_
      conv_rhs => lhs; unfold hat
      rw [expect_mul]
      exact expect_congr rfl fun _ _ => by ring

theorem response_error {U V : ZMod p → ℂ} (hu : Bdd U) {j : ZMod p}
    (he : otherEnergy V j ≤ ε^2) (hε : 0 ≤ ε) :
    ‖response U V - hat U j * conj (hat V j)‖ ≤ ε := by
  rw [response_expansion,← sum_erase_add _ _ (mem_univ j),add_sub_cancel_right]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,Complex.norm_conj]
  have hm : (∑ l ∈ univ.erase j, ‖hat U l‖^2) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (erase_subset j univ)
      (fun _ _ _ => sq_nonneg _)).trans (Gowers.spectrum_mass (f:=U) hu)
  apply le_of_sq_le_sq _ hε
  refine (sum_mul_sq_le_sq_mul_sq (univ.erase j) (fun l => ‖hat U l‖)
    (fun l => ‖hat V l‖)).trans ?_
  exact (mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) hm).trans he

#print axioms response_bdd
#print axioms response_expansion
#print axioms response_error

end Cyclic.Orders.Joint.Crossing
end
