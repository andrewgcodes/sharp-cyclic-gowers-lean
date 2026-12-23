import OrdersCrossingShareChange

/-! The phase alignment adds one copy of the uniform score
error. All coefficients are estimated together in absolute
sum to avoid any factor from the list length. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {I : Type} [Fintype I] {δ : ℝ}
variable {z w : I → ℂ}
variable {ε : ℝ}


lemma product_change {a b x y : ℂ} (hx : ‖x‖ ≤ 1) (he : ‖x-y‖ ≤ ε) :
    ‖a*x-b*y‖ ≤ ‖a-b‖ + ‖b‖*ε := by
  rw [show a*x-b*y = (a-b)*x+b*(x-y) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hx)
    (mul_le_mul_of_nonneg_left he (norm_nonneg _))

lemma paired_change {a b x y : ℂ} (hx : ‖x‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hd : ‖a-b‖ ≤ δ) (he : ‖x-y‖ ≤ ε) :
    ‖a * conj x - b * conj y‖ ≤ δ + ε := by
  have hu : ‖conj x - conj y‖ ≤ ε := by rwa [← map_sub,Complex.norm_conj]
  exact (product_change (a:=a) (b:=b) (by rwa [Complex.norm_conj]) hu).trans
    (add_le_add hd (mul_le_of_le_one_left ((norm_nonneg _).trans he) hb))

theorem aligned_change [Nonempty I] (B : ℕ) (hz : Bdd z)
    (hδ : 0 ≤ δ) (h : ∀ i, ‖z i-w i‖ ≤ δ) :
    (∑ i, ‖aligned B z i - aligned B w i‖) ≤ (4*B+1)*δ := by
  have hs (i : I) : ‖aligned B z i - aligned B w i‖ ≤
      |share B z i - share B w i| + share B w i * δ := by
    have he : ‖conj (z i) - conj (w i)‖ ≤ δ := by
      rw [← map_sub,Complex.norm_conj]
      exact h i
    have hu : ‖conj (z i)‖ ≤ 1 := by rw [Complex.norm_conj]; exact hz i
    have hp := product_change (a:=(share B z i:ℂ)) (b:=(share B w i:ℂ)) hu he
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      Complex.norm_real,Real.norm_of_nonneg (share_nonneg B w i)] at hp
    exact hp
  refine (sum_le_sum (s:=univ) fun i _ => hs i).trans ?_
  rw [sum_add_distrib,← sum_mul,share_sum,add_mul]
  exact add_le_add (share_change B hδ h) le_rfl

#print axioms product_change
#print axioms paired_change
#print axioms aligned_change

end Cyclic.Orders.Joint.Crossing
end
