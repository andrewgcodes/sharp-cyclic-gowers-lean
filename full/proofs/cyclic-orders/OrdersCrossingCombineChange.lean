import OrdersCrossingAlignedChange

/-! The same comparison controls a mixture evaluated at
one point, or a full coefficient vector multiplied by a
scalar disk. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {I : Type} [Fintype I] {δ : ℝ}
variable {z w : I → ℂ}
variable {ε : ℝ}


theorem weighted_change {a b : I → ℂ} (hb : budget b) (hz : Bdd z)
    (hd : (∑ i, ‖a i - b i‖) ≤ δ) (hε : 0 ≤ ε) (he : ∀ i, ‖z i - w i‖ ≤ ε) :
    (∑ i, ‖a i * z i - b i * w i‖) ≤ δ + ε := by
  refine (sum_le_sum (s:=univ) fun i _ =>
    product_change (a:=a i) (b:=b i) (hz i) (he i)).trans ?_
  rw [sum_add_distrib,← sum_mul]
  exact add_le_add hd (mul_le_of_le_one_left hε hb)

theorem combination_change {a b : I → ℂ} (hb : budget b) (hz : Bdd z)
    (hd : (∑ i, ‖a i - b i‖) ≤ δ) (hε : 0 ≤ ε) (he : ∀ i, ‖z i - w i‖ ≤ ε) :
    ‖(∑ i, a i * z i) - ∑ i, b i * w i‖ ≤ δ + ε := by
  rw [← sum_sub_distrib]
  exact (norm_sum_le _ _).trans (weighted_change hb hz hd hε he)

theorem anchor_change {a b : I → ℂ} {x y : ℂ} (hb : budget b) (hx : ‖x‖ ≤ 1)
    (hd : (∑ i, ‖a i - b i‖) ≤ δ) (he : ‖x-y‖ ≤ ε) :
    (∑ i, ‖a i * conj x - b i * conj y‖) ≤ δ + ε := by
  refine weighted_change (z:=fun _ => conj x) (w:=fun _ => conj y)
    hb (fun _ => by rwa [Complex.norm_conj]) hd ((norm_nonneg _).trans he) ?_
  intro i
  rwa [← map_sub,Complex.norm_conj]

#print axioms weighted_change
#print axioms combination_change
#print axioms anchor_change

end Cyclic.Orders.Joint.Crossing
end
