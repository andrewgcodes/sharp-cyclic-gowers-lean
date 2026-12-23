import OrdersPolarClean

/-! Sum the product with a true angle over all
translated cubes. The three terms use one symmetric pair
function and the actual rescaled singleton. -/
noncomputable section
namespace Cyclic.Orders.Joint.Polarize
open Finset Gowers Cyclic.Orders.Flag Cyclic.Orders.Flag.Diag
open NearFour (Vec)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r m : ℕ}
open Response (MeasuredGraph toSteps)
open Response.Refine (left right shadow)
open NearFour (Freiman)
variable [Fact (Nat.Prime p)] [Tall.Scale] {A B C L t : ℕ} {f : ZMod p → ℝ}
    (G : MeasuredGraph f A B C L t) (s : Fin 3) (a : Fin (G.H s).C.q)
    {h : X p 3} {w : Word 3} {i k : Fin 3}
variable (M : Vec G.S.d →ₗ[ℝ] ℝ)


lemma opp_sum (hh : G.T h) (he : i ≠ k) :
    ∑ j, rect (cut G s a h j) ∅ i k = angular G s a (h i) (h k) :=
  angular_sum G s a hh (by simp) (by simp) he

set_option maxHeartbeats 1200000 in
theorem angle_product (hh : G.T h) :
    ∑ j, alternating (fun w => M (G.S.X (pointOn G h j w s)) * cut G s a h j w) =
      M (rescale G G.S.X s (h 0))/6 * angular G s a (h 1) (h 2) +
      M (rescale G G.S.X s (h 1))/6 * angular G s a (h 0) (h 2) +
      M (rescale G G.S.X s (h 2))/6 * angular G s a (h 0) (h 1) := by
  have he (j) := moving_clean (M (G.S.X (G.u s + G.v j))) (motion G s M h)
    (cut G s a h j) (cut_third G s a hh j)
  simp only [slot_law G s M hh,he,sum_neg_distrib,sum_add_distrib,← mul_sum]
  rw [opp_sum G s a hh (by decide : (1:Fin 3) ≠ 2),
    opp_sum G s a hh (by decide : (0:Fin 3) ≠ 2),
    opp_sum G s a hh (by decide : (0:Fin 3) ≠ 1),
    ← motion_six G s M h 0,← motion_six G s M h 1,← motion_six G s M h 2]
  ring

#print axioms opp_sum
#print axioms angle_product

end Cyclic.Orders.Joint.Polarize
end
