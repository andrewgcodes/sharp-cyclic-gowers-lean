import OrdersPolarDiscrepancy

/-! The fixed term uses the third discrepancy of
each translate. The moving term uses one opposite-pair sum
plus the complete signed triple discrepancy. -/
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
    (G : MeasuredGraph f A B C L t) (s : Fin 3)
    {h : X p 3} {w : Word 3} {i k : Fin 3}
variable (M : Vec G.S.d →ₗ[ℝ] ℝ)
variable (z : ZMod p → ZMod p → ℤ)


def mixedWord (h : X p 3) (i k : Fin 3) (j : Fin (copiesDiag 3)) : ℤ :=
  kappa G s z (h i) (h k) j + discrepancy G s z h j

set_option maxHeartbeats 1300000 in
lemma integer_term (hh : G.T h) (j : Fin (copiesDiag 3)) :
    alternating (fun w => M (G.S.X (pointOn G h j w s)) * (integerAt G s z h j w:ℝ)) =
      -(M (G.S.X (G.u s + G.v j)) * (discrepancy G s z h j:ℝ)) +
      M (rescale G G.S.X s (h 0))/6 * (mixedWord G s z h 1 2 j:ℝ) +
      M (rescale G G.S.X s (h 1))/6 * (mixedWord G s z h 0 2 j:ℝ) +
      M (rescale G G.S.X s (h 2))/6 * (mixedWord G s z h 0 1 j:ℝ) := by
  simp only [slot_law G s M hh,mixedWord,Int.cast_add]
  rw [moving,discrepancy_real,kappa_real G s z h j (by decide : (1:Fin 3) ≠ 2),
    kappa_real G s z h j (by decide : (0:Fin 3) ≠ 2),
    kappa_real G s z h j (by decide : (0:Fin 3) ≠ 1),
    ← motion_six G s M h 0,← motion_six G s M h 1,← motion_six G s M h 2]
  ring

theorem integer_product (hh : G.T h) :
    ∑ j, alternating (fun w => M (G.S.X (pointOn G h j w s)) * (integerAt G s z h j w:ℝ)) =
      -(∑ j, M (G.S.X (G.u s + G.v j)) * (discrepancy G s z h j:ℝ)) +
      M (rescale G G.S.X s (h 0))/6 * ((∑ j, mixedWord G s z h 1 2 j:ℤ):ℝ) +
      M (rescale G G.S.X s (h 1))/6 * ((∑ j, mixedWord G s z h 0 2 j:ℤ):ℝ) +
      M (rescale G G.S.X s (h 2))/6 * ((∑ j, mixedWord G s z h 0 1 j:ℤ):ℝ) := by
  simp only [integer_term G s M z hh,sum_add_distrib,sum_neg_distrib,← mul_sum,Int.cast_sum]

#print axioms integer_term
#print axioms integer_product

end Cyclic.Orders.Joint.Polarize
end
