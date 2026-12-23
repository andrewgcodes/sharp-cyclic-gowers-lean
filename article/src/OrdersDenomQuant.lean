import OrdersDenomQuantBin
import OrdersCoordQuant
import OrdersShortQuant

/-! Quantitative inverse to the ordered binomial representation.
The radius threshold and the reciprocal Lipschitz bound use the same
power. All constants are chosen before the source and its height. -/

noncomputable section
namespace Cyclic.Orders.Nil.Bin
open scoped Classical
set_option autoImplicit false

theorem inverse_bound (k : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {d : ℕ} (G : Model d), G.step = k →
    ∀ {M : ℝ}, G.ChartBound M → ∀ x y : Vec d, ∀ b : Vec (Tri.dim (grade G)),
    ‖b‖ ≤ ((2*((d:ℝ)+1)*M)^C)⁻¹ →
    (representation G).model.EquivMod
      ((representation G).model.mul b ((representation G).hom.toFun x))
      ((representation G).hom.toFun y) →
    G.dist x y ≤ (2*((d:ℝ)+1)*M)^C * ‖b‖ := by
  obtain ⟨a,_,hU⟩ := unit_bound k
  obtain ⟨c,_,hπ⟩ := ordered_lip k
  refine ⟨inverse_exp k a c,Tri.Quant.cost_pos _,?_⟩
  intro d G hk M hM x y b hb he
  exact inverse_of_bounds G hk hM.one (hU G hk) (hπ G hk hM) x y b hb he

#print axioms inverse_bound
end Cyclic.Orders.Nil.Bin
end
