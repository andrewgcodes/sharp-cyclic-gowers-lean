import OrdersShortQuantOrdered
import OrdersCoordQuant
import OrdersShortQuantWord

/-! Dimension-uniform polynomial estimates in the ordered coordinates
of the unitriangular realization. -/
noncomputable section
namespace Cyclic.Orders.Nil.Bin
open scoped Classical
set_option autoImplicit false

theorem ordered_lip (k : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {d : ℕ} (G : Model d), G.step = k →
      ∀ {M : ℝ}, G.ChartBound M → ∀ R : ℝ, 1 ≤ R → ∀ x y : Vec d, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖(representation G).hom.toFun x - (representation G).hom.toFun y‖ ≤
        (2*((d:ℝ)+1)*M*R)^C * ‖x-y‖ := by
  obtain ⟨C,_,hu⟩ := unit_bound k
  refine ⟨orderedExp k C,orderedExp_pos k C,?_⟩
  intro d G hk M h R hr x y hx hy
  subst k
  exact (ordered_estimate h (hu G rfl) hr hx hy).2

theorem ordered_bound (k : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {d : ℕ} (G : Model d), G.step = k →
      ∀ {M : ℝ}, G.ChartBound M → ∀ R : ℝ, 1 ≤ R → ∀ x : Vec d, ‖x‖ ≤ R →
      ‖(representation G).hom.toFun x‖ ≤ (2*((d:ℝ)+1)*M*R)^C := by
  obtain ⟨C,_,hu⟩ := unit_bound k
  refine ⟨orderedExp k C,orderedExp_pos k C,?_⟩
  intro d G hk M h R hr x hx
  subst k
  exact (ordered_estimate h (hu G rfl) hr hx hx).1

#print axioms ordered_lip
#print axioms ordered_bound
end Cyclic.Orders.Nil.Bin
end
