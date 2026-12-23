import OrdersDropMetricBudget
import OrdersOrderedMetricReadout

/-! Metric comparison in chain-return §3, equations (5)–(6). We take
anchors of the uncentred triple sum. This permits zero reference maps. -/
noncomputable section
namespace Cyclic.Orders.Drop.Metric
open Finset Module Sharp Cube Ordered Coefficients Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false

theorem reduce (m r : ℕ) :
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {n L t d e : ℕ}, 2 ≤ n → n ≤ L →
    ∀ {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
      (B : Balls V), Short.Lift.Stable B →
      ∀ {A : Finset V} {F : H → Tab m r H V} {P : Fin e → V} {T : Tab m r H (X d)}
        {S : H → Prop} {M : H → Mat d V},
        Eq5 B A t n L F P T S M → Eq6 B A (L^C*t) (C*n) (L^C) F P T S M := by
  apply compare_of_difference (c:=diffCost m r)
  intro H V _ _ _ _ d L n T C ht D he
  exact Err.difference (C:=C) ht D he

#print axioms reduce
end Cyclic.Orders.Drop.Metric
end
