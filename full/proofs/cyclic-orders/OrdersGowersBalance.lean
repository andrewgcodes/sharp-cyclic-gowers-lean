import OrdersGowersBalanceAverage
import OrdersPartnersBalance

/-! Equidistribution in every fixed finite step. The paired orbit
still lives at the original step, but its test is invariant under
the diagonal terminal layer and hence factors one step lower. -/
noncomputable section
namespace Cyclic.Orders.Nil.Balance
set_option autoImplicit false

theorem distributed (d : ℕ) (G : Model d) : Distributed G := by
  have h {e : ℕ} (H : Model e) : RarePairHits H :=
    fun S _ hε => pair_rare S hε
  exact of_rare h G.step G rfl

#print axioms distributed
end Cyclic.Orders.Nil.Balance
end
