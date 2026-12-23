import OrdersGowersQualitativeEmbed
import SharpBalanceWeak
import SharpDenomBalance

/-! The finite menu from the cyclic order-four inverse theorem already
uses degree-three coordinates. Transport it without changing the samples. -/
noncomputable section
namespace Cyclic.Orders.Nil.Balance
open Finset
open scoped Classical
set_option autoImplicit false

def Legacy.four (A : Sharp.Balance.Entry) : Entry 4 :=
  Legacy.entry A.model A.model.degree A.readout A.unit

theorem weak_four : Weak 4 := by
  have h := Sharp.Balance.weak_of_finite (fun d => Sharp.Balance.finite_models d 2)
  intro δ hd hu
  obtain ⟨η,S,he,H⟩ := h δ hd hu
  refine ⟨η,S.image Legacy.four,0,he,?_⟩
  intro p _ _ _ f hf hδ
  obtain ⟨A,hA,g,hg⟩ := H p f hf hδ
  exact ⟨Legacy.four A,mem_image_of_mem _ hA,Legacy.cycle A.model A.model.degree g,hg⟩

theorem qualitative_four : Qualitative 4 := weak_four.qualitative

#print axioms weak_four
#print axioms qualitative_four
end Cyclic.Orders.Nil.Balance
end
