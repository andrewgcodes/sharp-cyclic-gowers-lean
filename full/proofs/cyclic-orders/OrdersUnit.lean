import OrdersBinRep
import OrdersPartnersCard
import OrdersDenomMatrix
import OrdersControlTransferDefs

/-! Realization by matrices on the weighted binomial polynomials. -/
noncomputable section
namespace Cyclic.Orders.Nil
set_option autoImplicit false

theorem unit_embed : Transfer.UnitEmbed := by
  intro d G
  have h := Bin.representation G
  exact ⟨_,h.model,h.step,(Tri.dim_le _).trans (Nat.pow_le_pow_left (Bin.index_card G) 2),
    h.heights.1,h.heights.2,h.hom,h.extend_decoder⟩

#print axioms unit_embed
end Cyclic.Orders.Nil
end
