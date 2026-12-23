import OrdersLayersFlagSkew

/-! The polynomial is common to every edge tuple. Its normalized
polarization gives an affine r-fold difference on the whole space
and the explicit skew correction on the simultaneous shifts. -/
namespace Cyclic.Orders.Flag
open Primitive
set_option autoImplicit false

theorem primitive (r : ℕ) : PrimitiveStatement r := by
  intro m k T hs vis act
  let P := polynomial T vis act
  refine ⟨P,?_⟩
  intro h
  exact ⟨delta (fun z => P (fun _ => z)) h 0,linearPart P h,
    affine P h,linearPart_skew T hs vis act h⟩

#print PrimitiveStatement
#print axioms primitive
end Cyclic.Orders.Flag
