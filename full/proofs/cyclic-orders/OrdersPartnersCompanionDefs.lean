import OrdersDefs

noncomputable section
namespace Cyclic.Orders.Companion
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


/-- Each index specifies one variable in each of the t blocks. -/
def block (t m : ℕ) : Fin (m^t) ≃ (Fin t → Fin m) :=
  (Fintype.equivFinOfCardEq (by simp :
    Fintype.card (Fin t → Fin m) = m^t)).symm

def label (t m : ℕ) (x : Fin (t*m) → ℕ) (j : Fin (m^t)) : ℤ :=
  ∏ i : Fin t, (x (finProdFinEquiv (i,block t m j i)) : ℤ)

#print axioms block
#print axioms label

end Cyclic.Orders.Companion
end
