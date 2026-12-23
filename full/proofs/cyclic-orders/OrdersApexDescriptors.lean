import OrdersApexFibre
import OrdersFibreFromDescriptors

/-! A prescribed-frequency descriptor suffices by itself at each
order above two. No normalization estimate is needed here. -/
namespace Cyclic.Orders
set_option autoImplicit false
variable {r : ℕ}

theorem sharp_dimension_of_descriptors (hr : 1 ≤ r) (h : Fibre.Descriptors r) :
    Goal.SharpDimension (r+2) :=
  sharp_dimension_of_fibre (k := r+1) (by omega) (Fibre.from_descriptors r hr h)

theorem sharp_dimension_all (h : ∀ r, 3 ≤ r → Fibre.Descriptors r)
    (s : ℕ) (hs : 2 ≤ s) : Goal.SharpDimension s := by
  by_cases hu : s ≤ 4
  · exact sharp_dimension_le_four hs hu
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' hs
  exact sharp_dimension_of_descriptors (by omega) (h r (by omega))

#print axioms sharp_dimension_of_descriptors
#print axioms sharp_dimension_all
end Cyclic.Orders
