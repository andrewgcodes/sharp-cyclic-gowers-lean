import OrdersGowersQualitativeTwo
import OrdersGowersQualitativeThree
import OrdersGowersQualitativeFour

/-! Unconditional qualitative inputs for the three orders covered by
the Fourier, Heisenberg, and cubic inverse theorems respectively. -/
namespace Cyclic.Orders.Nil.Balance
set_option autoImplicit false

theorem weak_of_le_four {s : ℕ} (hs : 2 ≤ s) (hu : s ≤ 4) : Weak s := by
  rcases (show s = 2 ∨ s = 3 ∨ s = 4 by omega) with rfl | rfl | rfl
  · exact weak_two
  · exact weak_three
  · exact weak_four

theorem qualitative_of_le_four {s : ℕ} (hs : 2 ≤ s) (hu : s ≤ 4) : Qualitative s :=
  (weak_of_le_four hs hu).qualitative

#print axioms qualitative_two
#print axioms qualitative_three
#print axioms qualitative_four
#print axioms qualitative_of_le_four
end Cyclic.Orders.Nil.Balance
