import OrdersShearRates

/-! Both active chart widths in the prime inverse
estimate fit the layer bounds of a single ambient step
three. This counts slots before constructing the model. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
open ArrayLift (Layer profile)
open Nil (Vec)
variable {e l : ℕ}


theorem profile_of_width (hn : 1 ≤ n) (hr : r ≤ A*n^e) (hk : 2 ≤ k)
    (he : 1 ≤ e) (hl : 1+e*(k-1) ≤ l) :
    profile (grade k r) l (layerConstant k A) n := by
  intro i hi _
  exact (level_scaled hn hr hk hi).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (exponent_drop he hl hi)))

theorem cubic_profile (hn : 1 ≤ n) (hr : r ≤ A*n) :
    profile (grade 3 r) 3 (layerConstant 3 A) n :=
  profile_of_width (e:=1) hn (by simpa using hr) (by decide) (by decide) (by decide)

theorem quadratic_profile (hn : 1 ≤ n) (hr : r ≤ A*n^2) :
    profile (grade 2 r) 3 (layerConstant 2 A) n :=
  profile_of_width hn hr (by decide) (by decide) (by decide)

theorem joint_card {s : ℕ} (hn : 1 ≤ n) (hr : r ≤ A*n) (hs : s ≤ A*n^2)
    (hi : 1 ≤ i) (hi' : i ≤ 3) :
    Fintype.card (Layer (grade 3 r) i) + Fintype.card (Layer (grade 2 s) i) ≤
      (layerConstant 3 A + layerConstant 2 A)*n^(3-i) := by
  rw [add_mul]
  exact Nat.add_le_add (cubic_profile hn hr i hi hi') (quadratic_profile hn hs i hi hi')

#print axioms profile_of_width
#print axioms cubic_profile
#print axioms quadratic_profile
#print axioms joint_card

end Cyclic.Orders.Joint.Shear
end
