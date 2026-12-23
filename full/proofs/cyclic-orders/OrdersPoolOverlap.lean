import OrdersPoolShift

/-! Overlap of a noise law with each of its accepted shifts
gives simultaneous control after a single smoothing choice. -/
noncomputable section
namespace Cyclic.Orders.Joint.Pool
open Finset
open NearFour (convPow pinsker)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] [Fintype G]

lemma overlap {Z : Law G} {v : G} (h : variation Z v ≤ 1/3) :
    2/3 ≤ ∑ z, min (Z.mass z) (Z.mass (z+v)) := by
  have hh : (∑ z, Z.mass z) - variation Z v ≤
      ∑ z, min (Z.mass z) (Z.mass (z+v)) := by
    rw [variation,← sum_sub_distrib]
    apply sum_le_sum
    intro z _
    exact le_min (sub_le_self _ (abs_nonneg _)) (by linarith [neg_le_abs (Z.mass (z+v)-Z.mass z)])
  rw [Z.total] at hh
  linarith only [hh,h]

theorem amplify {Y Z : Law G} {v : G} (hv : variation Z v ≤ 1/3) :
    variation Y v ≤ 3*Z.avg (dev Y (Y.conv Z)) := by
  let a := dev Y (Y.conv Z)
  let m := fun z => min (Z.mass z) (Z.mass (z+v))
  have he (z : G) : m z * variation Y v ≤ Z.mass z*a z + Z.mass (z+v)*a (z+v) := by
    apply (mul_le_mul_of_nonneg_left (dev_pair Y (Y.conv Z) z v)
      (show 0 ≤ m z from le_min (Z.nn _) (Z.nn _))).trans
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (dev_nonneg ..))
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (dev_nonneg ..))
  have h := sum_le_sum (s:=univ) (fun z _ => he z)
  rw [← sum_mul,sum_add_distrib,
    show ∑ z, Z.mass (z+v)*a (z+v) = ∑ z, Z.mass z*a z from
      Equiv.sum_comp (Equiv.addRight v) (fun z => Z.mass z*a z)] at h
  have h₀ : 0 ≤ variation Y v := sum_nonneg (fun _ _ => abs_nonneg _)
  have hh := (mul_le_mul_of_nonneg_right (overlap hv) h₀).trans h
  change variation Y v ≤ 3*(∑ z, Z.mass z*a z)
  linarith only [hh]

theorem amplified {Y Z : Law G} {v : G} {ε : ℝ} (hε : 0 ≤ ε)
    (hv : variation Z v ≤ 1/3) (h : 36*Y.cost Z ≤ ε^2) :
    variation Y v ≤ ε := by
  apply (amplify (Y:=Y) hv).trans
  exact le_of_sq_le_sq (by nlinarith only [dev_bound Y Z,h]) hε

#print axioms amplified
end Cyclic.Orders.Joint.Pool
end
