import OrdersPrivateRate

/-! Preserve the rank in the capacity conclusion instead of
replacing the input rank by its provisional cubic upper bound. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open Denom.Exact (IBox)
open Cyclic.Orders.Joint.Dilation (Seed mult Covers)
namespace Plane

theorem capacity_rank (A B J K t b d : ℕ) (ht : 2 ≤ t)
    (hd : d ≤ 18 * width B (A*t^b) (A*t^b) (A*t^(b+1)) (J*t^(b+1))) :
    K*(1+d*t) ≤ K*(1+18*factor A B J)*t^(2*b+2) := by
  have hH : 1 ≤ t^b := Nat.one_le_pow _ _ (by omega)
  have hM : t^b ≤ t^(b+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hh := hd.trans (Nat.mul_le_mul_left _ (width_bound A B J _ _ hH hM))
  have he : 18*(factor A B J*(t^b*t^(b+1)))*t =
      18*factor A B J*t^(2*b+2) := by
    rw [show 2*b+2=b+(b+1)+1 by omega,pow_succ t (b+(b+1)),pow_add t b (b+1)]
    ring
  have h := (Nat.mul_le_mul_right t hh).trans_eq he
  have hpos : 1 ≤ t^(2*b+2) := Nat.one_le_pow _ _ (by omega)
  rw [mul_assoc K,add_mul,one_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add hpos h)

#print axioms capacity_rank
end Plane
end Cyclic.Orders.Joint.Menu
end
