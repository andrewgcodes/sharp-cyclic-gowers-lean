import OrdersShearTop

/-! Transport the additive tensor map to ordered
coordinates. For integer tensor coefficients the integral
points on this map are precisely the integral shifts. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
open ArrayLift (Layer profile)
open Nil (Vec)
open Gowers
variable {s : ℕ} {B : ℝ} {a b : ℂ} {X Y : Vec r} {U V : Vec s}
variable {P : Coefficients k r} {x y : Shifts k r}


theorem point_add (P : Coefficients k r) (x y : Shifts k r) :
    point P (x+y) = (raw k r).model.mul (point P x) (point P y) := by
  unfold point
  rw [← Nil.Raw.decode_mul,lift_add]
  change _ = (raw k r).decode (join k r (pack k r (lift P x)) (pack k r (lift P y)))
  rw [join,Equiv.symm_apply_apply,Equiv.symm_apply_apply]

lemma point_zero (P : Coefficients k r) : point P 0 = 0 := by
  have he : pack k r 1 = 0 := by
    apply (pack k r).symm.injective
    rw [Equiv.symm_apply_apply,unpack_zero]
  rw [point,lift_zero,he,Nil.Raw.decode_zero]

theorem point_integral (hp : IsIntegral P) :
    Nil.integral (point P x) ↔ IsGrid x := by
  constructor
  · intro h
    have ht := (raw k r).encode_integral h
    rw [point,Nil.Raw.encode_decode] at ht
    exact ((pack_integral _).mp ht).1
  intro h
  exact (raw k r).decode_integral ((pack_integral _).mpr (lift_integral hp h))

lemma repeated_grid (hk : 1 ≤ k) :
    IsGrid (repeatInput k X) ↔ Nil.integral X :=
  ⟨fun h => h ⟨0,hk⟩,fun h _ => h⟩

lemma repeated_congr (P : Coefficients k r) (h : Nil.integral (Y-X)) :
    (raw k r).model.EquivMod (point (nearest P) (repeatInput k X))
      (point (nearest P) (repeatInput k Y)) :=
  point_congr (nearest_integral P) (fun _ => h)

#print axioms point_add
#print axioms point_zero
#print axioms point_integral
#print axioms repeated_grid
#print axioms repeated_congr

end Cyclic.Orders.Joint.Shear
end
