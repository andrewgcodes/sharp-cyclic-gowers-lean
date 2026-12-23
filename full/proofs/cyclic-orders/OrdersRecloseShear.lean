import OrdersRecloseMatrix

/-! Absorb the bounded real error into the top
lift and append the mixed coordinates themselves. The
remaining shear is integral on the entire grid. -/
noncomputable section
namespace Cyclic.Orders.Joint.Reclose
open Finset Module
open NearFour (Vec)
open Coord (integral)
open NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false

open Pivot (axis expansion)
variable {d q m : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : Vec m →ₗ[ℝ] Vec q) (A : Vec m →ₗ[ℝ] V) (χ : Vec q →ₗ[ℝ] V)


def shear : Vec m →ₗ[ℝ] Vec (q+m) where
  toFun w := Fin.append (whole B w) w
  map_add' x y := by
    funext i
    cases i using Fin.addCases <;> simp
  map_smul' c x := by
    funext i
    cases i using Fin.addCases <;> simp

def insertTop (m : ℕ) : Vec q →ₗ[ℝ] Vec (q+m) where
  toFun x := Fin.append x (0 : Vec m)
  map_add' x y := by
    funext i
    cases i using Fin.addCases <;> simp
  map_smul' c x := by
    funext i
    cases i using Fin.addCases <;> simp

lemma app_integer {x : Vec q} {y : Vec m} (hx : integral x) (hy : integral y) :
    integral (Fin.append x y) := by
  intro i
  cases i using Fin.addCases with
  | left j => rw [Fin.append_left];exact hx j
  | right j => rw [Fin.append_right];exact hy j

lemma shear_integer {w : Vec m} (hw : integral w) : integral (shear B w) :=
  app_integer (whole_integer B hw) hw

lemma insert_integer {v : Vec q} (hv : integral v) : integral (insertTop m v) :=
  app_integer hv Coord.integral_zero

def lifted (v : Vec q) (w : Vec m) := Fin.append (v-small B w) w

lemma lift_eq (v : Vec q) (w : Vec m) :
    lifted B v w = insertTop m (v-B w) + shear B w := by
  funext i
  change Fin.append (v-small B w) w i =
    Fin.append (v-B w) (0 : Vec m) i + Fin.append (whole B w) w i
  cases i using Fin.addCases <;> simp [small]
  ring

lemma lifted_bound {v : Vec q} {w : Vec m} {R : ℝ} (hv : ‖v‖ ≤ R) (hw : ‖w‖ ≤ R) :
    ‖lifted B v w‖ ≤ R+m*R := by
  refine (Test.app_norm ..).trans (max_le ?_ ?_)
  · exact (norm_sub_le ..).trans (add_le_add hv ((small_bound B w).trans
      (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _))))
  have hR := (norm_nonneg _).trans hw
  exact hw.trans (le_add_of_nonneg_right (by positivity))

#print axioms shear_integer
#print axioms insert_integer
#print axioms lift_eq
#print axioms lifted_bound

end Cyclic.Orders.Joint.Reclose
end
