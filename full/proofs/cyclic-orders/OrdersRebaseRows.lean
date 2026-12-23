import OrdersShearSigned
import OrdersPlacementClocks

/-! Split a matrix of unrestricted clock coefficients
into an integral matrix and a bounded real remainder.
For at most two clocks the remainder is nonexpanding. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rebase
open Finset
open NearFour (Vec AffineLift)
open Nil (integral)
open scoped Classical BigOperators
set_option autoImplicit false
variable {b r s : ℕ} {R : Fin r → Vec b} {a x y : Vec r} {c u v : Vec b} {B : ℝ}


def rows (R : Fin r → Vec b) : Vec b →ₗ[ℝ] Vec r :=
  LinearMap.pi fun i => ∑ j, R i j • LinearMap.proj j

def whole (R : Fin r → Vec b) : Vec b →ₗ[ℝ] Vec r :=
  rows (fun i j => (round (R i j) : ℝ))

def residual (R : Fin r → Vec b) := rows R - whole R

lemma rows_apply (R : Fin r → Vec b) (u : Vec b) (i : Fin r) :
    rows R u i = Placement.row (R i) u := by
  simp only [rows,LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    LinearMap.proj_apply,smul_eq_mul,Placement.row]

lemma whole_apply (R : Fin r → Vec b) (u : Vec b) (i : Fin r) :
    whole R u i = Placement.roundedRow (R i) u :=
  rows_apply _ _ _

lemma whole_integer (R : Fin r → Vec b) (hu : integral u) : integral (whole R u) := by
  intro i
  rw [whole_apply]
  exact Placement.rounded_integral _ hu

theorem residual_apply (R : Fin r → Vec b) (u : Vec b) (i : Fin r) :
    residual R u i = Placement.residual (R i) u := by
  rw [residual,LinearMap.sub_apply,Pi.sub_apply,rows_apply,whole_apply,Placement.split_row]

theorem residual_norm (hb : b ≤ 2) (R : Fin r → Vec b) (u : Vec b) :
    ‖residual R u‖ ≤ ‖u‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  rw [Real.norm_eq_abs,residual_apply]
  refine (Placement.residual_bound _ (fun j => Nil.abs_coord_le u j)).trans ?_
  have he : (b:ℝ) ≤ 2 := by exact_mod_cast hb
  exact (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ ‖u‖/2)).trans_eq (by ring)

#print axioms rows_apply
#print axioms whole_apply
#print axioms whole_integer
#print axioms residual_apply
#print axioms residual_norm

end Cyclic.Orders.Joint.Rebase
end
