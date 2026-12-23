import OrdersChartCoefficients
import OrdersCoefficientsNearFour

/-! The scaled product can be regarded as the image of a
single sup-norm vector. Large scales do not affect the source
dimension. -/
noncomputable section
namespace Cyclic.Orders.Joint.Scale
open Finset
open Cube (pr)
open Sharp (eps)
open NearFour (Vec Lifts)
open NearFour.Metric (Close)
open NearFour.Slope (alt4 Quad)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r d n m : ℕ} {G V : Type} [AddCommGroup G] [AddCommGroup V] [Module ℝ V]

def unpack (r d : ℕ) : Vec (r*d) →ₗ[ℝ] (Fin r → Vec d) where
  toFun x i j := x (finProdFinEquiv (i,j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def flatten (F : (Fin r → Vec d) →+ G) (B : ℝ) : Vec (r*d) →+ G :=
  F.comp (B • (unpack r d)).toAddMonoidHom

theorem error_iff (F : (Fin r → Vec d) →+ G) {B R : ℝ} (hB : 0 < B) (hR : 0 ≤ R)
    (x : G) :
    Close (flatten F B) R x ↔ Close F (B*R) x := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine ⟨B • unpack r d z,?_,rfl⟩
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hB]
    apply mul_le_mul_of_nonneg_left _ hB.le
    exact (pi_norm_le_iff_of_nonneg hR).mpr (fun i =>
      (pi_norm_le_iff_of_nonneg hR).mpr fun j => (norm_le_pi_norm z _).trans hz)
  rintro ⟨z,hz,rfl⟩
  let t := fun k : Fin (r*d) =>
    B⁻¹ * z (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  have he : unpack r d t = B⁻¹ • z := by
    funext i j
    change B⁻¹ * z (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1
      (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2 = B⁻¹ * z i j
    rw [Equiv.symm_apply_apply]
  refine ⟨t,(pi_norm_le_iff_of_nonneg hR).mpr ?_,?_⟩
  · intro k
    unfold t
    rw [norm_mul,norm_inv,Real.norm_of_nonneg hB.le,inv_mul_le_iff₀ hB]
    exact (norm_le_pi_norm _ _).trans ((norm_le_pi_norm z _).trans hz)
  change F (B • unpack r d t) = F z
  rw [he,smul_inv_smul₀ hB.ne']

#print axioms error_iff
end Cyclic.Orders.Joint.Scale
end
