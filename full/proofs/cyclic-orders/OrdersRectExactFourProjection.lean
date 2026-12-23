import OrdersNearFourDefs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! A common real projection for comparison on actual close pairs.
The sup norm of the projection is at most the number of coordinates. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Axis
open Finset
open scoped Classical
set_option autoImplicit false
variable {s : ℕ}

def euclid (s : ℕ) : Vec s ≃ₗ[ℝ] EuclideanSpace ℝ (Fin s) :=
  (EuclideanSpace.equiv (Fin s) ℝ).symm.toLinearEquiv

lemma to_bound (x : Vec s) : ‖euclid s x‖ ≤ (s : ℝ) * ‖x‖ := by
  have he : ∑ i, euclid s (Pi.single i (x i)) = euclid s x := by
    rw [←map_sum,univ_sum_single]
  rw [←he]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => ‖x‖) ?_).trans_eq (by simp))
  intro i _
  change ‖(PiLp.single 2 i (x i) : EuclideanSpace ℝ (Fin s))‖ ≤ _
  rw [PiLp.norm_single]
  exact norm_le_pi_norm x i

lemma from_bound (x : EuclideanSpace ℝ (Fin s)) : ‖(euclid s).symm x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr (fun i => PiLp.norm_apply_le x i)

theorem projection (S : Set (Vec s)) :
    ∃ P : Vec s →ₗ[ℝ] Vec s, (∀ x ∈ S, P x = x) ∧ (∀ x, P x ∈ Submodule.span ℝ S) ∧
      ∀ x, ‖P x‖ ≤ (s : ℝ) * ‖x‖ := by
  let W := Submodule.span ℝ S
  let E := euclid s
  let T := W.map E.toLinearMap
  let P := E.symm.toLinearMap.comp (T.starProjection.toLinearMap.comp E.toLinearMap)
  refine ⟨P,?_,?_,?_⟩
  · intro x hx
    have hm : E x ∈ T := ⟨x,Submodule.subset_span hx,rfl⟩
    change E.symm (T.starProjection (E x)) = x
    rw [T.starProjection_eq_self_iff.mpr hm,E.symm_apply_apply]
  · intro x
    obtain ⟨y,hy,h⟩ := T.starProjection_apply_mem (E x)
    change E.symm (T.starProjection (E x)) ∈ W
    rw [← h]
    exact (show E.symm (E y) ∈ W from (E.symm_apply_apply y).symm ▸ hy)
  intro x
  exact (from_bound _).trans ((T.norm_starProjection_apply_le (E x)).trans (to_bound x))

#print axioms projection
end Cyclic.Orders.NearFour.Exact.Axis
end
