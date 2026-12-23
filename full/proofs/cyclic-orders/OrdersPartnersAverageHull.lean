import OrdersPartnersAverageDefs
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Convex.Topology

noncomputable section
namespace Cyclic.Orders.Nil
open Finset MeasureTheory Filter Topology
open scoped Classical BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option autoImplicit false

namespace Averaging

section Geometry
variable {E L : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (U : L → E →ₗᵢ[ℝ] E) (f : E)

def hull := closure (convexHull ℝ (Set.range (fun l => U l f)))

lemma hull_convex : Convex ℝ (hull U f) :=
  (convex_convexHull ℝ _).closure

lemma hull_closed : IsClosed (hull U f) := isClosed_closure

lemma hull_mem (l : L) : U l f ∈ hull U f :=
  subset_closure (subset_convexHull ℝ _ (Set.mem_range_self l))

lemma hull_stable [Mul L] (h : ∀ l k g, U l (U k g) = U (k*l) g) (l : L) :
    Set.MapsTo (U l) (hull U f) (hull U f) := by
  apply Set.MapsTo.closure _ (U l).continuous
  apply convexHull_min _ ((convex_convexHull ℝ _).linear_preimage (U l).toLinearMap)
  rintro _ ⟨k,rfl⟩
  change U l (U k f) ∈ convexHull ℝ (Set.range (fun j => U j f))
  rw [h]
  exact subset_convexHull ℝ _ (Set.mem_range_self (k*l))

/-- The element nearest zero in the closed convex hull of an isometric
orbit is fixed by every operator preserving the orbit. -/
theorem fixed_vector [CompleteSpace E] [Monoid L] (h : ∀ l k g, U l (U k g) = U (k*l) g) :
    ∃ v ∈ hull U f, ∀ l, U l v = v := by
  have hc := hull_convex U f
  obtain ⟨v,hv,hm⟩ := exists_norm_eq_iInf_of_complete_convex
    ⟨U 1 f,hull_mem U f 1⟩ (hull_closed U f).isComplete hc 0
  refine ⟨v,hv,?_⟩
  intro l
  have hi := (norm_eq_iInf_iff_real_inner_le_zero hc hv).mp hm (U l v) (hull_stable U f h l hv)
  rw [zero_sub,inner_neg_left,inner_sub_right,real_inner_self_eq_norm_sq] at hi
  symm
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  have he := norm_sub_sq_real v (U l v)
  rw [(U l).norm_map] at he
  nlinarith only [he,hi]

lemma hull_bound {v : E} (hv : v ∈ hull U f) {T : E → ℂ} (ht : Continuous T)
    (ha : ∀ (a b : ℝ) x y, T (a • x + b • y) = a • T x + b • T y)
    {δ : ℝ} (hb : ∀ l, ‖T (U l f)‖ ≤ δ) : ‖T v‖ ≤ δ := by
  have hc : Convex ℝ {x | ‖T x‖ ≤ δ} := by
    intro x hx y hy a b hap hbp he
    change ‖T (a • x + b • y)‖ ≤ δ
    rw [ha]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hap,Real.norm_of_nonneg hbp]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx hap)
      (mul_le_mul_of_nonneg_left hy hbp)).trans_eq (by rw [← add_mul,he,one_mul])
  exact closure_minimal (convexHull_min (Set.range_subset_iff.mpr hb) hc)
    (isClosed_le ht.norm continuous_const) hv

lemma hull_eq {v : E} (hv : v ∈ hull U f) {T : E → ℂ} (ht : Continuous T)
    (ha : ∀ (a b : ℝ) x y, T (a • x + b • y) = a • T x + b • T y)
    {z : ℂ} (hb : ∀ l, T (U l f) = z) : T v = z := by
  have hc : Convex ℝ {x | T x = z} := by
    intro x hx y hy a b _ _ he
    change T (a • x + b • y) = z
    rw [ha,show T x = z from hx,show T y = z from hy,← add_smul,he,one_smul]
  exact closure_minimal (convexHull_min (Set.range_subset_iff.mpr hb) hc)
    (isClosed_eq ht continuous_const) hv

#print axioms fixed_vector
end Geometry

end Averaging

end Cyclic.Orders.Nil
end
