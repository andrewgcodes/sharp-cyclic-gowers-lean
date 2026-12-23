import OrdersNetworkDropMax
import GowersRank
import Mathlib.Analysis.InnerProductSpace.Trace

/-! A dimension bound for the kernel of addition on three subspaces.
Expand the squared Hilbert–Schmidt norm of the difference between the
sum of the three projections and the projection onto their sum. -/

noncomputable section
namespace Cyclic.Orders.Drop
open Finset Module
open scoped Classical BigOperators
set_option autoImplicit false
variable {m d : ℕ} {ι : Type} [Fintype ι] {α : ℝ}
open Gowers.Rank
open scoped RealInnerProductSpace InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma square_project (A : Submodule ℝ E) (x : E) :
    ⟪x,A.starProjection x⟫ = ‖A.starProjection x‖^2 := by
  have he := Submodule.starProjection_eq_self_iff.mpr (A.starProjection_apply_mem x)
  rw [← real_inner_self_eq_norm_sq,A.inner_starProjection_left_eq_right x,he]

lemma overlap_sum (A B : Submodule ℝ E) (b : OrthonormalBasis ι ℝ E) :
    ∑ j, ⟪A.starProjection (b j), B.starProjection (b j)⟫ = overlap A B := by
  let P := A.orthogonalProjectionOnto.toLinearMap
  let Q := B.starProjection.toLinearMap
  have he := LinearMap.trace_comp_cycle P A.subtype Q
  rw [LinearMap.trace_eq_sum_inner _ b,
    LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ A)] at he
  refine Eq.trans ?_ (he.trans ?_)
  · apply sum_congr rfl
    intro j _
    rw [A.inner_starProjection_left_eq_right]
    rfl
  unfold overlap
  apply sum_congr rfl
  intro j _
  exact (projected_inner A _ (B.starProjection ((stdOrthonormalBasis ℝ A j):E))).trans
    (square_project B _)

lemma overlap_incl {A B : Submodule ℝ E} (h : A ≤ B) :
    overlap A B = (finrank ℝ A:ℝ) := by
  have he (j) : ‖B.starProjection ((stdOrthonormalBasis ℝ A j):E)‖^2 = 1 := by
    rw [Submodule.starProjection_eq_self_iff.mpr (h (Subtype.property _))]
    have hn : ‖((stdOrthonormalBasis ℝ A j):E)‖ = 1 := (stdOrthonormalBasis ℝ A).norm_eq_one j
    rw [hn,one_pow]
  simp only [overlap,he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

lemma project_sum (A : Submodule ℝ E) (b : OrthonormalBasis ι ℝ E) :
    ∑ j, ‖A.starProjection (b j)‖^2 = (finrank ℝ A:ℝ) := by
  have he := overlap_sum A A b
  simp only [real_inner_self_eq_norm_sq] at he
  exact he.trans (overlap_incl le_rfl)

theorem addition_defect (A B C : Submodule ℝ E) :
    (finrank ℝ A:ℝ) + finrank ℝ B + finrank ℝ C ≤
      finrank ℝ ↥(A ⊔ (B ⊔ C)) + 2 * (overlap A B + overlap A C + overlap B C) := by
  let S := A ⊔ (B ⊔ C)
  have ha : A ≤ S := le_sup_left
  have hb : B ≤ S := le_sup_of_le_right le_sup_left
  have hc : C ≤ S := le_sup_of_le_right le_sup_right
  let b := stdOrthonormalBasis ℝ E
  have h : 0 ≤ ∑ j, ‖A.starProjection (b j) + B.starProjection (b j) +
      C.starProjection (b j) - S.starProjection (b j)‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  simp only [norm_sub_sq_real,norm_add_sq_real,inner_add_left,sum_sub_distrib,
    sum_add_distrib,← Finset.mul_sum,project_sum,overlap_sum,overlap_incl ha,
    overlap_incl hb,overlap_incl hc] at h
  change _ ≤ (finrank ℝ S:ℝ) + _
  linarith only [h]

theorem defect_le (A B C : Submodule ℝ E) :
    (defect A B C:ℝ) ≤ 2 * (overlap A B + overlap A C + overlap B C) := by
  have h₁ : (finrank ℝ ↥(A ⊔ (B ⊔ C)):ℝ) + defect A B C =
      (finrank ℝ A:ℝ) + finrank ℝ ↥(B ⊔ C) := by
    unfold defect
    exact_mod_cast A.finrank_sup_add_finrank_inf_eq (B ⊔ C)
  have h₂ : (finrank ℝ ↥(B ⊔ C):ℝ) ≤ (finrank ℝ B:ℝ) + finrank ℝ C := by
    exact_mod_cast B.finrank_add_le_finrank_add_finrank C
  linarith only [addition_defect A B C,h₁,h₂]

#print axioms addition_defect
#print axioms defect_le
end Cyclic.Orders.Drop
end
