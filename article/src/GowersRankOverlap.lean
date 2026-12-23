import GowersRankDefs

/-! The overlap is the squared Hilbert–Schmidt norm of the cross projection.
Parseval and Cauchy–Schwarz bound cross inner products directly. -/
noncomputable section
open Finset Module
open scoped BigOperators RealInnerProductSpace InnerProductSpace
namespace Cyclic.Gowers.Rank
open Counting
set_option autoImplicit false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type} [AddCommGroup H] [Fintype H]

def overlap (A B : Submodule ℝ E) : ℝ :=
  ∑ j, ‖B.starProjection (stdOrthonormalBasis ℝ A j : E)‖^2

theorem overlap_nonneg (A B : Submodule ℝ E) : 0 ≤ overlap A B :=
  sum_nonneg fun _ _ => sq_nonneg _

omit [AddCommGroup H] in
theorem overlap_mean (V : H → Submodule ℝ E) (A : Submodule ℝ E) {β : ℝ}
    (hv : ∀ x : E, (𝔼 i, ‖(V i).starProjection x‖^2) ≤ β * ‖x‖^2) :
    (𝔼 i, overlap A (V i)) ≤ β * finrank ℝ A := by
  unfold overlap
  rw [expect_sum_comm]
  apply le_trans (sum_le_sum (s := univ) fun i _ => hv (stdOrthonormalBasis ℝ A i : E))
  have he (i : Fin (finrank ℝ A)) : ‖(stdOrthonormalBasis ℝ A i : E)‖ = 1 :=
    (stdOrthonormalBasis ℝ A).norm_eq_one i
  simp [he,mul_comm]

theorem projected_inner (A : Submodule ℝ E) (u : A) (v : E) :
    ⟪u,A.orthogonalProjectionOnto v⟫ = ⟪(u:E),v⟫ :=
  Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left u v

theorem projection_bound (A B : Submodule ℝ E) {v : E} (hv : v ∈ B) :
    ‖A.orthogonalProjectionOnto v‖^2 ≤ overlap A B * ‖v‖^2 := by
  let b := stdOrthonormalBasis ℝ A
  rw [← b.sum_sq_inner_right, overlap, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [projected_inner]
  have he : ⟪B.starProjection (b i : E),v⟫ = ⟪(b i : E),v⟫ := by
    rw [B.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hv]
  rw [← he, ← sq_abs, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) _

theorem small_inner {A B : Submodule ℝ E} {u v : E} (hu : u ∈ A) (hv : v ∈ B)
    (h : overlap A B ≤ 1/16) : |⟪u,v⟫| ≤ ‖u‖*‖v‖/4 := by
  have hp := (projection_bound A B hv).trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  have hq : ‖A.orthogonalProjectionOnto v‖ ≤ ‖v‖/4 :=
    le_of_sq_le_sq (hp.trans_eq (by ring)) (by positivity)
  rw [← projected_inner A ⟨u,hu⟩ v]
  apply le_trans (abs_real_inner_le_norm _ _)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hq (norm_nonneg _)

theorem direct_zero {A B C : Submodule ℝ E} (hab : overlap A B ≤ 1/16)
    (hac : overlap A C ≤ 1/16) (hbc : overlap B C ≤ 1/16)
    {u v w : E} (hu : u ∈ A) (hv : v ∈ B) (hw : w ∈ C) (hs : u+v+w = 0) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  have huv := (abs_le.mp (small_inner hu hv hab)).1
  have huw := (abs_le.mp (small_inner hu hw hac)).1
  have hvw := (abs_le.mp (small_inner hv hw hbc)).1
  have h : ‖u+v+w‖^2 = 0 := by rw [hs,norm_zero]; norm_num
  rw [norm_add_sq_real,norm_add_sq_real,inner_add_left] at h
  have he : ‖u‖^2+‖v‖^2+‖w‖^2 ≤ 0 := by
    nlinarith only [h,huv,huw,hvw,sq_nonneg (‖u‖-‖v‖),sq_nonneg (‖u‖-‖w‖),sq_nonneg (‖v‖-‖w‖)]
  refine ⟨norm_eq_zero.mp ?_,norm_eq_zero.mp ?_,norm_eq_zero.mp ?_⟩ <;>
    nlinarith only [he,sq_nonneg ‖u‖,sq_nonneg ‖v‖,sq_nonneg ‖w‖]

#print axioms direct_zero
end Cyclic.Gowers.Rank
