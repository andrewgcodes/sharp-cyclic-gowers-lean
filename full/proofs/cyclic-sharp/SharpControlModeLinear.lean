import SharpControlQuotient
import SharpDenomGaugeProjectionDefs
import SharpDenomNil

/-!
# A rational right inverse on the actual range

The anchor row of a vertical projection can be redundant. Retain it
without any case split: a rational right inverse on the image is
extended linearly, then the identity is transported to the real span.
-/
noncomputable section
namespace Cyclic.Sharp.Vertical.SparseChart
open Coord Transfer Finset
open scoped Matrix
set_option autoImplicit false
variable {d : ℕ} {ι : Type} [Fintype ι]

def realRows (x : ι → ℚ) : ι → ℝ := fun i => x i

omit [Fintype ι] in
lemma rational_section (A : VecQ d →ₗ[ℚ] (ι → ℚ)) :
    ∃ R : (ι → ℚ) →ₗ[ℚ] VecQ d, ∀ x, A (R (A x)) = A x := by
  obtain ⟨r,hr⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  obtain ⟨R,hR⟩ := r.exists_extend
  refine ⟨R,fun x => ?_⟩
  have h : R (A x) = r (A.rangeRestrict x) := LinearMap.congr_fun hR (A.rangeRestrict x)
  rw [h]
  exact congrArg Subtype.val (LinearMap.congr_fun hr (A.rangeRestrict x))

omit [Fintype ι] in
lemma rows_of_rational (L : Vec d →ₗ[ℝ] (ι → ℝ))
    (h : ∀ j i, IsQ (L (axis j 1) i)) :
    ∃ A : VecQ d →ₗ[ℚ] (ι → ℚ), ∀ x, realRows (A x) = L (realQ x) := by
  unfold IsQ at h
  choose a ha using h
  let M : Matrix ι (Fin d) ℚ := Matrix.of fun i j => a j i
  refine ⟨M.mulVecLin,fun x => ?_⟩
  conv_rhs => rw [← unit_expansion (realQ x)]
  ext i
  simp only [realRows,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,M,Matrix.of_apply,Rat.cast_sum,
    Rat.cast_mul,realQ,ha]
  exact sum_congr rfl fun j _ => mul_comm _ _

def recoverLinear (R : ι → Vec d) : (ι → ℝ) →ₗ[ℝ] Vec d where
  toFun y := ∑ i, y i • R i
  map_add' x y := by simp [add_smul,sum_add_distrib]
  map_smul' a x := by simp [smul_smul,smul_sum]

lemma lift_rows (L : Vec d →ₗ[ℝ] (ι → ℝ))
    (h : ∀ j i, IsQ (L (axis j 1) i)) :
    ∃ Z : ι → Vec d, (∀ i, RatVec (Z i)) ∧ ∀ x, (∑ i, L x i • L (Z i)) = L x := by
  classical
  obtain ⟨A,hA⟩ := rows_of_rational L h
  obtain ⟨R,hR⟩ := rational_section A
  let Z := fun i => realQ (R (Pi.single i 1))
  have hZ (i) : RatVec (Z i) := fun j => ⟨_,rfl⟩
  have hr (y : ι → ℚ) : recoverLinear Z (realRows y) = realQ (R y) := by
    have he : ∑ i, y i • (Pi.single i 1 : ι → ℚ) = y := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply,mul_ite]
    have he' : R y = ∑ i, y i • R (Pi.single i 1) := by
      simpa only [map_sum,map_smul] using (congrArg R he).symm
    ext j
    rw [he']
    simp only [realRows,recoverLinear,LinearMap.coe_mk,AddHom.coe_mk,Z,realQ,
      Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Rat.cast_sum,Rat.cast_mul]
  have hi (y : VecQ d) : L (recoverLinear Z (L (realQ y))) = L (realQ y) := by
    rw [← hA,hr,← hA,hR]
  have hu : L.comp ((recoverLinear Z).comp L) = L := by
    apply LinearMap.pi_ext
    intro i a
    have he : (Pi.single i a : Vec d) = a • realQ (Pi.single i 1) := by
      ext j
      by_cases hij : j = i <;> simp [realQ,hij]
    rw [he,map_smul,map_smul]
    exact congrArg (a • ·) (hi (Pi.single i 1))
  refine ⟨Z,hZ,fun x => ?_⟩
  simpa only [LinearMap.comp_apply,recoverLinear,LinearMap.coe_mk,AddHom.coe_mk,
    map_sum,map_smul] using LinearMap.congr_fun hu x

#print axioms lift_rows
end Cyclic.Sharp.Vertical.SparseChart
