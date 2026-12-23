import SharpDenomPrimitive
import SharpDenomGaugeDifference

/-! The integer matrix of the obstruction on any primitive passive
subtorus, in the convention that the column is the first argument. -/

noncomputable section
namespace Cyclic.Sharp.Vertical
open Coord
open scoped Classical BigOperators
set_option autoImplicit false
variable {d : ℕ} (G : Model d)
variable (χ : Z (count G 3))
variable {s : ℕ} (l₀ : MidFreq G) (i : Primitive (count G 1) s)
  (hi : i.K ≤ (Mrat G χ).ker)
open scoped Matrix


include hi

theorem primitive_mem (x : Vec s) : i.re x ∈ kernel G χ := by
  rw [← kernel_realSpace]
  apply realSpace_mono hi
  rw [← i.range_eq]
  exact LinearMap.mem_range_self _ _

theorem primitive_period (n : Z s) : M G χ *ᵥ i.iz n = 0 := by
  rw [← kernel_integer,← i.cast]
  exact primitive_mem G χ i hi _

theorem dual_kills (v : Z (count G 2)) : i.dual ((M G χ)ᵀ *ᵥ v) = 0 := by
  have hz : M G χ * LinearMap.toMatrix' i.iz = 0 := by
    ext a b
    have hh := primitive_period G χ i hi (Pi.single b 1)
    simpa only [Matrix.mul_apply,LinearMap.toMatrix'_apply,Matrix.zero_apply,Matrix.mulVec_apply,
      Matrix.row_apply,dotProduct,Pi.zero_apply] using congrFun hh a
  rw [Primitive.dual,Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,← Matrix.transpose_mul,
    hz,Matrix.transpose_zero,Matrix.zero_mulVec]

theorem obstruction_integral (x y : Z s) :
    ∃ z : ℤ, obstruction G χ l₀ (i.re (realZ x)) (i.re (realZ y)) = (z:ℝ) := by
  rw [obstruction_apply,evenA_eq G χ (primitive_mem G χ i hi _) (primitive_mem G χ i hi _),
    i.cast,i.cast]
  obtain ⟨a,ha⟩ := pairing_whole l₀ (B_integral G (integral_realZ (i.iz x))
    (integral_realZ (i.iz y)))
  obtain ⟨b,hb⟩ := A_integral G χ (integral_realZ (i.iz x)) (integral_realZ (i.iz y))
  exact ⟨a+b,by rw [ha,hb,Int.cast_add]⟩

def skewMatrix : Matrix (Fin s) (Fin s) ℤ :=
  Matrix.of fun a b => (obstruction_integral G χ l₀ i hi (Pi.single b 1) (Pi.single a 1)).choose

theorem skew_entry (a b : Fin s) :
    (skewMatrix G χ l₀ i hi a b:ℝ) = obstruction G χ l₀ (i.re (axis b 1)) (i.re (axis a 1)) := by
  have he (k : Fin s) : realZ (Pi.single k 1) = axis k 1 := by
    funext j
    by_cases hj : j = k <;> simp [realZ,axis,hj]
  rw [← he,← he]
  exact (obstruction_integral G χ l₀ i hi _ _).choose_spec.symm

theorem skew_transpose : (skewMatrix G χ l₀ i hi)ᵀ = -(skewMatrix G χ l₀ i hi) := by
  ext a b
  apply Int.cast_injective (α := ℝ)
  rw [Matrix.transpose_apply,Matrix.neg_apply,Int.cast_neg,skew_entry,skew_entry,obstruction_skew]

#print axioms primitive_mem
#print axioms dual_kills
#print axioms skew_entry
end Cyclic.Sharp.Vertical
end
