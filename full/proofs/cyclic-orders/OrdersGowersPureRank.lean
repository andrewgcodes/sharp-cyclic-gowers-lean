import OrdersPartnersCrossDefs
import SharpDenomPrimitive
import SharpNetworkProjectionRank
import SharpDenomNilBasis

/-! Restriction to a primitive subtorus deletes at most one rank per
missing row and one rank per missing column. Work over ℚ for this
calculation and return to the integral commutator matrix. -/
noncomputable section
namespace Cyclic.Orders.Nil.Pure
open Sharp MeasureTheory Filter UnitAddTorus
open scoped Classical ComplexConjugate BigOperators Matrix
set_option autoImplicit false
variable {n d s : ℕ} {M : Twist.IMat d} {B : Vec d → Vec d → ℝ}
  {θ : Z d → ℂ} {f : Vec d → ℂ}

open Module

def matrix (i : Primitive d s) (M : Twist.IMat d) : Twist.IMat s :=
  (LinearMap.toMatrix' i.iz)ᵀ * M * LinearMap.toMatrix' i.iz

lemma matrix_eval (i : Primitive d s) (M : Twist.IMat d) (k : Z s) :
    matrix i M *ᵥ k = i.dual (M *ᵥ i.iz k) := by
  rw [matrix,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,LinearMap.toMatrix'_mulVec]
  rfl

lemma rank_loss {a : ℕ} {T : Matrix (Fin s) (Fin d) ℚ} (ht : T.rank = s)
    (A : Matrix (Fin d) (Fin a) ℚ) :
    A.rank ≤ (T * A).rank + (d - s) := by
  have ht' := T.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_fin_fun] at ht'
  change T.rank + _ = d at ht'
  have hk : finrank ℚ T.mulVecLin.ker = d - s := by omega
  rw [Matrix.rank, Matrix.rank, Matrix.mulVecLin_mul,LinearMap.range_comp,← hk]
  rw [← Sharp.Nil.finrank_map_ker A.mulVecLin.range T.mulVecLin]
  exact Nat.add_le_add_left (Submodule.finrank_mono inf_le_right) _

lemma rank_restrict (i : Primitive d s) (M : Twist.IMat d) :
    M.rank ≤ 2*(d-s) + (matrix i M).rank := by
  let T := (LinearMap.toMatrix' i.iz).map (fun z => (z:ℚ))
  let A := M.map (fun z => (z:ℚ))
  have ht : Tᵀ.rank = s := by
    rw [Matrix.rank_transpose]
    exact i.dimension
  have ha := rank_loss ht A
  have hb := rank_loss ht (Tᵀ*A)ᵀ
  rw [Matrix.rank_transpose,← Matrix.transpose_mul,Matrix.rank_transpose] at hb
  have he : (matrix i M).rank = (Tᵀ * A * T).rank := by
    rw [← Ext.rank_rat,matrix]
    change (((LinearMap.toMatrix' i.iz)ᵀ * M * LinearMap.toMatrix' i.iz).map
      (Int.castRingHom ℚ)).rank = _
    rw [Matrix.map_mul, Matrix.map_mul]
    rfl
  rw [he,← Ext.rank_rat M]
  change A.rank ≤ _
  omega

#print axioms matrix_eval
#print axioms rank_restrict

end Cyclic.Orders.Nil.Pure
end
