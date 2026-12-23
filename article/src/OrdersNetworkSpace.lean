import OrdersTorusDefs
import SharpDenomPrimitive

/-! The integer characters annihilating a primitive subtorus form the
full lattice in a rational subspace of complementary dimension. -/

noncomputable section
namespace Cyclic.Orders.Toral
open MeasureTheory Finset Sharp UnitAddTorus
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {d t r : ℕ}
open Module
open scoped Matrix

def space (i : Primitive d t) : Submodule ℚ (VecQ d) :=
  (((LinearMap.toMatrix' i.iz).map (fun z => (z:ℚ)))ᵀ).mulVecLin.ker

theorem mem_space_iff (i : Primitive d t) (k : Z d) : rat k ∈ space i ↔ i.dual k = 0 := by
  have he : ((LinearMap.toMatrix' i.iz).map (fun z => (z:ℚ)))ᵀ *ᵥ rat k =
      rat (i.dual k) :=
    funext fun j => ((Int.castRingHom ℚ).map_mulVec (LinearMap.toMatrix' i.iz)ᵀ k j).symm
  rw [space,LinearMap.mem_ker,Matrix.mulVecLin_apply,he]
  constructor
  · intro h
    funext j
    exact Int.cast_eq_zero.mp (show (i.dual k j:ℚ) = 0 from congrFun h j)
  · intro h
    funext j
    simp [rat,h]

theorem dim_space (i : Primitive d t) : finrank ℚ (space i) = d-t := by
  let A := (LinearMap.toMatrix' i.iz).map (fun z => (z:ℚ))
  have h : A.rank = t := i.dimension
  have e := (Aᵀ.mulVecLin).finrank_range_add_finrank_ker
  change Aᵀ.rank + finrank ℚ (space i) = finrank ℚ (Fin d → ℚ) at e
  rw [Matrix.rank_transpose,h,finrank_fin_fun] at e
  omega

#print axioms mem_space_iff
#print axioms dim_space
end Cyclic.Orders.Toral
end
