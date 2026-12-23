import OrdersNetworkDropPack
import OrdersCoordIdealLinear

/-! The rational density estimate implies a real estimate with
arbitrarily chosen subspaces. A factor 3/2 suffices to reach radial
position at twice the initial slope. -/

noncomputable section
namespace Cyclic.Orders.Drop
open Finset Module
open scoped Classical BigOperators
set_option autoImplicit false
variable {m d : ℕ} {ι : Type} [Fintype ι] [Nonempty ι] {α : ℝ}
open Sharp.Vertical (realSpace realSpace_finrank realQ)
open Sharp (VecQ)
open Coord (Vec)

theorem Slope.real {U : ι → Submodule ℚ (VecQ m)} (h : Slope U α) (ha : 0 ≤ α) :
    Slope (fun i => realSpace (U i)) (3/2 * α) := by
  intro L
  obtain ⟨A,B,hA,hB,h₁,h₂,hcomp⟩ := pack_compare L U
  let _ := hA
  let _ := hB
  have hp : 0 < (finrank ℚ A:ℝ) := by exact_mod_cast (show 0 < finrank ℚ A from h₁)
  have hd (i) : finrank ℝ ↥(L ⊓ realSpace (U i)) * finrank ℚ A ≤
      finrank ℚ ↥(pack L B ⊓ restrict (U i)) := by
    let _ := Submodule.finiteDimensional_of_le
      (show pack L B ⊓ restrict (U i) ≤ pack L B from inf_le_left)
    exact (pack_dim _ A).symm.trans_le (Submodule.finrank_mono (hcomp i))
  apply le_of_mul_le_mul_right _ hp
  rw [expect_mul]
  refine (expect_le_expect fun i _ => ?_).trans ((h.finite (pack L B)).trans ?_)
  · exact_mod_cast hd i
  rw [pack_dim,Nat.cast_mul]
  nlinarith only [mul_le_mul_of_nonneg_left h₂
    (mul_nonneg ha (Nat.cast_nonneg (α := ℝ) (finrank ℝ L)))]

lemma defect_real (A B C : Submodule ℚ (VecQ m)) :
    defect (realSpace A) (realSpace B) (realSpace C) = defect A B C := by
  rw [defect,← Nil.realSpace_sup,← Nil.realSpace_inf,realSpace_finrank]
  rfl

abbrev Euclid (m : ℕ) := EuclideanSpace ℝ (Fin m)
def toL2 (m : ℕ) : Vec m ≃ₗ[ℝ] Euclid m :=
  (EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearEquiv

def realImage (A : Submodule ℚ (VecQ m)) := (realSpace A).map (toL2 m).toLinearMap

lemma realImage_dim (A : Submodule ℚ (VecQ m)) :
    finrank ℝ (realImage A) = finrank ℚ A := by
  rw [realImage,LinearEquiv.finrank_map_eq,realSpace_finrank]

lemma realImage_defect (A B C : Submodule ℚ (VecQ m)) :
    defect (realImage A) (realImage B) (realImage C) = defect A B C :=
  (defect_map (toL2 m) _ _ _).trans (defect_real _ _ _)

#print axioms Slope.real
#print axioms realImage_defect
end Cyclic.Orders.Drop
end
