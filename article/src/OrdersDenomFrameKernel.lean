import OrdersDenomFrameDefs

/-! A torus frequency extends to a rational functional on the ambient
Lie coordinates. Its vanishing on a central subspace costs at most one
dimension, including the zero frequency. -/

noncomputable section
namespace Cyclic.Orders.Nil
open Module Finset Cyclic.Sharp.Vertical
open Cyclic.Sharp (Z Torus Ext)
open scoped Classical BigOperators
set_option autoImplicit false
variable {d r : ℕ} {G : Model d} {N : Submodule ℚ (VecQ d)}

namespace Frame
variable (A : Frame G N r) (χ : Z r)

def βReal : Vec d →ₗ[ℝ] ℝ := (pairing χ).comp (extendQ A.retract)

theorem βReal_apply (x : Vec d) : A.βReal χ x = pairing χ (extendQ A.retract x) := rfl

theorem βReal_lift (x : Vec r) : A.βReal χ (extendQ A.φ x) = pairing χ x := by
  rw [βReal_apply,A.retract_real]

theorem βReal_cast (x : VecQ d) : A.βReal χ (realQ x) = (A.β χ x:ℝ) := by
  rw [βReal_apply,extendQ_apply,β,LinearMap.comp_apply,Fintype.linearCombination_apply]
  change (∑ i, (χ i:ℝ) * ((A.retract x i:ℚ):ℝ)) = _
  simp only [smul_eq_mul,Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem ker_le : A.ker χ ≤ N := inf_le_left

theorem ker_central : G.Central (A.ker χ) := A.central.mono (A.ker_le χ)

theorem ker_ideal : G.ideal (A.ker χ) := (A.ker_central χ).ideal

theorem mem_ker (x : VecQ d) : x ∈ A.ker χ ↔ x ∈ N ∧ A.β χ x = 0 := Iff.rfl

theorem ker_dim : finrank ℚ N ≤ finrank ℚ (A.ker χ)+1 := by
  have hm : finrank ℚ ↥(N ⊔ (A.β χ).ker) ≤ finrank ℚ (VecQ d) := Submodule.finrank_le _
  have hh := Submodule.finrank_sup_add_finrank_inf_eq N (A.β χ).ker
  have he := (A.β χ).finrank_range_add_finrank_ker
  have hl := (A.β χ).range.finrank_le
  rw [finrank_self] at hl
  unfold ker
  omega

theorem real_ker : realSpace (A.β χ).ker = (A.βReal χ).ker := by
  let B : VecQ d →ₗ[ℚ] VecQ 1 := LinearMap.pi (fun _ => A.β χ)
  have hb : B.ker = (A.β χ).ker := by
    ext x
    constructor
    · intro hx
      exact congrFun (LinearMap.mem_ker.mp hx) 0
    · intro hx
      exact LinearMap.mem_ker.mpr (funext fun _ => LinearMap.mem_ker.mp hx)
  have h (x : Vec d) (i : Fin 1) : extendQ B x i = A.βReal χ x := by
    rw [← unit_expansion x]
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply]
    apply sum_congr rfl
    intro j _
    rw [← realQ_unit,extendQ_apply,βReal_cast]
    rfl
  rw [← hb,realSpace_ker]
  ext x
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  exact ⟨fun hx => (h x 0).symm.trans (congrFun hx 0),fun hx => funext fun i => (h x i).trans hx⟩

theorem mem_ker_real (z : Vec d) :
    z ∈ realSpace (A.ker χ) ↔ z ∈ realSpace N ∧ A.βReal χ z = 0 := by
  rw [ker,realSpace_inf,A.real_ker]
  rfl

#print axioms βReal_cast
#print axioms ker_dim
#print axioms mem_ker_real
end Frame
end Cyclic.Orders.Nil
end
