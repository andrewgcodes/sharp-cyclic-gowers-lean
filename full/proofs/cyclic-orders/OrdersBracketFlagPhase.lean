import OrdersBracketFlagUniform
import OrdersReturnFlagProper

/-! Apply the uniform diagonal inequality to exponential tests. The
base point of the second cube is absorbed into the common shifts. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r l m : ℕ}

namespace Diag

open NearFour (Vec)
lemma phase_cube (V : X p r → Vec m →ₗ[ℝ] ℝ) (u : Vec m)
    (a h : X p r) (b : Fin (copiesDiag r) → ZMod p) (c y : ZMod p) :
    cube (fun _ => translates (line a (fun h => e (-V h u))) b) (fun i => c*h i) y =
      e (-(phase V a (fun j => y+b j) c h u)) := by
  simp only [cube,translates,line,twist_prod]
  rw [prod_comm,phase,LinearMap.sum_apply,Removal.negative_sum]
  refine prod_congr rfl fun j _ => ?_
  rw [LinearMap.sum_apply,Removal.negative_sum]
  refine prod_congr rfl fun w _ => ?_
  rw [Removal.exp_twist,LinearMap.smul_apply,smul_eq_mul]
  simp only [vertex,add_right_comm y _ (b j)]

lemma joint_phase [Fact (Nat.Prime p)] (f : ZMod p → ℂ) (V : X p r → Vec m →ₗ[ℝ] ℝ)
    (u : Vec m) (a : X p r) (b : Fin (copiesDiag r) → ZMod p) :
    joint (fun _ : Fin r => commonSlope r) (base r f)
      (translates (line a (fun h => e (-V h u))) b) =
      𝔼 y, (𝔼 h, avg f h * e (-(phase V a (fun j => y+b j) (commonSlope r) h u))).re := by
  rw [joint,← Complex.re_expect]
  conv_rhs => rw [expect_comm]
  simp only [base_box]
  simp only [box,mul_expect,phase_cube]

end Diag

open Diag

theorem phase_jensen [Fact (Nat.Prime p)] (hr : 2 ≤ r) (hp : r < p) :
    PhaseJensen p r m := by
  obtain ⟨Ω,ii,nn,a,v,h⟩ := uniform (by omega : 0 < r) hp
  refine ⟨Ω × ZMod p,inferInstance,inferInstance,fun z => a z.1,
    fun z j => z.2 + v z.1 j,fun f hf V u => ?_⟩
  apply (h f hf (fun h => e (-V h u))).trans_eq
  conv_rhs => rw [← univ_product_univ,expect_product]
  exact expect_congr rfl fun ω _ => joint_phase f V u (a ω) (v ω)

#print PhaseJensen
#print axioms Diag.phase_cube
#print axioms phase_jensen
end Cyclic.Orders.Flag
end
