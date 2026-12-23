import OrdersLayersFlag
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Identify the finite sum of multilinear forms with the interval
integral, so the formal polynomial is literally the primitive in §5. -/
noncomputable section
namespace Cyclic.Orders.Flag.Primitive
open Finset NearFour intervalIntegral
open scoped BigOperators
set_option autoImplicit false
variable {r m k : ℕ}

lemma moment (j : ℕ) : (∫ t : ℝ in (0:ℝ)..1, (t-1)^j) = coef j := by
  rw [integral_comp_sub_right (fun x : ℝ => x^j) 1,integral_pow]
  rw [sub_self,zero_sub,zero_pow (Nat.succ_ne_zero _),pow_succ,coef]
  ring

lemma along (T : Tensor r m) (z p : Fin r → Vec m) (l : Vec m) (a : ℝ) :
    T (fun i => z i + a • p i) l =
      ∑ I : Word r, a^I.card * T (blend I z p) l := by
  have he : (fun i => z i + a • p i) = (fun i => a • p i) + z := by
    funext i
    rw [Pi.add_apply,add_comm]
  rw [he,T.map_add_univ,LinearMap.sum_apply]
  apply sum_congr rfl
  intro I _
  have hp : I.piecewise (fun i => a • p i) z =
      I.piecewise (fun i => a • blend I z p i) (blend I z p) := by
    funext i
    by_cases hi : i ∈ I <;> simp [Finset.piecewise,blend,hi]
  rw [hp,T.map_piecewise_smul (fun _ => a) (blend I z p) I,prod_const,LinearMap.smul_apply]
  rfl

theorem integralSum_eq (T : Tensor r m) (z p : Fin r → Vec m) (l : Vec m) :
    integralSum T z p l = ∫ s : ℝ in (0:ℝ)..1, T (fun i => z i + (s-1) • p i) l := by
  let f := fun (I : Word r) (s : ℝ) => (s-1)^I.card * T (blend I z p) l
  have hf (I : Word r) : Continuous (f I) := by unfold f; fun_prop
  simp_rw [along]
  rw [integral_finsetSum (f := f) (fun I _ => (hf I).intervalIntegrable _ _)]
  apply sum_congr rfl
  intro I _
  dsimp only [f]
  rw [integral_mul_const,moment]

theorem polynomial_integral (T : Tensor r m) (vis act : Vec k →ₗ[ℝ] Vec m) (x : Vec k) :
    polynomial T vis act (fun _ => x) =
      (r.factorial:ℝ)⁻¹ * ∫ t : ℝ in (0:ℝ)..1,
        T (fun _ => vis x + (t-1) • act x) (act x) := by
  have he : (fun _ : Fin (r+1) => x) = Fin.cons x (fun _ : Fin r => x) := by
    funext j
    cases j using Fin.cases <;> simp
  rw [he,polynomial_apply,integralSum_eq]
  rfl

#print axioms moment
#print axioms polynomial_integral
end Cyclic.Orders.Flag.Primitive
end
