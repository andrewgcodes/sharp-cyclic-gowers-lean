import OrdersShortDecorrelation
import Mathlib.Algebra.QuadraticDiscriminant

/-! Full absolute covariance estimate. Testing the variance bound at
all real multiples of the first probe yields a nonpositive discriminant.
This also handles vanishing variance in either slot. -/
noncomputable section
namespace Cyclic.Orders
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {Ω H : Type} [Fintype Ω] [Fintype H] {m : ℕ} {α : ℝ}
    {ν : Law Ω} {X : Fin m → Ω → H}

lemma Scalar.average_quad (ν : Law Ω) (f g : Ω → ℝ) (t : ℝ) :
    ν.avg (fun x => (t*f x + g x)^2) =
      t^2 * ν.avg (fun x => f x^2) + 2*t * ν.avg (fun x => f x * g x) +
        ν.avg (fun x => g x^2) := by
  rw [← Law.avg_smul,← Law.avg_smul,← Law.avg_add,← Law.avg_add]
  exact ν.avg_congr fun x _ => by ring

lemma Scalar.covariance_of_quad {β a b c : ℝ} (hβ : 0 ≤ β) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, t^2 * a + 2*t*c + b ≤ (1+β)*(t^2*a+b)) :
    |c| ≤ β * Real.sqrt a * Real.sqrt b := by
  have hd : discrim (β*a) (-2*c) (β*b) ≤ 0 := by
    apply discrim_le_zero
    intro t
    linarith only [h t]
  unfold discrim at hd
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hb]
  linarith only [hd]

theorem Contract.covariance (h : Contract ν X α) (ha : 1/2 < α) (hb : α < 1)
    {i j : Fin m} (hij : i ≠ j) (f g : H → ℝ)
    (hf : ν.avg (fun ω => f (X i ω)) = 0) (hg : ν.avg (fun ω => g (X j ω)) = 0) :
    |ν.avg (fun ω => f (X i ω)*g (X j ω))| ≤
      (α⁻¹-1) * Real.sqrt (ν.avg (fun ω => f (X i ω)^2)) *
        Real.sqrt (ν.avg (fun ω => g (X j ω)^2)) := by
  have hp : 0 < α := by linarith
  have hβ : 0 ≤ α⁻¹-1 := by
    rw [sub_nonneg,← one_div,le_div_iff₀ hp,one_mul]
    exact hb.le
  apply Scalar.covariance_of_quad hβ (ν.le_avg fun _ _ => sq_nonneg _)
    (ν.le_avg fun _ _ => sq_nonneg _)
  intro t
  have htf : ν.avg (fun ω => t * f (X i ω)) = 0 := by rw [Law.avg_smul,hf,mul_zero]
  have ht := Scalar.variance_sum h hp hij (fun x => t*f x) g htf hg
  rw [Scalar.average_quad ν (fun ω => f (X i ω)) (fun ω => g (X j ω)) t] at ht
  simp only [mul_pow,Law.avg_smul] at ht
  rw [add_sub_cancel]
  exact ht

#print axioms Contract.covariance
end Cyclic.Orders
end
