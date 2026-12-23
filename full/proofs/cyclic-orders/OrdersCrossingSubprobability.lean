import OrdersApexExactFourWeyl

/-! Cauchy for phase-space weights of total
mass at most one. Keep the last square unexpanded so the
auxiliary variable can still be averaged before taking
absolute values. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open NearFour.Exact.Weyl (exchange expand_weighted form gram_square orient orient_norm orient_mul)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {T X : Type} [Fintype T] [Fintype X]
  {w : T → ℝ} {a : T → ℂ} (K : T → T → ℂ)


lemma subprob_cs (hw : ∀ i, 0 ≤ w i) (hm : (𝔼 i, w i) ≤ 1) (ha : ∀ i, ‖a i‖ ≤ w i)
    (F : T → ℂ) :
    ‖𝔼 i, F i * conj (a i)‖^2 ≤ 𝔼 i, w i * ‖F i‖^2 := by
  let u := fun i => Real.sqrt (w i)
  let v := fun i => Real.sqrt (w i) * ‖F i‖
  have h₁ : ‖𝔼 i, F i * conj (a i)‖ ≤ 𝔼 i, u i * v i := by
    refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le_expect ?_)
    intro i _
    rw [norm_mul,Complex.norm_conj,mul_comm]
    unfold u v
    rw [← mul_assoc,← sq,Real.sq_sqrt (hw i)]
    exact mul_le_mul_of_nonneg_right (ha i) (norm_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans
    ((expect_mul_sq_le_sq_mul_sq univ u v).trans ?_)
  simp only [u,v,mul_pow,fun i => Real.sq_sqrt (hw i)]
  exact mul_le_of_le_one_left (expect_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)) hm

lemma form_cs (hw : ∀ i, 0 ≤ w i) (hm : (𝔼 i, w i) ≤ 1)
    (ha : ∀ i, ‖a i‖ ≤ w i) : ‖form a K‖^2 ≤ 𝔼 v, w v * ‖𝔼 i, a i * K i v‖^2 := by
  have heq : form a K = 𝔼 j, (𝔼 i, a i * K i j) * conj (a j) := by
    rw [form,expect_comm]
    apply expect_congr rfl
    intro j _
    rw [expect_mul]
    apply expect_congr rfl
    intro i _
    ring
  rw [heq]
  exact subprob_cs hw hm ha _

#print axioms subprob_cs
#print axioms form_cs

end Cyclic.Orders.Joint.Crossing
end
