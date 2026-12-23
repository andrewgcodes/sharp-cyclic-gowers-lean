import OrdersCoefficientsNearFourFourier

/-! Collision lower bound in horizontal Fourier energy. Differences
of two extensions ensure a nonnegative term even at points whose
component outside the image of the error space changes. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Metric
open Finset
open Sharp (eps)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {I G Y Z : Type} [Fintype I] [AddCommGroup G] [Fintype Y] [Fintype Z]
  {p : ℕ} [NeZero p] {J : ℕ}

lemma overlap (μ : Law I) (R T : I → Prop) (hr : 3/4 ≤ μ.probability R)
    (ht : 1/2 ≤ μ.probability T) : 1/4 ≤ μ.probability (fun i => R i ∧ T i) := by
  have h : μ.probability R + μ.probability T ≤
      μ.probability (fun i => R i ∧ T i) + 1 := by
    rw [Law.probability,Law.probability,Law.probability,← Law.avg_add]
    have hsum := μ.avg_add (fun i => @ite ℝ (R i ∧ T i) (Classical.propDecidable _) 1 0) (fun _ => 1)
    rw [Law.avg_const] at hsum
    rw [← hsum]
    apply μ.avg_mono
    intro i _
    by_cases h : R i <;> by_cases h' : T i <;> norm_num [h,h']
  linarith only [hr,ht,h]

lemma mass_collision (μ : Law I) (D : I → Prop) (f : I → Z)
    (hd : 1/4 ≤ μ.probability D) :
    (1:ℝ)/16 ≤ (Fintype.card Z:ℝ) *
      ∑ i, ∑ j, if f i = f j then mass μ D i * mass μ D j else 0 := by
  let g := fun z => ∑ i, if f i = z then mass μ D i else 0
  have hs : ∑ z, g z = μ.probability D := by
    unfold g
    rw [sum_comm]
    simp only [sum_ite_eq,mem_univ,if_true,mass_sum]
  have he : (∑ z, (g z)^2) =
      ∑ i, ∑ j, if f i = f j then mass μ D i * mass μ D j else 0 := by
    simp only [g,sq,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true,mul_ite,mul_zero]
    by_cases h : f i = f j
    · rw [if_pos h.symm,if_pos h,mul_comm]
    · rw [if_neg (Ne.symm h),if_neg h]
  have h := Counting.sum_squares g
  rw [hs,he,Counting.size] at h
  exact le_trans (by nlinarith only [hd] : (1:ℝ)/16 ≤ μ.probability D ^ 2) h

variable [Nonempty Y]

def kernel (χ : Y → G →+ UnitAddCircle) (g : G) :=
  𝔼 a, 𝔼 b, (turn ((χ a-χ b) g)).re

lemma kernel_high (χ : Y → G →+ UnitAddCircle) (g : G)
    (h : ∀ a b, ‖turn ((χ a-χ b) g)-1‖ ≤ 1/1000) : 1/2 ≤ kernel χ g := by
  have ht (a b : Y) : 1/2 ≤ (turn ((χ a-χ b) g)).re := by
    have ha := (Complex.abs_re_le_norm _).trans (h a b)
    rw [Complex.sub_re,Complex.one_re] at ha
    linarith only [(abs_le.mp ha).1]
  unfold kernel
  apply le_trans (Fintype.expect_const (ι := Y) (1/(2:ℝ))).ge
  apply expect_le_expect
  intro a _
  exact (Fintype.expect_const (ι := Y) _).ge.trans (expect_le_expect fun b _ => ht a b)

lemma energy_mean (μ : Law I) (X : I → ZMod p × G) (R : I → Prop)
    (χ : Y → G →+ UnitAddCircle) :
    (𝔼 a, 𝔼 b, energy μ X R (χ a-χ b)) =
    p * ∑ i, ∑ j, if (X i).1 = (X j).1 then
      mass μ R i * mass μ R j * kernel χ ((X i).2-(X j).2) else 0 := by
  simp only [energy_eq,← mul_expect,expect_sum_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases he : (X i).1 = (X j).1
  · simp only [he,if_true,← mul_expect,kernel]
  · simp only [he,if_false,Fintype.expect_const]

theorem energy_lower (μ : Law I) (X : I → ZMod p × G) (R T : I → Prop)
    (χ : Y → G →+ UnitAddCircle) (f : I → Z)
    (hr : 3/4 ≤ μ.probability R) (ht : 1/2 ≤ μ.probability T)
    (hc : Fintype.card Z ≤ Fintype.card (ZMod p)*2^J)
    (hf : ∀ i j, T i → T j → f i = f j → (X i).1 = (X j).1 ∧
      ∀ a b, ‖turn ((χ a-χ b) ((X i).2-(X j).2))-1‖ ≤ 1/1000) :
    eps (J+5) ≤ 𝔼 a, 𝔼 b, energy μ X R (χ a-χ b) := by
  let D := fun i => R i ∧ T i
  let M := ∑ i, ∑ j, if f i = f j then mass μ D i * mass μ D j else 0
  have hb : 0 ≤ M := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
    split
    · exact mul_nonneg (mass_nn _ _ _) (mass_nn _ _ _)
    · exact le_rfl
  have hc' : (Fintype.card Z:ℝ) ≤ (p:ℝ)*2^J := by rw [ZMod.card] at hc; exact_mod_cast hc
  have hh := (mass_collision μ D f (overlap μ R T hr ht)).trans
    (mul_le_mul_of_nonneg_right hc' hb)
  have hM : eps (J+5) ≤ (p:ℝ)*((1/2)*M) := by
    rw [eps,div_le_iff₀ (by positivity),pow_add]
    linarith only [hh]
  rw [energy_mean]
  apply hM.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold M
  simp only [mul_sum]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  have hn : 0 ≤ (if (X i).1 = (X j).1 then
      mass μ R i * mass μ R j * kernel χ ((X i).2-(X j).2) else 0) := by
    split
    · exact mul_nonneg (mul_nonneg (mass_nn _ _ _) (mass_nn _ _ _)) (positive_kernel _ _)
    · exact le_rfl
  by_cases hij : f i = f j
  · by_cases hi : D i
    · by_cases hj : D j
      · obtain ⟨he,hχ⟩ := hf i j hi.2 hj.2 hij
        rw [if_pos hij,if_pos he,mul_comm (1/2:ℝ)]
        have hmi : mass μ D i = mass μ R i := (if_pos hi).trans (if_pos hi.1).symm
        have hmj : mass μ D j = mass μ R j := (if_pos hj).trans (if_pos hj.1).symm
        rw [hmi,hmj]
        exact mul_le_mul_of_nonneg_left (kernel_high χ _ hχ)
          (mul_nonneg (mass_nn _ _ _) (mass_nn _ _ _))
      · rw [if_pos hij,show mass μ D j = 0 from if_neg hj,mul_zero,mul_zero]
        exact hn
    · rw [if_pos hij,show mass μ D i = 0 from if_neg hi,zero_mul,mul_zero]
      exact hn
  · rw [if_neg hij,mul_zero]
    exact hn

#print axioms energy_lower
end Cyclic.Orders.NearFour.Metric
end
