import OrdersCrossingWeight

/-! The second use of Cauchy keeps the first
kernel as part of the weight. The eighth-power lower bound
therefore controls a product of two genuine spectral masses. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open NearFour.Exact.Weyl (exchange expand_weighted form gram_square orient orient_norm orient_mul)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {T X : Type} [Fintype T] [Fintype X]
  {w : T → ℝ} {a : T → ℂ} (K : T → T → ℂ)


lemma score_sq [Nonempty X] (hw : ∀ i, 0 ≤ w i) (hm : (𝔼 i, w i) ≤ 1)
    (F : T → X → ℂ) (hf : ∀ i x, ‖F i x‖ ≤ 1) :
    score K w F ^ 2 ≤
      𝔼 i, 𝔼 j, w i*w j*‖gramEntry F i j‖*‖kernelEntry K w i j‖^2 := by
  have h := weighted_square (jointWeight w F) (fun z => ‖kernelEntry K w z.1 z.2‖)
    (fun z => mul_nonneg (mul_nonneg (hw _) (hw _)) (norm_nonneg _))
    (joint_total hw hm F hf) (fun _ => norm_nonneg _)
  rw [← univ_product_univ,expect_product,expect_product] at h
  exact h

theorem eighth {Y : Type} [Fintype Y] [Nonempty Y] [Nonempty X]
    (hw : ∀ i, 0 ≤ w i) (hm : (𝔼 i, w i) ≤ 1)
    (U : T → Y → ℂ) (f : Y → ℂ) (hf : Bdd f)
    (F : T → X → ℂ) (hF : ∀ i x, ‖F i x‖ ≤ 1)
    (he : ∀ i j, gramEntry U i j ^ 2 = K i j * gramEntry F i j) :
    (𝔼 i, w i * ‖𝔼 y, U i y * f y‖^2)^8 ≤
      𝔼 i, 𝔼 j, w i*w j*‖gramEntry F i j‖*‖kernelEntry K w i j‖^2 := by
  have h := fourth K hw hm U f hf F hF he
  rw [show (8:ℕ) = 4*2 by decide,pow_mul]
  exact (pow_le_pow_left₀ (by positivity) h 2).trans (score_sq K hw hm F hF)

#print axioms score_sq
#print axioms eighth

end Cyclic.Orders.Joint.Crossing
end
