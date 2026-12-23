import OrdersPartnersFlagPairing

noncomputable section
namespace Cyclic.Orders.Flag.Digits
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


open Gowers
open Sharp (Z Grid eps)
open NearFour (Regular defect)
open scoped Pointwise
variable {p m M B n : ℕ} {ι : Type} [Fintype ι]

variable [NeZero p] [NeZero M] {u : ZMod p → Z m} {D : Finset (Z m)}
    {v : ZMod p → ι → Z m} {a : ZMod p → ι → ℝ} {w : ZMod p → ℝ} {Q : Finset (ZMod p)}

theorem energy (hu : Regular n u) (hw : ∀ t, 0 ≤ w t) (hm : (𝔼 t, w t) = 1)
    (hq : ∀ ξ, multiplier w ξ ≠ 0 → ξ ∈ Q)
    (hD : D.card ≤ 2^n) (hv : ∀ x i j, (v x i j).natAbs ≤ B) (hM : 4*B < M)
    (ha : ∀ x i, 0 ≤ a x i) (ℓ : Z m →+ ℝ) :
    ((𝔼 t, if u t ∈ D then w t else 0) * (𝔼 x, hit a v u x)^2)^2 ≤
      (𝔼 θ : Grid M m, ∑ ξ ∈ Q, ‖hat (transform a v ℓ θ) ξ‖^4) * (2:ℝ)^(3*n) := by
  let F := fun z : ZMod p × Grid M m => smooth w (transform a v ℓ z.2) z.1
  let G := fun z : ZMod p × Grid M m => probe ℓ (shifts u D B z.1) z.2
  have hl : (𝔼 h, count w D u (hit a v u) h) ≤ ‖𝔼 z, F z * conj (G z)‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    rw [Gowers.expect_prod,Complex.re_expect]
    exact expect_le_expect (fun h _ => pair_bound hv ha hw hM D u ℓ h)
  rw [count_mean] at hl
  have hs : 0 ≤ (𝔼 t, if u t ∈ D then w t else 0) :=
    le_expect univ_nonempty fun _ _ => by split <;> first | exact le_rfl | exact hw _
  apply (pow_le_pow_left₀ (mul_nonneg hs (sq_nonneg _)) hl 2).trans
  refine (Gowers.complex_CS F G).trans ?_
  have hf : (𝔼 z, ‖F z‖^2) ≤ 𝔼 θ : Grid M m, ∑ ξ ∈ Q, ‖hat (transform a v ℓ θ) ξ‖^4 := by
    rw [← univ_product_univ,expect_product,expect_comm]
    exact expect_le_expect fun θ _ => smooth_le hw hm hq (transform a v ℓ θ)
  have hg : (𝔼 z, ‖G z‖^2) ≤ (2:ℝ)^(3*n) := by
    rw [← univ_product_univ,expect_product]
    apply expect_le univ_nonempty
    intro h _
    dsimp only [G]
    rw [probe_norm ℓ hM (shift_bound _ _ _ _)]
    exact_mod_cast shift_card hu hD B h
  exact mul_le_mul hf hg (le_expect univ_nonempty (fun z _ => sq_nonneg ‖G z‖))
    ((le_expect univ_nonempty (fun z _ => sq_nonneg ‖F z‖)).trans hf)

lemma threshold {s t b : ℝ} (hs : eps n ≤ s) (ht : eps n ≤ t)
    (h : (s*t^2)^2 ≤ b*(2:ℝ)^(3*n)) : eps (9*n) ≤ b := by
  have hp : 0 < eps n := by unfold eps; positivity
  have h₁ : (eps n * (eps n)^2)^2 ≤ b*(2:ℝ)^(3*n) :=
    (pow_le_pow_left₀ (by positivity) (mul_le_mul hs
      (pow_le_pow_left₀ hp.le ht 2) (sq_nonneg _) (hp.le.trans hs)) 2).trans h
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^(3*n))
  refine le_trans (le_of_eq ?_) h₁
  unfold eps
  rw [Nat.mul_comm 9,Nat.mul_comm 3,pow_mul,pow_mul]
  field_simp

#print axioms energy
#print axioms threshold

end Cyclic.Orders.Flag.Digits
end
