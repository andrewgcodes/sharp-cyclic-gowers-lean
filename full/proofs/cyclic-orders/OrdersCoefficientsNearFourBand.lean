import OrdersCoefficientsNearFourLower
import GowersOrthogonality

/-! Select a dense set of vertical frequencies. The horizontal
frequency is existentially quantified before counting vertical labels. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Metric
open Finset Balls
open Sharp (eps)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {I G Y Z : Type} [Fintype I] [AddCommGroup G] [Fintype Y] [Nonempty Y] [Fintype Z]
  {p : ℕ} [NeZero p] {J j l b : ℕ}

lemma good_mass (μ : Law I) (R : I → Prop) (n : ℕ) :
    (powerLaw μ n).probability (Walk.good R n) = μ.probability R :=
  Walk.probability μ R n

def loud (μ : Law I) (X : I → ZMod p × G) (j : ℕ) (χ : G →+ UnitAddCircle) : Prop :=
  ∃ a : ZMod p, 1/2 ≤ ‖Walk.whole μ X (joint a χ) j‖

lemma energy_upper (μ : Law I) (X : I → ZMod p × G) (R : I → Prop) (χ : G →+ UnitAddCircle)
    (hX : Function.Injective (Prod.fst ∘ X))
    (hμ : ∀ i, R i → μ.mass i ≤ (2:ℝ)^b/p) (hJ : J+b+10 ≤ 2^l) :
    energy (powerLaw μ (j+l)) (walk X (j+l)) (Walk.good R (j+l)) χ ≤
      (if loud μ X j χ then (2:ℝ)^b else 0) + eps (J+6) := by
  have hb := energy_bound μ X R χ hX (by positivity) hμ
  split
  next =>
    apply le_trans _ (le_add_of_le_of_nonneg hb (eps_pos _).le)
    exact sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _)
      (Walk.bound μ X R (joint a χ) (j+l)) _
  next hn =>
    rw [zero_add]
    have hle : eps (2^l-1) * (2:ℝ)^b ≤ eps (J+6) := by
      apply (mul_le_mul_of_nonneg_right
        (eps_le (by omega : J+6+b ≤ 2^l-1)) (by positivity : 0 ≤ (2:ℝ)^b)).trans_eq
      rw [eps,eps,pow_add]
      field_simp
    apply le_trans _ ((mul_le_mul_of_nonneg_left hb (eps_pos (2^l-1)).le).trans hle)
    rw [energy,energy,mul_sum]
    apply sum_le_sum
    intro a _
    have h := Walk.small μ X R (joint a χ) j l
      (le_of_not_ge fun h => hn ⟨a,h⟩)
    rw [sq,sq,mul_comm (eps _),mul_assoc]
    exact (mul_le_mul (Walk.bound μ X R (joint a χ) (j+l)) h (norm_nonneg _)
      (norm_nonneg _)).trans_eq (by ring)

lemma freeze_band (F : Y → Y → ℝ) (P : Y → Y → Prop)
    (hl : eps (J+5) ≤ 𝔼 a, 𝔼 c, F a c)
    (hu : ∀ a c, F a c ≤ (if P a c then (2:ℝ)^b else 0) + eps (J+6)) :
    ∃ c, eps (J+6+b) ≤ Cube.pr (fun a => P a c) := by
  rw [expect_comm] at hl
  obtain ⟨c,_,hc⟩ := exists_max_image univ (fun c => 𝔼 a, F a c) univ_nonempty
  have h₀ := hl.trans (expect_le univ_nonempty fun x hx => hc x hx)
  have he := h₀.trans (expect_le_expect (fun a _ => hu a c))
  have hf (a) : (if P a c then (2:ℝ)^b else 0) =
      (if P a c then (1:ℝ) else 0) * (2:ℝ)^b := by split <;> simp
  simp only [hf,expect_add_distrib,Fintype.expect_const,← expect_mul] at he
  have hh : eps (J+5) = eps (J+6)+eps (J+6) := by
    rw [show J+6 = (J+5)+1 by omega,eps,eps,pow_succ]
    ring
  rw [hh] at he
  refine ⟨c,?_⟩
  rw [Gowers.pr_expect,eps, pow_add (2:ℝ) (J+6),div_mul_eq_div_div,
    div_le_iff₀ (by positivity)]
  exact le_of_add_le_add_right he

theorem spectral_band (μ : Law I) (X : I → ZMod p × G) (R : I → Prop)
    (χ : Y → G →+ UnitAddCircle) (T : Tree I (j+l) → Prop) (f : Tree I (j+l) → Z)
    (hX : Function.Injective (Prod.fst ∘ X))
    (hr : 3/4 ≤ μ.probability R) (hμ : ∀ i, R i → μ.mass i ≤ (2:ℝ)^b/p)
    (hJ : J+b+10 ≤ 2^l)
    (ht : 1/2 ≤ (powerLaw μ (j+l)).probability T)
    (hc : Fintype.card Z ≤ Fintype.card (ZMod p)*2^J)
    (hf : ∀ i j', T i → T j' → f i = f j' →
      (walk X (j+l) i).1 = (walk X (j+l) j').1 ∧
      ∀ a b, ‖turn ((χ a-χ b) ((walk X (j+l) i).2-(walk X (j+l) j').2))-1‖ ≤ 1/1000) :
    ∃ c, eps (J+6+b) ≤ Cube.pr (fun a => loud μ X j (χ a-χ c)) := by
  apply freeze_band (fun a c => energy (powerLaw μ (j+l)) (walk X (j+l))
    (Walk.good R (j+l)) (χ a-χ c))
  · exact energy_lower _ _ _ _ χ f (by rw [good_mass]; exact hr) ht hc hf
  · exact fun a c => energy_upper μ X R _ hX hμ hJ

#print axioms spectral_band
end Cyclic.Orders.NearFour.Metric
end
