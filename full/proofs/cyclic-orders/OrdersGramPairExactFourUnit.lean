import OrdersGramPairExactFour

/-! The grid test needs only contractions. This gives the precise
unit-modulus scalar formulation of (8) as well. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.GramPair
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

variable {T : Type} [Fintype T]

lemma align (z : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ u*z = (‖z‖:ℂ) := by
  by_cases h : z = 0
  · exact ⟨1,norm_one,by simp [h]⟩
  have h₀ := norm_ne_zero_iff.mpr h
  refine ⟨conj z / (‖z‖:ℂ),?_,?_⟩
  · rw [norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),div_self h₀]
  rw [div_mul_eq_mul_div,mul_comm (conj z),Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow,sq,mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr h₀)]

lemma replace_left (w : T → ℝ) {c : T → ℂ} (hc : ∀ t, ‖c t‖ ≤ 1)
    (d : T → ℂ) (K : T → T → ℂ) :
    ∃ a : T → ℂ, (∀ t, ‖a t‖ = 1) ∧ ‖test w c d K‖ ≤ ‖test w a d K‖ := by
  let Z (t : T) := 𝔼 v, (w t:ℂ) * (w v:ℂ) * d v * K t v
  have he (a : T → ℂ) : test w a d K = 𝔼 t, a t * Z t := by
    unfold test Z
    simp only [mul_expect]
    refine expect_congr rfl fun t _ => expect_congr rfl fun v _ => ?_
    ring
  choose a ha heq using fun t => align (Z t)
  refine ⟨a,ha,?_⟩
  rw [he,he]
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  apply le_trans _ (Complex.re_le_norm _)
  rw [Complex.re_expect]
  refine expect_le_expect fun t _ => ?_
  rw [norm_mul,heq,Complex.ofReal_re]
  exact mul_le_of_le_one_left (norm_nonneg _) (hc t)

lemma flip_test (w : T → ℝ) (c d : T → ℂ) (K : T → T → ℂ) :
    test w c d K = test w d c (fun t v => K v t) := by
  unfold test
  rw [expect_comm]
  refine expect_congr rfl fun t _ => expect_congr rfl fun v _ => ?_
  dsimp only
  ring

theorem weyl_unit {p m r j n L : ℕ} [NeZero p]
    {γ : Fin m → ZMod p} {χ : Fin r → ZMod p} {w f : ZMod p → ℝ}
    {b : ZMod p → Vec m} {guard : ZMod p → ℂ}
    (u : ZMod p) (B : Vec m →ₗ[ℝ] Vec m →ₗ[ℝ] ℝ)
    (hj : 1 ≤ j) (hn : 8*j ≤ n)
    (hw : Kernel (Fin.append γ χ) n L w) (hf : Glue.unit f)
    (hb : Stable ((2:ℝ)^j) b guard) (hc : ∀ h, Congruent γ h (b h))
    (h : eps j ≤ 𝔼 a, ‖guard a‖^2 * Test.bias γ w f (a,u) (fun l => B l (b a))) :
    ∃ c d : ZMod p → ℂ, (∀ t, ‖c t‖ = 1) ∧ (∀ v, ‖d v‖ = 1) ∧
      eps (8*j) ≤ ‖𝔼 t, 𝔼 v, (w t:ℂ) * (w v:ℂ) * c t * d v *
        e (B (Test.vec γ t) (Test.vec γ v) - B (Test.vec γ v) (Test.vec γ t))‖ := by
  obtain ⟨c,d,hs,hd,hk⟩ := weyl u B hj hn hw hf hb hc h
  obtain ⟨a,ha,ha'⟩ := replace_left w hs d (skew γ B)
  rw [flip_test w a] at ha'
  obtain ⟨e',he,he'⟩ := replace_left w hd a (fun t v => skew γ B v t)
  refine ⟨a,e',ha,he,?_⟩
  change eps (8*j) ≤ ‖test w a e' (skew γ B)‖
  rw [flip_test]
  exact hk.trans (ha'.trans he')

#check weyl_unit
#print axioms weyl_unit
end Cyclic.Orders.NearFour.Exact.GramPair
end
