import GowersShift

/-! Freeze the common offsets only after averaging the two
autocorrelation parameters and the kernel variable. -/
noncomputable section
namespace Cyclic.Orders.Flag.Freeze
open Finset Gowers
open scoped BigOperators
set_option autoImplicit false
variable {A B Ω : Type} [Fintype A] [Fintype B] [Fintype Ω] [Nonempty Ω] {j : ℕ}

lemma weighted (w F : A → ℝ) (hw : ∀ a, 0 ≤ w a) (hm : (𝔼 a, w a) = 1) (hj : 0 < j) :
    |𝔼 a, w a * F a|^j ≤ 𝔼 a, w a * |F a|^j := by
  let u := fun a => w a / Fintype.card A
  have hu : ∑ a, u a ≤ 1 := by
    rw [Fintype.expect_eq_sum_div_card] at hm
    unfold u
    rw [← sum_div,hm]
  have h := weighted_power u (fun a => |F a|) (fun a => div_nonneg (hw a) (by positivity))
    hu (fun a => abs_nonneg _) hj
  have he : |𝔼 a, w a * F a| ≤ 𝔼 a, w a * |F a| := by
    have hv : ‖𝔼 a, w a * F a‖ ≤ 𝔼 a, ‖w a * F a‖ := RCLike.norm_expect_le (K := ℝ)
    simpa only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hw _)] using hv
  refine (pow_le_pow_left₀ (abs_nonneg _) he _).trans ?_
  simpa only [Fintype.expect_eq_sum_div_card,u,div_mul_eq_mul_div,← sum_div] using h

lemma uniform [Nonempty B] (F : B → ℝ) (hj : 0 < j) :
    |𝔼 a, F a|^j ≤ 𝔼 a, |F a|^j := by
  simpa only [one_mul] using weighted (fun _ => 1) F (fun _ => zero_le_one)
    (Fintype.expect_const _) hj

theorem common [Nonempty B] (w : A → ℝ) (F : A → B → B → ℝ) (G : Ω → A → B → B → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hm : (𝔼 a, w a) = 1) (hj : 0 < j)
    (h : ∀ t a b, |F t a b|^j ≤ 𝔼 i, G i t a b) :
    ∃ i, |𝔼 t, w t * 𝔼 a, 𝔼 b, F t a b|^j ≤ 𝔼 t, w t * 𝔼 a, 𝔼 b, G i t a b := by
  have hb (t a) : |𝔼 b, F t a b|^j ≤ 𝔼 i, 𝔼 b, G i t a b := by
    rw [expect_comm (f := fun i b => G i t a b)]
    exact (uniform _ hj).trans (expect_le_expect fun b _ => h t a b)
  have ha (t) : |𝔼 a, 𝔼 b, F t a b|^j ≤ 𝔼 i, 𝔼 a, 𝔼 b, G i t a b := by
    conv_rhs => rw [expect_comm]
    exact (uniform _ hj).trans (expect_le_expect fun a _ => hb t a)
  have ht := (weighted w (fun t => 𝔼 a, 𝔼 b, F t a b) hw hm hj).trans
    (expect_le_expect fun t _ => mul_le_mul_of_nonneg_left (ha t) (hw t))
  simp only [mul_expect] at ht
  rw [expect_comm (f := fun t i => 𝔼 a, 𝔼 b, w t * G i t a b)] at ht
  obtain ⟨i,_,hi⟩ := exists_le_of_le_expect univ_nonempty ht
  exact ⟨i,by simpa only [mul_expect] using hi⟩

#print axioms common
end Cyclic.Orders.Flag.Freeze
end
