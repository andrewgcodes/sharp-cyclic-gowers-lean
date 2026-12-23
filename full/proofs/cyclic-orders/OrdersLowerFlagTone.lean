import OrdersGowersExactFourBias

/-! Complex autocorrelations retain the positive mass of every tracked
frequency. Rounding controls the total contribution from the others. -/
noncomputable section
namespace Cyclic.Orders.Flag.Local
open Finset Gowers NearFour NearFour.Exact
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p m d n L j : ℕ} [NeZero p] {γ : Fin m → ZMod p} {χ : Fin d → ZMod p}
  {w : ZMod p → ℝ}

def energy (γ : Fin m → ZMod p) (χ : Fin d → ZMod p) (j : ℕ)
    (g : ZMod p → ℂ) (V : Vec m →ₗ[ℝ] ℝ) : ℝ :=
  ∑ ξ, ‖hat g ξ‖^2 * (if Tracks γ χ (2^j) V ξ then (1:ℝ) else 0)

def bias (γ : Fin m → ZMod p) (w : ZMod p → ℝ) (g : ZMod p → ℂ)
    (V : Vec m →ₗ[ℝ] ℝ) : ℝ :=
  (𝔼 y, (w y:ℂ) * (autocorr g y * e (-V (Test.vec γ y)))).re

lemma energy_nn (γ : Fin m → ZMod p) (χ : Fin d → ZMod p) (j : ℕ)
    (g : ZMod p → ℂ) (V : Vec m →ₗ[ℝ] ℝ) : 0 ≤ energy γ χ j g V := by
  unfold energy
  exact sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (by split <;> norm_num)

lemma energy_single {V : Vec m →ₗ[ℝ] ℝ} (g : ZMod p → ℂ)
    {ξ : ZMod p} (ht : Tracks γ χ (2^n) V ξ) (hn : n ≤ j) :
    ‖hat g ξ‖^2 ≤ energy γ χ j g V := by
  have ht' : Tracks γ χ (2^j) V ξ := by
    intro y l v hl hv
    obtain ⟨i,hi⟩ := ht y l v hl hv
    exact ⟨i,hi.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn)
      (le_trans (norm_nonneg _) (le_max_left _ _)))⟩
  unfold energy
  refine le_trans ?_ (single_le_sum (f := fun a =>
    ‖hat g a‖^2 * (if Tracks γ χ (2^j) V a then (1:ℝ) else 0))
      (fun _ _ => mul_nonneg (sq_nonneg _) (by split <;> norm_num)) (mem_univ ξ))
  rw [if_pos ht',mul_one]

lemma bias_eq (γ : Fin m → ZMod p) (w : ZMod p → ℝ)
    (g : ZMod p → ℂ) (V : Vec m →ₗ[ℝ] ℝ) :
    bias γ w g V = ∑ ξ, ‖hat g ξ‖^2 * (Test.tone γ w V ξ).re := by
  unfold bias Test.tone
  simp only [autocorr_expansion,sum_mul,mul_sum,expect_sum_comm,Complex.re_sum]
  refine sum_congr rfl fun ξ _ => ?_
  rw [← Complex.re_ofReal_mul,mul_expect]
  congr 1
  apply expect_congr rfl
  intro y _
  ring

theorem bias_lower {g : ZMod p → ℂ} (hw : Kernel (Fin.append γ χ) n L w)
    (hg : Bdd g) (hm : m ≤ 2^j) (hn : 2*j+6 ≤ n) (V : Vec m →ₗ[ℝ] ℝ) :
    energy γ χ j g V - eps j ≤ bias γ w g V := by
  have he := sum_le_sum (s := univ) fun ξ _ =>
    mul_le_mul_of_nonneg_left (Test.tone_lower hw hm hn V ξ) (sq_nonneg ‖hat g ξ‖)
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at he
  rw [bias_eq,energy]
  exact le_trans (sub_le_sub_left (mul_le_of_le_one_left (eps_pos j).le
    (spectrum_mass hg)) _) he

#print axioms bias_lower
end Cyclic.Orders.Flag.Local
end
