import OrdersGowersExactFourSupport
import OrdersGowersFlagBasic

/-! The fourth powers need not sum to one. The rounding and support
estimates need only the upper bound on their total mass. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers NearFour NearFour.Exact
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p m d n L j : ℕ} [NeZero p] {γ : Fin m → ZMod p} {χ : Fin d → ZMod p}
  {g : ZMod p → ℂ} {w : ZMod p → ℝ}

namespace Weights

def amount (g : ZMod p → ℂ) (P : ZMod p → Prop) :=
  ∑ ξ, if P ξ then ‖hat g ξ‖^4 else 0

def weighted (γ : Fin m → ZMod p) (w g : ZMod p → ℝ) (V : Vec m →ₗ[ℝ] ℝ) :=
  ∑ ξ, g ξ * (Test.tone γ w V ξ).re

lemma amount_eq (g : ZMod p → ℂ) (P : ZMod p → Prop) :
    amount g P = ∑ ξ, ‖hat g ξ‖^4 * (if P ξ then 1 else 0) := by
  simp [amount,mul_ite]

lemma amount_nonneg (P : ZMod p → Prop) : 0 ≤ amount g P := by
  apply sum_nonneg
  intro ξ _
  split <;> positivity

lemma amount_le (hg : Bdd g) (P : ZMod p → Prop) : amount g P ≤ 1 := by
  refine le_trans (sum_le_sum ?_) (fourth_le_one hg)
  intro ξ _
  split
  · exact le_rfl
  positivity

lemma amount_mono {P Q : ZMod p → Prop} (h : ∀ ξ, P ξ → Q ξ) :
    amount g P ≤ amount g Q := by
  refine sum_le_sum fun ξ _ => ?_
  split
  next hp => rw [if_pos (h ξ hp)]
  split <;> positivity

theorem lower (hw : Kernel (Fin.append γ χ) n L w) (hg : Bdd g)
    (hm : m ≤ 2^j) (hn : 2*j+6 ≤ n) (V : Vec m →ₗ[ℝ] ℝ) :
    amount g (Tracks γ χ (2^j) V) - eps j ≤ weighted γ w (fun ξ => ‖hat g ξ‖^4) V := by
  have he := sum_le_sum (s := univ) fun ξ _ =>
    mul_le_mul_of_nonneg_left (Test.tone_lower hw hm hn V ξ)
      (by positivity : 0 ≤ ‖hat g ξ‖^4)
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at he
  rw [amount_eq]
  exact le_trans (sub_le_sub_left (mul_le_of_le_one_left (eps_pos j).le
    (fourth_le_one hg)) _) he

theorem upper (hw : Kernel (Fin.append γ χ) n L w) (hg : Bdd g)
    (hd : m+d ≤ 2^j) (hn : 2*j+6 ≤ n) (V : Vec m →ₗ[ℝ] ℝ) :
    weighted γ w (fun ξ => ‖hat g ξ‖^4) V ≤
      amount g (Tracks γ χ (2^(j+L+1)) V) + eps j := by
  have he := sum_le_sum (s := univ) fun ξ _ =>
    mul_le_mul_of_nonneg_left (Test.tone_upper hw hd hn V ξ)
      (by positivity : 0 ≤ ‖hat g ξ‖^4)
  simp only [mul_add,sum_add_distrib,← sum_mul] at he
  rw [amount_eq]
  exact he.trans (add_le_add le_rfl
    (mul_le_of_le_one_left (eps_pos j).le (fourth_le_one hg)))

#print axioms lower
#print axioms upper
end Weights
end Cyclic.Orders.Flag
end
