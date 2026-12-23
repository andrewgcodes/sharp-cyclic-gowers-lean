import OrdersPromoteFlagSeries
import OrdersPeel

/-! Uniform truncation and the bit estimates used to absorb its tail. -/
noncomputable section
namespace Cyclic.Orders.Flag.Fraction
open Finset NearFour.Exact Gowers
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p m n : ℕ} [NeZero p]

lemma dyadic {k n b : ℕ} (h : k+n+1 ≤ b) :
    (2:ℝ)^k * eps b ≤ eps n/2 := by
  apply (mul_le_mul_of_nonneg_left (eps_le h) (by positivity : 0 ≤ (2:ℝ)^k)).trans
  rw [eps,eps,pow_add,pow_add]
  field_simp; rfl

lemma main_budget (hm : m ≤ n) (hn : 2 ≤ n) :
    ((16:ℝ)^m)^3 * (16^m * eps (100*n)) ≤ eps n/2 := by
  rw [← mul_assoc,← pow_succ,← pow_mul,show (16:ℝ) = 2^4 by norm_num,← pow_mul]
  exact dyadic (by omega)

lemma tail_budget (hm : m ≤ n) (hn : 2 ≤ n) :
    ((16:ℝ)^m)^3 * (m*(16*eps (50*n)*16^m)) ≤ eps n/2 := by
  have ht : (m:ℝ) ≤ 2^m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  calc
    _ ≤ ((16:ℝ)^m)^3 * (2^m*(16*eps (50*n)*16^m)) := by unfold eps;gcongr
    _ = (2:ℝ)^(17*m+4) * eps (50*n) := by
      have he : (16:ℝ)^m = (2^m)^4 := by rw [← pow_mul,mul_comm,pow_mul];norm_num
      rw [he,show 17*m+4=m*17+4 by ring,pow_add,pow_mul]
      ring
    _ ≤ _ := dyadic (by omega)

theorem truncation (hn : 2 ≤ n) (hm : m ≤ n) (U : Fin m → ZMod p)
    (c lam : NearFour.Vec m) :
    ∃ W : X p m → ℂ, (∑ a, ‖W a‖) ≤ 16^m ∧
      (∀ a, W a ≠ 0 → InBox U (100*n) (-freq U a)) ∧
      ∀ x, (∀ i, |center (U i*x)-c i| ≤ 1/16) →
        ‖factor U lam x - ∑ a, W a * chi (freq U a) x‖ ≤ eps n/2 := by
  obtain ⟨W,hw,ht,he⟩ := series n U c lam
  refine ⟨fun a => if inside n a then W a else 0,?_,?_,?_⟩
  · exact (sum_le_sum (s := univ) fun a _ => by
      by_cases h : inside n a <;> simp [h]).trans hw
  · intro a ha
    exact inside_box _ (by_contra fun h => ha (if_neg h))
  intro x hx
  rw [← he x hx,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans (ht.trans ?_))
  · intro a _
    by_cases h : inside n a <;> simp [h]
  have hu : 1 ≤ ((16:ℝ)^m)^3 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  exact (le_mul_of_one_le_left (by unfold eps;positivity) hu).trans (tail_budget hm hn)

#print axioms truncation
#print axioms main_budget
#print axioms tail_budget
end Cyclic.Orders.Flag.Fraction
end
