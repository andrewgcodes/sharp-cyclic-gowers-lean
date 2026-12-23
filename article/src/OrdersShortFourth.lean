import OrdersShortRecurrence

/-! The sub-Weibull tail controls the fourth moment. Truncation at
integer values of the tail parameter reduces the estimate to an
exponentially convergent numerical series. -/
noncomputable section
namespace Cyclic.Orders.Scalar
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {Ω H : Type} [Fintype Ω] [Fintype H] {m : ℕ} {α : ℝ}
    {ν : Law Ω} {X : Fin m → Ω → H}

def level (B b n : ℕ) : ℝ := (B:ℝ)*(1+(n:ℝ))^b

def cost (B b n : ℕ) : ℝ := level B b (n+1)^4 * Real.exp (-(n:ℝ))

lemma cost_nonneg (B b n : ℕ) : 0 ≤ cost B b n := mul_nonneg (by positivity) (Real.exp_pos _).le

lemma cost_summable (B b : ℕ) : Summable (cost B b) := by
  have hs := Real.summable_pow_mul_exp_neg_nat_mul (b*4) (show (0:ℝ) < 1 by norm_num)
  have hi : Function.Injective (fun n : ℕ => n+2) := fun _ _ h => Nat.add_right_cancel h
  apply ((hs.comp_injective hi).mul_left ((B:ℝ)^4 * Real.exp 2)).congr
  intro n
  simp only [Function.comp_apply,cost,level,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
    neg_mul,one_mul,mul_pow,← pow_mul]
  rw [show 1 + ((n:ℝ)+1) = n+2 by ring,
    show -(n:ℝ) = 2 + -(n+2) by ring,Real.exp_add]
  ring

lemma step_cost (x u v : ℝ) :
    (if |x| ≤ v then x^4 else 0) ≤ (if |x| ≤ u then x^4 else 0) +
      v^4 * (if u < |x| then 1 else 0) := by
  rcases le_or_gt |x| u with h|h
  · rw [if_pos h,if_neg h.not_gt,mul_zero,add_zero]
    split
    · exact le_rfl
    · positivity
  · rw [if_neg h.not_ge,if_pos h,zero_add,mul_one]
    split
    next hv =>
      have hh := pow_le_pow_left₀ (abs_nonneg x) hv 4
      simpa only [Even.pow_abs (show Even 4 by decide)] using hh
    next => positivity

lemma truncated_bound {B b : ℕ} (ν : Law Ω) (Y : Ω → ℝ)
    (h : ∀ n : ℕ, tail ν Y (level B b n) ≤ Real.exp (-(n:ℝ))) (n : ℕ) :
    ν.avg (fun x => if |Y x| ≤ level B b n then Y x^4 else 0) ≤
      (B:ℝ)^4 + ∑ j ∈ range n, cost B b j := by
  induction n with
  | zero =>
    simp only [sum_range_zero,add_zero,level,Nat.cast_zero,one_pow,mul_one]
    apply ν.avg_of_le
    intro x _
    split
    next hx =>
      have hh := pow_le_pow_left₀ (abs_nonneg _) hx 4
      simpa only [Even.pow_abs (show Even 4 by decide)] using hh
    next => positivity
  | succ n ih =>
    let A := fun x => if |Y x| ≤ level B b n then Y x^4 else 0
    let D := fun x => if level B b n < |Y x| then (1:ℝ) else 0
    refine (ν.avg_mono (g := fun x => A x + level B b (n+1)^4 * D x)
      (fun x _ => step_cost _ _ _)).trans ?_
    rw [Law.avg_add,Law.avg_smul,sum_range_succ,← add_assoc]
    exact add_le_add ih (mul_le_mul_of_nonneg_left (h n) (by positivity))

theorem fourth_bound {B b : ℕ} (hB : 1 ≤ B) (hb : 1 ≤ b) (ν : Law Ω) (Y : Ω → ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → tail ν Y ((B:ℝ)*(1+t)^b) ≤ Real.exp (-t)) :
    ν.avg (fun x => Y x^4) ≤ (B:ℝ)^4 + ∑' n, cost B b n := by
  obtain ⟨n,hn⟩ := exists_nat_gt (∑ x, |Y x|)
  have h₁ : (n:ℝ) ≤ level B b n := by
    have hx : (1:ℝ) ≤ 1 + n := by simp
    exact (le_add_of_nonneg_left zero_le_one).trans
      ((le_self_pow₀ hx (by omega : b ≠ 0)).trans (le_mul_of_one_le_left (by positivity)
        (by exact_mod_cast hB : (1:ℝ) ≤ B)))
  have hh (x : Ω) : |Y x| ≤ level B b n :=
    (single_le_sum (f := fun y => |Y y|) (fun _ _ => abs_nonneg _) (mem_univ x)).trans
      (hn.le.trans h₁)
  have ht := truncated_bound (B := B) (b := b) ν Y (fun j => h j (Nat.cast_nonneg _)) n
  simp only [if_pos (hh _)] at ht
  exact ht.trans (add_le_add le_rfl ((cost_summable B b).sum_le_tsum _ fun _ _ => cost_nonneg _ _ _))

#print axioms cost_summable
#print axioms fourth_bound
end Cyclic.Orders.Scalar
end
