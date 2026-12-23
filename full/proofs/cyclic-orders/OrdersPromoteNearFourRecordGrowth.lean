import OrdersPromoteNearFourRecordScale
import OrdersPromoteNearFourRecordTrim

/-! Entropy growth on the two scales used by translation and packing. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Metric.Record
open Balls
set_option autoImplicit false
variable {A n m u j : ℕ}

def bits (u : ℕ) : ℕ := (2^u)^3
def margin (u : ℕ) : ℝ := (bits u : ℝ)/4

lemma margin_pos (u : ℕ) : 0 < margin u := by unfold margin bits; positivity

lemma exp_margin (u : ℕ) : Real.exp (2 * margin u) ≤ (2:ℝ)^bits u :=
  exp_dyadic (by unfold margin; linarith)

lemma margin_eq (u : ℕ) : margin u = ((2:ℝ)^u)^3/4 := by simp [margin,bits]

lemma growth (hL : 1 ≤ A*n) (hx : mulBase A*n ≤ (2^u)^2) (hm : m ≤ 16*u)
    {a : ℝ} (ha : a ≤ ((A*n:ℕ):ℝ)) :
    (51/50)^m * (200*a) < margin u := by
  have h₀ : (51/50:ℝ)^m ≤ 2^u := by
    refine (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 51/50) hm).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  have hl : 800*(A*n) < (2^u)^2 := by
    refine lt_of_lt_of_le ?_ hx
    rw [mulBase,Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by norm_num) hL
  have h₁ : 800*(((A*n:ℕ):ℝ)) < ((2:ℝ)^u)^2 := by exact_mod_cast hl
  rw [margin_eq]
  calc
    _ ≤ (51/50:ℝ)^m * (200*((A*n:ℕ):ℝ)) := by gcongr
    _ ≤ 2^u * (200*((A*n:ℕ):ℝ)) := mul_le_mul_of_nonneg_right h₀ (by positivity)
    _ < _ := by linarith only [mul_lt_mul_of_pos_left h₁ (by positivity : 0 < (2:ℝ)^u)]

lemma period_margin (hL : 1 ≤ A*n) (hx : mulBase A*n ≤ (2^u)^2)
    (hj : j+1 = 8*u) :
    margin u ≤ 2^j * (1/4000000:ℝ)^2/2 := by
  have hx' : 10^20 ≤ (2^u:ℕ)^2 := by
    rw [mulBase,Nat.mul_assoc] at hx
    exact (Nat.le_mul_of_pos_right _ hL).trans hx
  have ht : (10:ℝ)^20 ≤ ((2:ℝ)^u)^5 := by
    have h₂ : (10:ℝ)^20 ≤ ((2:ℝ)^u)^2 := by exact_mod_cast hx'
    exact h₂.trans (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by decide))
  have he : (2:ℝ)^j * 2 = ((2:ℝ)^u)^8 := by
    rw [← pow_succ,hj,Nat.mul_comm,pow_mul]
  rw [margin_eq]
  have hm := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ ((2:ℝ)^u)^3)
  linarith only [hm,he,pow_nonneg (by positivity : 0 ≤ (2:ℝ)^u) 3]

lemma value_margin {I H V α : Type} [Fintype I] [AddCommGroup H] [Fintype H]
    [AddCommGroup V] [Fintype α] {B : Balls V} {π : V →+ H}
    {X : I → V} {φ : I × I → α} {μ ν : Law I}
    (hπ : B.reads π) (hi : Function.Injective (π ∘ X)) (hφ : B.precise X φ 1)
    (h : ideal μ ν φ) (hL : 1 ≤ A*n) (hd : loss₀ μ ν φ ≤ ((A*n:ℕ):ℝ))
    (hx : mulBase A*n ≤ (2^u)^2) (hm : m ≤ 16*u) :
    B.value μ X m (expansion^m) < μ.H + margin u := by
  exact lt_of_le_of_lt (B.slow_record μ ν X φ π hπ hi hφ h m)
    (add_lt_add_right (growth hL hx hm hd) _)

#print axioms period_margin
#print axioms value_margin
end Cyclic.Orders.NearFour.Metric.Record
end
