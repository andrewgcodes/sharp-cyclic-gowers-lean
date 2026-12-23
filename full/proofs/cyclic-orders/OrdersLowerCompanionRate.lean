import OrdersLowerCompanionMass

/-! Explicit scales. First choose enough variables to make K arbitrarily
large. Only then choose the grid side. The logarithmic exponent and the
constant in the lower bound are independent of the subset exponent C. -/
noncomputable section
namespace Cyclic.Orders.Companion
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {t m n K S M M' : ℕ} {C : ℝ}

lemma largeK_ge_two (k n : ℕ) : 2 ≤ largeK k n := by
  have h : 1 ≤ (2*n+1)*2^k := by exact Nat.mul_pos (by omega) (by positivity)
  exact (pow_one (2:ℕ)).symm.le.trans (Nat.pow_le_pow_right (by decide) h)

lemma largeK_gt (ht : 0 < t) (m : ℕ) : m < largeK (t+1) (t*m) := by
  have he : m ≤ t*m := Nat.le_mul_of_pos_left m ht
  have h : 2*(t*m)+1 ≤ (2*(t*m)+1)*2^(t+1) := Nat.le_mul_of_pos_right _ (by positivity)
  unfold largeK
  exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))

lemma target_le (ht : 0 < t) (hm : 0 < m) :
    rankTarget (t+1) (largeK (t+1) (t*m)) ≤ ((m^t:ℕ):ℝ) := by
  let k := t+1
  let n := t*m
  have hn : 1 ≤ n := Nat.mul_pos ht hm
  have h₁ : (2*n+1)*2^k+1 ≤ (2^(k+3)*k)*m := by
    have hk : 1 ≤ 2^k := Nat.one_le_pow k _ (by decide)
    have hnm : n ≤ k*m := Nat.mul_le_mul_right _ (Nat.le_succ _)
    have ha : 2*n+1+1 ≤ 8*(k*m) := by omega
    calc
      _ ≤ (2*n+1+1)*2^k := by rw [Nat.succ_mul (2*n+1)]; omega
      _ ≤ 8*(k*m)*2^k := Nat.mul_le_mul_right _ ha
      _ = _ := by rw [pow_add]; ring
  have hl : Real.logb 2 (2*(largeK k n:ℝ)) = (((2*n+1)*2^k+1:ℕ):ℝ) := by
    rw [largeK,Nat.cast_pow,Nat.cast_ofNat,← pow_succ',Real.logb_pow,
      Real.logb_self_eq_one (by norm_num),mul_one]
  rw [rankTarget,Nat.add_sub_cancel,← mul_pow,Nat.cast_pow]
  change (((2:ℝ)^(k+3)*k)⁻¹ * Real.logb 2 (2*(largeK k n:ℝ)))^t ≤ _
  rw [hl]
  apply pow_le_pow_left₀ (by positivity)
  rw [inv_mul_le_iff₀ (by unfold k; positivity : 0 < (2:ℝ)^(k+3)*k)]
  exact_mod_cast h₁

theorem choose_side (t K : ℕ) (C : ℝ) :
    ∃ S : ℕ, 0 < S ∧ (t:ℝ) * (K:ℝ)^C < S := by
  obtain ⟨S,hS⟩ := exists_nat_gt ((t:ℝ)*(K:ℝ)^C)
  exact ⟨S,Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hS),hS⟩

lemma sideLimit_mono (hC : 1 ≤ C) (hK : 0 < K) (hM : 0 < M) (h : M ≤ M') :
    sideLimit C M K ≤ sideLimit C M' K := by
  have hk : 1 ≤ (K:ℝ) := by exact_mod_cast hK
  have hm : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have h₁ : 1 ≤ 2*(M:ℝ)*K :=
    one_le_mul_of_one_le_of_one_le (by linarith) hk
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (Real.rpow_le_rpow (Real.logb_nonneg (by norm_num) h₁)
      (Real.logb_le_logb_of_le (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr h) (by norm_num)) (by positivity))) (by linarith))

theorem popular_card {H : Type} [Fintype H] (T : Finset H) (hn : 0 < n)
    (hS : 0 < S) (hK : 0 < K) (hbig : (t:ℝ)*(K:ℝ)^C < S)
    (hH : (4*S)^n ≤ Fintype.card H) (hT : Popular C K T) :
    t * S^(n-1) < T.card := by
  have he : S^n ≤ Fintype.card H := (Nat.pow_le_pow_left (by omega) _).trans hH
  have hpow : ((t*S^(n-1):ℕ):ℝ) < (K:ℝ)^(-C) * Fintype.card H := by
    rw [Real.rpow_neg (by positivity),lt_inv_mul_iff₀ (by positivity : 0 < (K:ℝ)^C),
      Nat.cast_mul,Nat.cast_pow]
    calc
      _ = (t:ℝ)*(K:ℝ)^C*S^(n-1) := by ring
      _ < (S:ℝ)*S^(n-1) := mul_lt_mul_of_pos_right hbig (by positivity)
      _ = (S:ℝ)^n := by rw [← pow_succ',Nat.sub_add_cancel hn]
      _ ≤ _ := by exact_mod_cast he
  exact Nat.cast_lt.mp (hpow.trans_le hT)

#print axioms target_le
#print axioms sideLimit_mono
#print axioms popular_card
end Cyclic.Orders.Companion
end
