import OrdersNearFourBlockDefs
import OrdersGowersNormalizeScale
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Choose the first integral parameter t whose b-th power reaches the
required dyadic bit count. The overshoot costs a constant depending
on b, and the dimension exponent stays exactly e/b. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Parameter
open Sharp (eps)
set_option autoImplicit false
variable {n t b e : ℕ}

lemma round_up (hb : 1 ≤ b) (hn : 2 ≤ n) :
    ∃ t : ℕ, 2 ≤ t ∧ n ≤ t^b ∧ t^b ≤ 2^b*n := by
  have h : ∃ u : ℕ, n ≤ u^b := ⟨n,Nat.le_self_pow (by omega) _⟩
  let t := Nat.find h
  have h₁ : n ≤ t^b := Nat.find_spec h
  have h₂ : 2 ≤ t := by
    by_contra! hsmall
    have hlt : t^b ≤ 1 := (Nat.pow_le_pow_left (show t ≤ 1 by omega) b).trans_eq (one_pow _)
    omega
  have hmin : ¬ n ≤ (t-1)^b := Nat.find_min h (m:=t-1) (by change t-1 < t;omega)
  refine ⟨t,h₂,h₁,?_⟩
  calc
    _ ≤ (2*(t-1))^b := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := by rw [mul_pow];exact Nat.mul_le_mul_left _ (by omega)

lemma power_bound (hb : 1 ≤ b) {E L : ℝ} (he : (e:ℝ)/b ≤ E) (hl : 1 ≤ L)
    (ht : t^b ≤ 2^b*n) (hn : (n:ℝ) ≤ L*12) :
    (t:ℝ)^e ≤ ((2:ℝ)^b*12)^e * L^E := by
  have hl' := zero_le_one.trans hl
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hb₀ : (0:ℝ) < b := by linarith
  let a := (e:ℝ)/b
  have ha : 0 ≤ a := by unfold a;positivity
  have ha' : a ≤ e := div_le_self (by positivity) hb'
  have hc : 1 ≤ (2:ℝ)^b*12 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by norm_num)
  have hm : (t:ℝ)^b ≤ ((2:ℝ)^b*12)*L := by
    refine (show (t:ℝ)^b ≤ (2:ℝ)^b*n by exact_mod_cast ht).trans ?_
    exact (mul_le_mul_of_nonneg_left hn (by positivity)).trans_eq (by ring)
  calc
    _ = ((t:ℝ)^b)^a := by
      rw [← Real.rpow_natCast,← Real.rpow_natCast (t:ℝ) b,
        ← Real.rpow_mul (Nat.cast_nonneg _),show (b:ℝ) * a = e from mul_div_cancel₀ _ hb₀.ne']
    _ ≤ (((2:ℝ)^b*12)*L)^a := Real.rpow_le_rpow (by positivity) hm ha
    _ = ((2:ℝ)^b*12)^a * L^a := Real.mul_rpow (by positivity) hl'
    _ ≤ _ := by
      rw [← Real.rpow_natCast ((2:ℝ)^b*12) e]
      exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hc ha')
        (Real.rpow_le_rpow_of_exponent_le hl he) (by positivity) (by positivity)

def constant (b e C : ℕ) := C*(2^b*12)^e + 12*(C*2^b)

lemma one (b e C : ℕ) (hC : 1 ≤ C) : 1 ≤ constant b e C := by
  unfold constant
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

theorem scale {E : ℝ} (hb : 1 ≤ b) (he : (e:ℝ)/b ≤ E) (C : ℕ)
    {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1) :
    ∃ t : ℕ, 2 ≤ t ∧ eps (t^b) ≤ δ ∧
      ((C*t^e:ℕ):ℝ) ≤ constant b e C * Real.logb 2 (2/δ)^E ∧
      (δ/2)^constant b e C ≤ eps (C*t^b) := by
  obtain ⟨hl,n,hn,hsize,hsmall,hbig⟩ := Control.Period.choose_scale hδ hu
  obtain ⟨t,ht,hlo,hhi⟩ := round_up hb hn
  have hl' := zero_le_one.trans hl
  refine ⟨t,ht,(eps_le hlo).trans (hsmall.trans (div_le_self hδ.le (by norm_num))),?_,?_⟩
  · rw [Nat.cast_mul,Nat.cast_pow]
    refine (mul_le_mul_of_nonneg_left (power_bound hb he hl hhi hsize) (Nat.cast_nonneg C)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.le_add_right (C*(2^b*12)^e) (12*(C*2^b))) (by positivity)
  · apply le_trans _ (eps_le (show C*t^b ≤ C*2^b*n by rw [mul_assoc];gcongr))
    rw [Nat.mul_comm (C*2^b) n,eps_pow]
    refine (pow_le_pow_of_le_one (by positivity : 0 ≤ δ/2) (by linarith)
      (show 12*(C*2^b) ≤ constant b e C from Nat.le_add_left _ _)).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hbig _

theorem exponent {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℕ, 1 ≤ b ∧ ((2*(b+1) : ℕ):ℝ)/b ≤ 2+ε := by
  obtain ⟨b,hb⟩ := exists_nat_gt (2/ε)
  have hb₀ : (0:ℝ) < b := lt_trans (by positivity) hb
  have he := (div_lt_iff₀ hε).mp hb
  refine ⟨b,Nat.cast_pos.mp hb₀,(div_le_iff₀ hb₀).mpr ?_⟩
  push_cast
  nlinarith

#print axioms round_up
#print axioms scale
#print axioms exponent
end Cyclic.Orders.NearFour.Parameter
end
