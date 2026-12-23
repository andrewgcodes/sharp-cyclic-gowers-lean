import GowersGlueDefs

/-! Explicit inverse powers for the bounded number of selections. -/
noncomputable section
open Finset
open scoped BigOperators
namespace Cyclic.Gowers.Glue
set_option autoImplicit false

variable {α β : Type} {τ γ ε J L : ℝ}
variable {p k d m : ℕ} [NeZero p]

variable {K : ℝ} {C n a b : ℕ}

theorem rate_pos (hK : 2 ≤ K) (n : ℕ) : 0 < rate K n := by
  have : 0 < K := by linarith
  unfold rate
  positivity

theorem rate_mono (hK : 2 ≤ K) (hab : a ≤ b) : rate K b ≤ rate K a := by
  have : 1 ≤ K := by linarith
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ this hab)

theorem rate_one (hK : 2 ≤ K) (n : ℕ) : rate K n ≤ 1 := by
  simpa [rate] using rate_mono hK (Nat.zero_le n)

theorem rate_mul (K : ℝ) (a b : ℕ) : rate K (a+b) = rate K a * rate K b := by
  simp only [rate, pow_add, one_div, mul_inv]

theorem rate_pow (K : ℝ) (a b : ℕ) : rate K (a*b) = rate K a ^ b := by
  simp only [rate, pow_mul, one_div, inv_pow]

theorem rate_half (hK : 2 ≤ K) (a : ℕ) : rate K (a+1) ≤ rate K a / 2 := by
  rw [rate_mul, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (by simpa [rate] using one_div_le_one_div_of_le (show (0:ℝ) < 2 by norm_num) hK) (rate_pos hK a).le

theorem graph_rate (hK : 2 ≤ K) (n : ℕ) :
    rate K (graphExp n) ≤ rate K n ^ 2 / 16 := by
  rw [graphExp, rate_mul, mul_comm 2 n, rate_pow, div_eq_mul_one_div]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact one_div_le_one_div_of_le (by norm_num)
    (by convert pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hK 4 using 1; norm_num)

theorem graph_rate' (hK : 2 ≤ K) (n : ℕ) :
    rate K (graphExp n) ≤ rate K n / 4 := by
  apply le_trans (graph_rate hK n)
  nlinarith [rate_pos hK n, rate_one hK n]

theorem sel_le (C n : ℕ) : n ≤ selExp C n := by
  unfold selExp graphExp
  rw [Nat.mul_add]
  omega

theorem exp_order (C : ℕ) :
    1 ≤ middleExp C ∧ middleExp C ≤ lastExp C ∧ lastExp C ≤ pairExp C ∧
    selExp C 1 ≤ middleExp C :=
  ⟨by unfold middleExp; omega, sel_le _ _, sel_le _ _, by unfold middleExp; omega⟩

theorem middle_rate (hK : 2 ≤ K) (C : ℕ) :
    rate K (middleExp C) ≤ (rate K (selExp C 1)/2)^2 := by
  rw [middleExp, mul_comm 2, rate_pow]
  exact pow_le_pow_left₀ (rate_pos hK _).le (rate_half hK _) _

theorem out_rate (hK : 2 ≤ K) (C : ℕ) :
    rate K (outExp C) ≤ (rate K (pairExp C)/2)^2 := by
  rw [outExp, mul_comm 2, rate_pow]
  exact pow_le_pow_left₀ (rate_pos hK _).le (rate_half hK _) _

theorem error_rate (hK : 2 ≤ K) (C : ℕ) :
    rate K (errorExp C) ≤ rate K (pairExp C)/8 := by
  rw [errorExp, rate_mul, div_eq_mul_one_div]
  apply mul_le_mul_of_nonneg_left _ (rate_pos hK _).le
  exact one_div_le_one_div_of_le (by norm_num)
    (by convert pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hK 3 using 1; norm_num)

def regularizer (K : ℝ) (C : ℕ) (J : ℝ) := rate K (errorExp C)^2 / (4*J)

def threshold (K : ℝ) (C : ℕ) := 56 * K ^ (256 * maxGraph C)

structure Setup (p d : ℕ) [NeZero p] (D : DistFn p (d+1) → Prop) (K : ℝ) (C : ℕ)
    (J L : ℝ) : Prop where
  base : 2 ≤ K
  count : 1 ≤ J
  lip : 0 ≤ L
  low : 1 ≤ d
  high : d ≤ 2
  large : threshold K C ≤ p
  describe : Descriptor p d K C D
  partition : Partitions D (rate K (errorExp C)/2) J L

variable {D : DistFn p (d+1) → Prop}

theorem Setup.tau (h : Setup p d D K C J L) : 0 < regularizer K C J := by
  have := rate_pos h.base (errorExp C)
  have hJ := h.count
  unfold regularizer
  positivity

theorem Setup.large_enough (h : Setup p d D K C J L) (hn : n ≤ maxGraph C) :
    56 / rate K n ^ 256 ≤ p := by
  rw [rate, one_div, inv_pow, div_inv_eq_mul, ← pow_mul, Nat.mul_comm n]
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (show 1 ≤ K by linarith [h.base]) (Nat.mul_le_mul_left 256 hn))
    (by norm_num : (0:ℝ) ≤ 56)).trans h.large

structure Panel (p k : ℕ) where
  ρ : DistFn p k
  W : Weights (X p k)

structure Panel.Good (D : DistFn p k → Prop) (J L : ℝ) (P : Panel p k) : Prop where
  dist : D P.ρ
  count : (P.W.J:ℝ) ≤ J
  lip : ∀ x y j, |P.W.w x j - P.W.w y j| ≤ L * P.ρ x y

end Cyclic.Gowers.Glue
