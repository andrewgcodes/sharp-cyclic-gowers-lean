import OrdersChartNumbers

/-! Keep track of nonnegative polynomial bounds on the
successive metric errors. -/
noncomputable section
namespace Cyclic.Orders.Joint.Chart.Data
open Finset
open Sharp (eps)
open Catalogue (rate width count rate_width count_rate count_width width_succ)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n k r v m : ℕ}

structure Size (n : ℕ) (x : ℝ) : Prop where
  nn : 0 ≤ x
  le : x ≤ 2^n

namespace Size
variable {a b : ℝ}

theorem up (h : Size n a) (hn : n ≤ k) : Size k a :=
  ⟨h.nn,h.le.trans (pow_le_pow_right₀ (by norm_num) hn)⟩

theorem dy (n : ℕ) : Size n (2^n) := ⟨by positivity,le_rfl⟩

theorem num (n : ℕ) (h : r ≤ 2^n) : Size n (r:ℝ) :=
  ⟨Nat.cast_nonneg _,by exact_mod_cast h⟩

theorem integer (n : ℕ) : Size n ((2^n:ℕ):ℝ) := num n le_rfl

theorem mul (ha : Size n a) (hb : Size k b) : Size (n+k) (a*b) :=
  ⟨mul_nonneg ha.nn hb.nn,by
    rw [pow_add];exact mul_le_mul ha.le hb.le hb.nn (by positivity)⟩

theorem add (ha : Size n a) (hb : Size k b) : Size (max n k + 1) (a+b) :=
  ⟨add_nonneg ha.nn hb.nn,by
    rw [pow_succ,mul_two]
    exact add_le_add (ha.up (le_max_left n k)).le (hb.up (le_max_right n k)).le⟩

theorem power (ha : Size n a) (m : ℕ) : Size (n*m) (a^m) :=
  ⟨pow_nonneg ha.nn _,by rw [pow_mul];exact pow_le_pow_left₀ ha.nn ha.le _⟩

theorem twice (ha : Size n a) (hb : Size k b) :
    Size (n+k+1) (a*b+a*b) := by simpa only [max_self] using (ha.mul hb).add (ha.mul hb)

theorem small (h : Size n a) {L : ℝ} (hl : 2^k ≤ L) (hn : n ≤ k) : a ≤ L :=
  (h.up hn).le.trans hl

theorem two : Size 1 2 := ⟨by norm_num,by norm_num⟩
theorem three : Size 2 3 := ⟨by norm_num,by norm_num⟩
theorem four : Size 2 4 := ⟨by norm_num,by norm_num⟩
theorem six : Size 3 6 := ⟨by norm_num,by norm_num⟩
theorem limit : Size 7 96 := ⟨by norm_num,by norm_num⟩

end Size
end Cyclic.Orders.Joint.Chart.Data
end
