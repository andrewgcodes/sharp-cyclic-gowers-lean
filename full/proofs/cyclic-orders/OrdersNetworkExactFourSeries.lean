import OrdersNetworkExactFourDefs

/-! A block of sixteen successive experiments has a single depth.
Only one nat is charged for its success bit at each stage. -/

noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Balls
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {ω G : Type} [AddCommGroup G] {k r n N : ℕ}
namespace Retain

def rate (r : ℕ) : ℝ := (3/4:ℝ)^(r/16)
def spent (r : ℕ) := ∑ i ∈ range r, rate i

lemma rate_pos (r : ℕ) : 0 < rate r := by unfold rate; positivity
lemma spent_nn (r : ℕ) : 0 ≤ spent r := sum_nonneg fun _ _ => (rate_pos _).le
lemma spent_step (r : ℕ) : spent (r+1) = spent r + rate r := sum_range_succ _ _

lemma spent_bound (r : ℕ) : spent r ≤ 64 := by
  have ht (m : ℕ) : spent m + (64-(↑(m%16):ℝ))*rate m = 64 := by
    induction m with
    | zero => norm_num [spent,rate]
    | succ m ih =>
      rw [spent_step]
      by_cases hm : m%16=15
      · have h : rate (m+1) = rate m * (3/4) := by
          unfold rate
          rw [show (m+1)/16 = m/16+1 by omega,pow_succ]
        rw [h,show (m+1)%16=0 by omega,Nat.cast_zero]
        rw [hm,Nat.cast_ofNat] at ih
        linarith
      · have h : rate (m+1) = rate m := congrArg ((3/4:ℝ)^·) (by omega : (m+1)/16 = m/16)
        rw [h,show (m+1)%16=m%16+1 by omega,Nat.cast_succ]
        linarith
  have h : (↑(r%16) : ℝ) ≤ 64 := by exact_mod_cast (by omega : r%16 ≤ 64)
  exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h) (rate_pos r).le)).trans_eq (ht r)

lemma charge_rate (r : ℕ) (D L : ℝ) (hd : 0 ≤ D) (hl : 0 ≤ L) :
    (D+(51/50:ℝ)^(r/16+1)*(600*L)) / 2^(r/16) ≤
      rate r * D + 612*L*rate r := by
  have h₀ : (1:ℝ)/2^(r/16) ≤ rate r := by
    rw [← one_pow (r/16) (M:=ℝ),← div_pow];exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h₁ : (51/50:ℝ)^(r/16) / 2^(r/16) ≤ rate r := by
    rw [← div_pow];exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rw [add_div,pow_succ]
  apply add_le_add
  · exact (show D / (2:ℝ)^(r/16) = 1/2^(r/16)*D by ring).trans_le
      (mul_le_mul_of_nonneg_right h₀ hd)
  · exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 612*L))

lemma failure_rate (r : ℕ) : failure r ≤ rate r / 256 := by
  have h := charge_rate r 1 0 (by norm_num) le_rfl
  simp only [mul_zero,zero_mul,add_zero,mul_one] at h
  exact (show failure r = 1/2^(r/16)/256 by unfold failure;ring).trans_le
    (div_le_div_of_nonneg_right h (by norm_num))

def bank (L : ℝ) (r : ℕ) : ℝ :=
  Real.exp (spent r) * (1000*L + 612*L*spent r + r)

lemma bank_nn {L : ℝ} (h : 0 ≤ L) (r : ℕ) : 0 ≤ bank L r := by
  have := spent_nn r
  unfold bank
  positivity

lemma bank_step {L D : ℝ} (hl : 0 ≤ L) (hd : 0 ≤ D) (h : D ≤ bank L r) :
    D + (D+(51/50:ℝ)^(r/16+1)*(600*L))/2^(r/16) + 1 ≤ bank L (r+1) := by
  have hr := rate_pos r
  have he := Real.add_one_le_exp (rate r)
  have hm := Real.one_le_exp (spent_nn (r+1))
  have hh := mul_le_mul he h hd (Real.exp_pos _).le
  have hc := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 612*L*rate r + 1)
  unfold bank at hh ⊢
  rw [spent_step,Real.exp_add] at hc ⊢
  rw [Nat.cast_succ]
  linarith only [hh,hc,charge_rate r D L hd hl]

def constant := Real.exp 64 * (1000+612*64+1)

lemma bank_le {L : ℝ} (hl : (r:ℝ) ≤ L) : bank L r ≤ constant * L := by
  have hh := spent_bound r
  have h := spent_nn r
  have hp := (Nat.cast_nonneg (α:=ℝ) r).trans hl
  rw [constant,mul_assoc]
  exact mul_le_mul (Real.exp_le_exp.mpr hh) (by nlinarith) (by positivity) (Real.exp_pos _).le

#print axioms bank_step
#print axioms bank_le
end Retain
end Cyclic.Orders.NearFour.Exact
end
