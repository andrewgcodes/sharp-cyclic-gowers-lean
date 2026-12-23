import OrdersChartDensity

/-! The same list length handles the two independent defect
tests. Fix the multiplier budget only after fixing the list. -/
noncomputable section
namespace Cyclic.Orders.Joint.Chart.Data
open Finset
open Sharp (eps)
open Catalogue (rate width count rate_width count_rate count_width width_succ)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n k r v m : ℕ}

lemma input {ρ : ℝ} (hv : v+2 ≤ n) (hρ : eps v ≤ ρ) : 4*eps n ≤ ρ := by
  apply le_trans (mul_le_mul_of_nonneg_left (eps_le hv) (by norm_num)) _
  have hh : 4*eps (v+2) = eps v := by rw [eps,eps,pow_add];field_simp;ring
  exact hh.le.trans hρ

theorem success_at {ρ : ℝ} (hv : v+2 ≤ n) (hρ : eps v ≤ ρ) :
    success (width n) (count n) (detectSize n) ρ (densityPrice n) := by
  have ha := input hv hρ
  have hb := price_margin n
  have he := Catalogue.waste_le (n:=n) (k:=90*n) (by omega) le_rfl
  unfold Catalogue.waste at he
  have hn : 0 ≤ Catalogue.loss₅ (Catalogue.Index (width n) (count n))
      (1/(1+count n*rate (width n))) (eps (90*n)) := by
    unfold Catalogue.loss₅ Counting.size rate eps
    positivity
  have h₁ : eps n ^ 2 ≤ eps n * (1/4) :=
    by
      have h : eps n ≤ 1/4 := (eps_le (by omega : 2 ≤ n)).trans (by norm_num [eps])
      rw [sq]
      exact mul_le_mul_of_nonneg_left h (eps_pos _).le
  simp only [success,ratio,price_index]
  linarith only [ha,hb,he,hn,h₁,eps_pos n]

lemma later_scale (hn : 2 ≤ n) :
    width n+1 ≤ 2^(94*n) ∧ 1 ≤ detectSize n ∧ detectSize n +1 ≤ 2^(94*n) ∧
    1 ≤ precisionSize n ∧ precisionSize n +1 ≤ 2^(94*n) := by
  have h₁ : 2^(93*n) < 2^(94*n) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have h₂ : 2^(40*n+4) < 2^(94*n) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  rw [width_succ,detectSize,precisionSize]
  exact ⟨Nat.pow_le_pow_right (by decide) (by omega),Nat.one_le_pow _ _ (by decide),h₁,Nat.one_le_pow _ _ (by decide),h₂⟩

#print axioms success_at
end Cyclic.Orders.Joint.Chart.Data
end
