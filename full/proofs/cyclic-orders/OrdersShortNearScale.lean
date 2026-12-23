import OrdersNearDefs

/-! Dimension and parameter choices for near-sharp scalar tails.
For a fixed degree and any positive slack, every sufficiently large
dimension admits a polynomial envelope at the stated real exponent. -/
noncomputable section
namespace Cyclic.Orders.Near.Scale
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k d : ℕ} {ε : ℝ} {Ω H : Type} [Fintype Ω] [Fintype H]

def exponent (k : ℕ) (ε : ℝ) := ((k:ℝ)+ε)/2

def error (k : ℕ) := (4:ℝ)*9^k

def factor (k d : ℕ) := Real.sqrt (2*((d:ℝ)+1)^k)

def slope (k d : ℕ) := 2*error k / ((d:ℝ)+1)

def ratio (k d : ℕ) := ((d:ℝ)+1) / (4*error k)

lemma exponent_pos (k : ℕ) (he : 0 < ε) : 0 < exponent k ε := by
  unfold exponent; positivity

lemma error_pos (k : ℕ) : 0 < error k := by unfold error; positivity

lemma factor_pos (k d : ℕ) : 0 < factor k d := by unfold factor; positivity

lemma factor_sq (k d : ℕ) : factor k d ^ 2 = 2*((d:ℝ)+1)^k :=
  Real.sq_sqrt (by positivity)

lemma slope_pos (k d : ℕ) : 0 < slope k d := by unfold slope error; positivity

lemma ratio_pos (k d : ℕ) : 0 < ratio k d := by unfold ratio error; positivity

lemma ratio_slope (k d : ℕ) : ratio k d * slope k d = 1/2 := by
  have hp := error_pos k
  have ht : (d:ℝ)+1 ≠ 0 := by positivity
  unfold ratio slope
  field_simp
  ring

theorem large_dimension (k : ℕ) (he : 0 < ε) :
    ∃ d₀ : ℕ, k+1 ≤ d₀ ∧ ∀ d ≥ d₀, 1 ≤ ratio k d ∧
      factor k d ≤ (ratio k d) ^ (exponent k ε) := by
  let a := 4 * error k
  have ha : 0 < a := mul_pos (by norm_num) (error_pos _)
  let y : ℝ := 2*a^k
  have hy : 0 < y := by unfold y; positivity
  obtain ⟨D,hD⟩ := exists_nat_gt (a * max 1 (y ^ ε⁻¹))
  refine ⟨max (k+1) D,le_max_left _ _,?_⟩
  intro d hd
  have h : max 1 (y ^ ε⁻¹) ≤ ratio k d := by
    apply (le_div_iff₀' ha).mpr
    exact hD.le.trans ((Nat.cast_le.mpr (le_of_max_le_right hd)).trans
      (le_add_of_nonneg_right zero_le_one))
  have hm := ratio_pos k d
  have hv : y ≤ ratio k d ^ ε := by
    have hu := Real.rpow_le_rpow (Real.rpow_nonneg hy.le ε⁻¹) (le_of_max_le_right h) he.le
    rwa [Real.rpow_inv_rpow hy.le he.ne'] at hu
  have hi : (d:ℝ)+1 = a * ratio k d := (mul_div_cancel₀ _ ha.ne').symm
  refine ⟨le_of_max_le_left h,?_⟩
  apply (sq_le_sq₀ (factor_pos k d).le (Real.rpow_nonneg hm.le _)).mp
  rw [factor_sq,← Real.rpow_mul_natCast hm.le,show exponent k ε * ↑(2:ℕ) = (k:ℝ)+ε by
    unfold exponent; push_cast; ring,Real.rpow_add hm,Real.rpow_natCast,hi,mul_pow]
  have hle := mul_le_mul_of_nonneg_left hv (pow_nonneg hm.le k)
  unfold y at hle
  linarith only [hle]

lemma envelope_step (k d : ℕ) (h : 1 ≤ ratio k d)
    (he : factor k d ≤ ratio k d ^ exponent k ε) (hε : 0 < ε) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ t : ℝ, T < t →
      let s := slope k d * t + error k
      0 ≤ s ∧ s+1 ≤ t ∧ factor k d * (1+s)^(exponent k ε) ≤ (1+t)^(exponent k ε) := by
  refine ⟨max 1 (2*ratio k d*(1+error k)),le_max_left _ _,?_⟩
  intro t ht s
  have ht₀ : 0 ≤ t := zero_le_one.trans (le_of_max_le_left ht.le)
  have hs : 0 ≤ s := add_nonneg (mul_nonneg (slope_pos _ _).le ht₀) (error_pos _).le
  have hh : ratio k d * (1+s) ≤ t := by
    unfold s
    linarith only [le_of_max_le_right ht.le,congrArg (· * t) (ratio_slope k d)]
  refine ⟨hs,?_,?_⟩
  · rw [add_comm]
    exact (le_mul_of_one_le_left (by positivity) h).trans hh
  refine (mul_le_mul_of_nonneg_right he (Real.rpow_nonneg (by positivity : 0 ≤ 1+s) _)).trans ?_
  rw [← Real.mul_rpow (ratio_pos k d).le (by positivity)]
  exact Real.rpow_le_rpow (mul_nonneg (ratio_pos k d).le (by positivity))
    (hh.trans (le_add_of_nonneg_left zero_le_one)) (exponent_pos k hε).le

#print axioms large_dimension
#print axioms envelope_step
end Cyclic.Orders.Near.Scale
end
