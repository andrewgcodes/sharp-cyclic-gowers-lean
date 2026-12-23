import OrdersFibreExactFourMass

/-! The one-site kernel stays above one third. This controls ratios
even far from the concentrating arc. Off any one of the measured
arcs the whole product decays exponentially. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p d : ℕ}
namespace ProductKernel
variable [NeZero p] {U : Fin d → ZMod p} {m n b : ℕ}

variable {r : ℝ} {x y : ZMod p}

lemma factor_range (a x : ZMod p) : 1/3 ≤ factor a x ∧ factor a x ≤ 1 := by
  have hh := abs_le.mp ((Complex.abs_re_le_norm (chi a x)).trans (norm_chi _ _).le)
  unfold factor; constructor <;> linarith

lemma factor_pos (a x : ZMod p) : 0 < factor a x :=
  lt_of_lt_of_le (by norm_num) (factor_range _ _).1

lemma base_pos (U : Fin d → ZMod p) (x : ZMod p) : 0 < base U x :=
  prod_pos fun _ _ => factor_pos _ _

lemma density_pos (U : Fin d → ZMod p) (b : ℕ) (x : ZMod p) : 0 < density U b x :=
  div_pos (pow_pos (base_pos _ _) _) (mass_pos U b)

lemma factor_step (a x y : ZMod p) :
    |factor a (x+y) - factor a x| ≤ 8*|center (a*y)|/3 := by
  have h := Complex.abs_re_le_norm (chi a (x+y) - chi a x)
  rw [Complex.sub_re] at h
  have hh : ‖chi a (x+y) - chi a x‖ ≤ 8*|center (a*y)| := by
    rw [chi_add,← mul_sub_one,norm_mul,norm_chi,one_mul]
    exact chi_center_le _ _
  rw [factor,factor,← sub_div,add_sub_add_left_eq_sub,abs_div,abs_of_pos (by norm_num : (0:ℝ)<3)]
  exact div_le_div_of_nonneg_right (h.trans hh) (by norm_num)

lemma log_ratio {u v R : ℝ} (hu : 1/3 ≤ u) (hv : 1/3 ≤ v) (hR : 0 ≤ R)
    (h : u-v ≤ R/3) : Real.log u - Real.log v ≤ R := by
  have hu' : 0 < u := by linarith
  have hv' : 0 < v := by linarith
  rw [← Real.log_div hu'.ne' hv'.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos hu' hv')).trans
  rw [sub_le_iff_le_add,div_le_iff₀ hv']
  linarith only [h,mul_le_mul_of_nonneg_left hv hR]

lemma log_step (a x y : ZMod p) :
    |Real.log (factor a (x+y)) - Real.log (factor a x)| ≤ 8*|center (a*y)| := by
  have h := abs_le.mp (factor_step a x y)
  rw [abs_le,neg_le_sub_iff_le_add,← sub_le_iff_le_add']
  exact ⟨log_ratio (factor_range _ _).1 (factor_range _ _).1 (by positivity) (by linarith),
    log_ratio (factor_range _ _).1 (factor_range _ _).1 (by positivity) h.2⟩

lemma base_log (hy : Bohr U r y) (x : ZMod p) :
    |Real.log (base U (x+y)) - Real.log (base U x)| ≤ d * (8*r) := by
  rw [base,base,Real.log_prod (fun _ _ => (factor_pos _ _).ne'),
    Real.log_prod (fun _ _ => (factor_pos _ _).ne'),← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => (log_step (U i) x y).trans
      (mul_le_mul_of_nonneg_left (hy i) (by norm_num : (0:ℝ) ≤ 8)))

lemma density_log (b : ℕ) (hy : Bohr U r y) (x : ZMod p) :
    |Real.log (density U b (x+y)) - Real.log (density U b x)| ≤ (b:ℝ)*2*d*8*r := by
  have he (z : ZMod p) : Real.log (density U b z) =
      ((b:ℝ)*2)*Real.log (base U z) - Real.log (mass U b) := by
    rw [density,raw,Real.log_div (pow_pos (base_pos _ _) _).ne' (mass_pos _ _).ne',
      Real.log_pow,Nat.cast_mul,Nat.cast_ofNat]
  rw [he,he,sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (b:ℝ)*2)]
  exact (mul_le_mul_of_nonneg_left (base_log hy x) (by positivity)).trans_eq (by ring)

lemma single_off {a : ZMod p} (hr : 0 ≤ r) (ha : r < |center (a*x)|) :
    Real.log (factor a x) ≤ -(r^2) := by
  apply (Real.log_le_sub_one_of_pos (factor_pos a x)).trans
  unfold factor
  nlinarith only [chi_center_re a x,pow_le_pow_left₀ hr ha.le 2,sq_nonneg r]

lemma raw_off (b : ℕ) (hr : 0 ≤ r) (hx : ¬Bohr U r x) :
    raw U (b*2) x ≤ Real.exp (-(b*r^2)) := by
  unfold Bohr at hx
  push Not at hx
  obtain ⟨i,hi⟩ := hx
  have hbase : Real.log (base U x) ≤ -(r^2) := by
    apply le_trans _ (single_off hr hi)
    apply Real.log_le_log (base_pos _ _)
    unfold base
    rw [← mul_prod_erase _ _ (mem_univ i)]
    exact mul_le_of_le_one_right (factor_pos _ _).le
      (prod_le_one (fun _ _ => (factor_pos _ _).le) (fun _ _ => (factor_range _ _).2))
  rw [raw,← Real.log_le_iff_le_exp (pow_pos (base_pos _ _) _),Real.log_pow,
    Nat.cast_mul,Nat.cast_ofNat]
  nlinarith only [mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg (α := ℝ) b),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) b) (sq_nonneg r)]

#print axioms density_log
#print axioms raw_off
end ProductKernel
end Cyclic.Orders.NearFour.Exact
end
