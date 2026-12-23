import SharpPartnersStarHolder

noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical ENNReal
namespace Cyclic.Sharp.Star
open Euclid (Four Three Coupling omit1 omit2 omit3 omit4)
set_option autoImplicit false

lemma eps_nonneg (n : ℕ) : 0 ≤ eps n := by unfold eps; positivity

lemma eps_le_one (n : ℕ) : eps n ≤ 1 :=
  div_le_self zero_le_one (one_le_pow₀ (by norm_num))

lemma eps_trim {n : ℕ} (hn : 2 ≤ n) :
    eps (64*n) ≤ eps (n+5)^15 * (eps n - eps (n+5)*16) := by
  have he : eps n - eps (n+5)*16 = eps (n+1) := by
    simp only [eps,pow_add]
    field_simp
    ring
  rw [he,eps,eps,eps,div_pow,one_pow,← pow_mul,div_mul_div_comm,one_mul,← pow_add]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))

/-- One simultaneous truncation suffices. If the truncated density is
positive, every other weight is bounded by a/q. The product inequality
then supplies the required comparison to any specified weight. -/
lemma trim_point {a q : ℝ} {v : Vertex → ℝ}
    (hq : 0 ≤ q) (hv : ∀ i, 0 ≤ v i) (ha : 0 ≤ a)
    (h : a ≤ (∏ i, v i) ^ (1/16:ℝ)) (i : Vertex) :
    q^15 * max (a - q * ∑ j, v j) 0 ≤ v i := by
  have hsum := sum_nonneg (s := univ) (fun j _ => hv j)
  rcases le_or_gt a (q*∑ j, v j) with hsmall|hbig
  · rw [max_eq_right (sub_nonpos.mpr hsmall),mul_zero]
    exact hv i
  have hpos := (mul_nonneg hq hsum).trans_lt hbig
  have hvp := prod_nonneg (s := univ) (fun j _ => hv j)
  have h₁ := pow_le_pow_left₀ ha h 16
  rw [← Real.rpow_mul_natCast hvp] at h₁
  norm_num at h₁
  have h₂ (j : Vertex) : q*v j ≤ a :=
    (mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => hv j) (mem_univ j)) hq).trans hbig.le
  have h₃ := prod_le_prod (s := univ.erase i) (fun j _ => mul_nonneg hq (hv j))
    (fun j _ => h₂ j)
  rw [prod_mul_distrib,prod_const,prod_const,card_erase_of_mem (mem_univ _),card_univ,card_vertex] at h₃
  rw [max_eq_left (sub_nonneg.mpr hbig.le)]
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_self a (mul_nonneg hq hsum)) (by positivity))
  apply le_of_mul_le_mul_right _ (pow_pos hpos 15)
  rw [mul_assoc,← pow_succ']
  apply (mul_le_mul_of_nonneg_left h₁ (pow_nonneg hq 15)).trans
  rw [← mul_prod_erase _ _ (mem_univ i),mul_left_comm]
  exact mul_le_mul_of_nonneg_left h₃ (hv i)

variable {G : Type} [AddCommGroup G] {I : Param G → ℝ}
  {p : G → ℝ} {n : ℕ}

def trimmed (p : G → ℝ) (I : Param G → ℝ) (n : ℕ) (z : Param G) :=
  eps (n+5)^15 * max (I z - eps (n+5) * ∑ j, w p j z) 0

lemma trimmed_nn (p : G → ℝ) (I : Param G → ℝ) (n : ℕ) (z : Param G) :
    0 ≤ trimmed p I n z :=
  mul_nonneg (pow_nonneg (eps_nonneg _) _) (le_max_right _ _)

variable [MeasurableSpace G] {m : Measure G}

lemma trim_le (hp : Base m p) (hi : Admissible m p I) (n : ℕ) :
    density (law m) (trimmed p I n) ≤ density (law m) I := by
  apply withDensity_mono
  filter_upwards [hi.nn] with z hz
  apply ENNReal.ofReal_le_ofReal
  unfold trimmed
  apply (mul_le_of_le_one_left (le_max_right _ _) (pow_le_one₀ (eps_nonneg _) (eps_le_one _) (n := 15))).trans
  exact max_le (sub_le_self _ (mul_nonneg (eps_nonneg _) (sum_nonneg (fun j _ => w_nn hp.nn j z)))) hz

lemma trim_dom (hp : Base m p) (hi : Admissible m p I) (n : ℕ) (i : Vertex) :
    density (law m) (trimmed p I n) ≤ density (law m) (w p i) := by
  apply withDensity_mono
  filter_upwards [hi.nn,hi.le] with z hz h
  exact ENNReal.ofReal_le_ofReal
    (trim_point (eps_nonneg (n+5)) (fun j => w_nn hp.nn j z) hz h i)

variable [MeasurableAdd₂ G] [MeasurableNeg G] [SFinite m] [m.IsAddLeftInvariant]

lemma trim_integrable (hp : Base m p) (hi : Admissible m p I) (n : ℕ) :
    Integrable (trimmed p I n) (law m) := by
  have hs : Integrable (fun z => ∑ i, w p i z) (law m) :=
    integrable_finsetSum _ fun j _ => (star_integral hp j).1
  exact (((integral_le_one hp hi).1.sub (hs.const_mul (eps (n+5)))).sup
    (integrable_zero _ _ _)).const_mul _

lemma trim_mass (hp : Base m p) (hi : Admissible m p I) (hn : 2 ≤ n)
    (he : eps n ≤ ∫ z, I z ∂law m) :
    ENNReal.ofReal (eps (64*n)) ≤ density (law m) (trimmed p I n) Set.univ := by
  have hs : Integrable (fun z => ∑ i, w p i z) (law m) :=
    integrable_finsetSum _ fun j _ => (star_integral hp j).1
  have h₀ : (∫ z, ∑ i, w p i z ∂law m) ≤ 16 := by
    rw [integral_finsetSum _ (fun i _ => (star_integral hp i).1)]
    apply (sum_le_sum (fun j _ => (star_integral hp j).2)).trans
    rw [sum_const,card_univ,card_vertex]
    norm_num
  have hsub := (integral_le_one hp hi).1.sub (hs.const_mul (eps (n+5)))
  have hq := eps_nonneg (n+5)
  rw [density_mass (trim_integrable hp hi _) (trimmed_nn _ _ _)]
  apply ENNReal.ofReal_le_ofReal
  apply (eps_trim hn).trans
  apply le_trans _ (integral_mono (hsub.const_mul (eps (n+5)^15))
    (trim_integrable hp hi n) (fun z => mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)))
  simp only [Pi.sub_apply,integral_const_mul]
  rw [integral_sub (integral_le_one hp hi).1 (hs.const_mul _),integral_const_mul]
  exact mul_le_mul_of_nonneg_left (sub_le_sub he (mul_le_mul_of_nonneg_left h₀ hq)) (by positivity)

#print axioms trim_point
#print axioms trim_mass

end Cyclic.Sharp.Star
end
