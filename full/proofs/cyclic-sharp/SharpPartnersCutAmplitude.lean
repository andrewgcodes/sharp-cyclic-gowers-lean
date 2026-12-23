import SharpPartnersCutEvent

noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical ENNReal
namespace Cyclic.Sharp.Star
open Euclid (Four Three Coupling omit1 omit2 omit3 omit4)
set_option autoImplicit false

section
variable {G : Type} [MeasurableSpace G] {m : Measure G} {F : G → ℂ} {S : Set G}

def square (F : G → ℂ) (x : G) := ‖F x‖^2
def power (F : G → ℂ) (x : G) := ‖F x‖^(16/5:ℝ)

lemma eps_product (a b : ℕ) : eps (a+b) = eps a * eps b := by
  rw [eps,eps,eps,pow_add,div_mul_div_comm,one_mul]

lemma eps_multiple (a b : ℕ) : eps (a*b) = eps a ^ b := by
  rw [eps,eps,pow_mul,div_pow,one_pow]

omit [MeasurableSpace G] in
lemma power_eq (F : G → ℂ) (x : G) :
    power F x = square F x * ‖F x‖^(6/5:ℝ) := by
  rw [power,square,show (16/5:ℝ) = (2:ℕ) + 6/5 by norm_num,
    Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num) (by norm_num),Real.rpow_natCast]

omit [MeasurableSpace G] in
lemma power_le (hu : ∀ x, ‖F x‖ ≤ 1) (x : G) : power F x ≤ square F x := by
  rw [power_eq]
  exact mul_le_of_le_one_right (sq_nonneg _)
    (Real.rpow_le_one (norm_nonneg _) (hu _) (by norm_num))

lemma base_power (hF : Measurable F) (hu : ∀ x, ‖F x‖ ≤ 1)
    (hs : Base m (square F)) : Base m (power F) := by
  have hm : Measurable (power F) := hF.norm.pow_const _
  have hn (x) : 0 ≤ power F x := Real.rpow_nonneg (norm_nonneg _) _
  have hi := hs.integrable.mono' hm.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hn x)]; exact power_le hu x)
  exact ⟨hm,hn,hi,(integral_mono hi hs.integrable (power_le hu)).trans hs.subprob⟩

/-- The fifth-sixteenth power of the discarded mass costs τ^(3/8). -/
lemma low_mass (hp : Base m (power F)) (hs : Base m (square F)) {τ : ℝ} (ht : 0 ≤ τ)
    (hS : MeasurableSet S) (h : ∀ x ∈ S, ‖F x‖ ≤ τ) :
    (∫ x in S, power F x ∂m) ^ (5/16:ℝ) ≤ τ^(3/8:ℝ) := by
  have h₁ : (∫ x in S, power F x ∂m) ≤ τ^(6/5:ℝ) := by
    have h₂ := setIntegral_mono_on hp.integrable.integrableOn
      (hs.integrable.const_mul (τ^(6/5:ℝ))).integrableOn hS (fun x hx => by
        rw [power_eq,mul_comm]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) (h x hx)
          (by norm_num)) (hs.nn x))
    rw [integral_const_mul] at h₂
    exact h₂.trans (mul_le_of_le_one_right (Real.rpow_nonneg ht _)
      ((setIntegral_le_integral hs.integrable (ae_of_all _ hs.nn)).trans hs.subprob))
  exact (Real.rpow_le_rpow (integral_nonneg hp.nn) h₁ (by norm_num : (0:ℝ) ≤ 5/16)).trans_eq
    (by rw [← Real.rpow_mul ht]; norm_num)

lemma eps_cut (n : ℕ) : eps (8*n) ^ (3/8:ℝ) = eps (3*n) := by
  rw [mul_comm 8 n,eps_multiple,← Real.rpow_natCast_mul (eps_nonneg _),mul_comm 3 n,eps_multiple]
  norm_num

lemma mass_min {n : ℕ} (ht : Base m (square F))
    (hS : ∀ x ∈ S, eps (8*n) ≤ ‖F x‖) :
    m S ≤ ENNReal.ofReal ((2:ℝ)^(16*n)) := by
  have h : ENNReal.ofReal (eps (16*n)) * m S ≤ 1 := by
    let g := fun x => ENNReal.ofReal (square F x)
    have h₁ : S ⊆ {x | ENNReal.ofReal (eps (16*n)) ≤ g x} := by
      intro x hx
      apply ENNReal.ofReal_le_ofReal
      rw [show 16*n = 8*n*2 by ring,eps_multiple]
      exact pow_le_pow_left₀ (eps_nonneg _) (hS x hx) _
    have hh := ht.mass
    rw [density,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hh
    exact (mul_le_mul_right (measure_mono (μ := m) h₁) (ENNReal.ofReal (eps (16*n)))).trans
      ((mul_meas_ge_le_lintegral ht.meas.ennreal_ofReal _).trans hh)
  let u := (2:ℝ)^(16*n)
  have hu : 0 < u := by unfold u; positivity
  have he : ENNReal.ofReal u * ENNReal.ofReal (eps (16*n)) = 1 := by
    rw [← ENNReal.ofReal_mul hu.le,eps,show (2:ℝ)^(16*n) = u by rfl,mul_one_div,
      div_self hu.ne',ENNReal.ofReal_one]
  have hh := mul_le_mul_right h (ENNReal.ofReal u)
  rwa [← mul_assoc,he,one_mul,mul_one] at hh

end

#print axioms low_mass
#print axioms mass_min

end Cyclic.Sharp.Star
end
