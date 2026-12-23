import SharpPartnersStar
import SharpNetworkDiscreteCentre
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical ENNReal
namespace Cyclic.Sharp.Star
open Euclid (Four Three Coupling omit1 omit2 omit3 omit4)
set_option autoImplicit false

def mean {G : Type} [MeasurableSpace G] (m : Measure G) (I : Param G → ℂ) (x : G) :=
  (∫ z, I (x,z) ∂m.prod (m.prod (m.prod m))).re

def level {G : Type} [MeasurableSpace G] (m : Measure G) (p : G → ℝ) (I : Param G → ℂ)
    (n : ℕ) : Set G := {x | eps (n+1)*p x ≤ mean m I x}

def good {G : Type} [MeasurableSpace G] (m : Measure G) (p : G → ℝ) (I : Param G → ℂ)
    (n : ℕ) : Set G := {x | 0 < p x ∧ eps (n+1)*p x ≤ mean m I x}

def signed {G : Type} [MeasurableSpace G] (m : Measure G) (I : Param G → ℂ) (S : Set G) :=
  (∫ z in Prod.fst ⁻¹' S, I z ∂law m).re

section
variable {G : Type} [MeasurableSpace G] {m : Measure G} [SFinite m]
  {I : Param G → ℂ} {p : G → ℝ} {n : ℕ} {S : Set G}

lemma measurable_mean (hI : Measurable I) : Measurable (mean m I) := by
  have h : StronglyMeasurable (fun x => ∫ z, I (x,z) ∂m.prod (m.prod (m.prod m))) :=
    StronglyMeasurable.integral_prod_right (f := fun x t => I (x,t)) hI.stronglyMeasurable
  exact Complex.continuous_re.measurable.comp h.measurable

lemma measurable_level (hp : Base m p) (hI : Measurable I) (n : ℕ) :
    MeasurableSet (level m p I n) :=
  measurableSet_le (measurable_const.mul hp.meas) (measurable_mean hI)

lemma measurable_good (hp : Base m p) (hI : Measurable I) (n : ℕ) :
    MeasurableSet (good m p I n) :=
  (measurableSet_lt measurable_const hp.meas).inter (measurable_level hp hI n)

lemma integrable_mean (hI : Integrable I (law m)) : Integrable (mean m I) m :=
  Complex.reCLM.integrable_comp (Integrable.integral_prod_left (μ := m) (ν := m.prod
    (m.prod (m.prod m))) hI)

lemma signed_eq (hI : Integrable I (law m)) (S : Set G) :
    signed m I S = ∫ x in S, mean m I x ∂m := by
  have he : (Prod.fst ⁻¹' S : Set (Param G)) = S ×ˢ Set.univ := by ext; simp
  rw [signed,he,law,setIntegral_prod I hI.integrableOn]
  simp only [Measure.restrict_univ]
  exact (Complex.reCLM.integral_comp_comm
    (Integrable.integral_prod_left (μ := m) (ν := m.prod (m.prod (m.prod m))) hI).integrableOn).symm

lemma signed_lower (hp : Base m p) (hi : Integrable I (law m))
    (h : S ⊆ level m p I n) (hS : MeasurableSet S) :
    eps (n+1)*(∫ x in S, p x ∂m) ≤ signed m I S := by
  rw [signed_eq hi,← integral_const_mul]
  exact setIntegral_mono_on (hp.integrable.const_mul _).integrableOn
    (integrable_mean hi).integrableOn hS (fun x hx => h hx)

lemma level_mass (hp : Base m p) (hI : Measurable I) (hi : Integrable I (law m))
    (he : eps n ≤ (∫ z, I z ∂law m).re) :
    eps (n+1) ≤ signed m I (level m p I n) := by
  let A := level m p I n
  have hm := measurable_level hp hI n
  have hu : (∫ x in Aᶜ, mean m I x ∂m) ≤ eps (n+1) := by
    have h₁ := setIntegral_mono_on (integrable_mean hi).integrableOn
      (hp.integrable.const_mul (eps (n+1))).integrableOn hm.compl
      (fun x hx => (not_le.mp (show ¬ eps (n+1)*p x ≤ mean m I x from hx)).le)
    rw [integral_const_mul] at h₁
    exact h₁.trans (mul_le_of_le_one_right (eps_nonneg _)
      ((setIntegral_le_integral hp.integrable (ae_of_all _ hp.nn)).trans hp.subprob))
  have h := integral_add_compl hm (integrable_mean hi)
  have ht := signed_eq hi Set.univ
  rw [signed,Set.preimage_univ,Measure.restrict_univ,Measure.restrict_univ] at ht
  rw [signed_eq hi]
  have hs : eps n = eps (n+1)+eps (n+1) := by rw [eps,eps,pow_succ]; field_simp; ring
  unfold A at hu
  linarith only [he,h,hu,ht,hs]

omit [SFinite m] in
lemma signed_le (m : Measure G) (I : Param G → ℂ) (S : Set G) :
    signed m I S ≤ ∫ z in Prod.fst ⁻¹' S, ‖I z‖ ∂law m :=
  (Complex.re_le_norm _).trans (norm_integral_le_integral_norm _)

end
#print axioms signed_lower
#print axioms level_mass

end Cyclic.Sharp.Star
end
