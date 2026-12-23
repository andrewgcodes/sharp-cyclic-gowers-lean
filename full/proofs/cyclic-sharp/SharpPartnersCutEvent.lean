import SharpPartnersCutBase

noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical ENNReal
namespace Cyclic.Sharp.Star
open Euclid (Four Three Coupling omit1 omit2 omit3 omit4)
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
  {m : Measure G} [SFinite m] [m.IsAddLeftInvariant] {p t : G → ℝ}
  {I : Param G → ℂ} {n : ℕ} {S D : Set G}

omit [SFinite m] [MeasurableAdd₂ G] [MeasurableNeg G] [m.IsAddLeftInvariant] in
lemma norm_ok (hI : Measurable I) (hb : ∀ᵐ z ∂law m, ‖I z‖ ≤ bound p z) :
    Admissible m p (fun z => ‖I z‖) :=
  ⟨hI.norm,ae_of_all _ (fun _ => norm_nonneg _),hb⟩

lemma signed_integrable (hp : Base m p) (hI : Measurable I)
    (hb : ∀ᵐ z ∂law m, ‖I z‖ ≤ bound p z) : Integrable I (law m) :=
  (integrable_norm_iff hI.aestronglyMeasurable).mp (integral_le_one hp (norm_ok hI hb)).1

lemma signed_cut (hp : Base m p) (hI : Measurable I)
    (hb : ∀ᵐ z ∂law m, ‖I z‖ ≤ bound p z) (hS : MeasurableSet S) (hD : MeasurableSet D) :
    signed m I D ≤ signed m I (D ∩ S) + (∫ x in D \ S, p x ∂m) ^ (5/16:ℝ) := by
  have hi := signed_integrable hp hI hb
  have h : signed m I (D ∩ S) + signed m I (D \ S) = signed m I D := by
    simp only [signed_eq hi]
    exact integral_inter_add_sdiff hS (integrable_mean hi).integrableOn
  rw [← h]
  exact add_le_add le_rfl ((signed_le _ _ _).trans (deletion hp (norm_ok hI hb) (hD.diff hS)))

theorem good_mass (hp : Base m p) (hI : Measurable I)
    (hb : ∀ᵐ z ∂law m, ‖I z‖ ≤ bound p z) (he : eps n ≤ (∫ z, I z ∂law m).re) :
    eps (n+1) ≤ signed m I (good m p I n) := by
  let P := {x | 0 < p x}
  have hP : MeasurableSet P := measurableSet_lt measurable_const hp.meas
  have hz : (∫ x in level m p I n \ P, p x ∂m) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx =>
      le_antisymm (not_lt.mp (show ¬0 < p x from hx.2)) (hp.nn x)
  have h := (level_mass hp hI (signed_integrable hp hI hb) he).trans
    (signed_cut hp hI hb hP (measurable_level hp hI n))
  rw [hz,Real.zero_rpow (by norm_num),add_zero,Set.inter_comm] at h
  exact h

lemma half_next (n : ℕ) : eps n = 2 * eps (n+1) := by
  rw [eps,eps,pow_succ]
  field_simp

lemma antitone_eps {a b : ℕ} (h : a ≤ b) : eps b ≤ eps a :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

def event (m : Measure G) (p : G → ℝ) (I : Param G → ℂ) (n : ℕ) : Set (Param G) :=
  (Prod.fst ⁻¹' good m p I n) ∩ {z | eps (4*n) * bound p z < ‖I z‖}

def active (m : Measure G) (p : G → ℝ) (I : Param G → ℂ) (n : ℕ) : Param G → ℝ :=
  (event m p I n).indicator (fun z => ‖I z‖)

omit [m.IsAddLeftInvariant] in
lemma measurable_event (hp : Base m p) (hI : Measurable I) (n : ℕ) :
    MeasurableSet (event m p I n) :=
  (measurable_fst (measurable_good hp hI n)).inter
    (measurableSet_lt (measurable_const.mul (measurable_bound hp.meas)) hI.norm)

omit [m.IsAddLeftInvariant] in
lemma active_ok (hp : Base m p) (hI : Measurable I)
    (hb : ∀ᵐ z ∂law m, ‖I z‖ ≤ bound p z) (n : ℕ) : Admissible m p (active m p I n) := by
  refine ⟨hI.norm.indicator (measurable_event hp hI n),
    ae_of_all _ fun z => Set.indicator_nonneg (fun _ _ => norm_nonneg _) _,?_⟩
  filter_upwards [hb] with z hz
  unfold active
  by_cases h : z ∈ event m p I n
  · rwa [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h]; exact bound_nn hp.nn z

theorem active_mass (hn : 2 ≤ n) (hp : Base m p) (hI : Measurable I)
    (hb : ∀ᵐ z ∂law m, ‖I z‖ ≤ bound p z) (he : eps n ≤ (∫ z, I z ∂law m).re) :
    eps (n+2) ≤ ∫ z, active m p I n z ∂law m := by
  let S : Set (Param G) := Prod.fst ⁻¹' good m p I n
  have hs : MeasurableSet S := measurable_fst (measurable_good hp hI n)
  have hi := signed_integrable hp hI hb
  have h₀ := (good_mass hp hI hb he).trans (signed_le _ _ _)
  rw [← integral_indicator hs] at h₀
  have hu := integral_le_one hp hp.bound_ok
  have ha := integral_le_one hp (active_ok hp hI hb n)
  have hper (z) : S.indicator (fun t => ‖I t‖) z ≤
      active m p I n z + eps (4*n) * bound p z := by
    have hx := mul_nonneg (eps_nonneg (4*n)) (bound_nn hp.nn z)
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz,active]
      by_cases ht : eps (4*n)*bound p z < ‖I z‖
      · rw [Set.indicator_of_mem (show z ∈ event m p I n from ⟨hz,ht⟩)]
        exact le_add_of_nonneg_right hx
      · apply le_add_of_nonneg_of_le _ (not_lt.mp ht)
        exact Set.indicator_nonneg (fun _ _ => norm_nonneg _) _
    · rw [Set.indicator_of_notMem hz]
      exact add_nonneg (Set.indicator_nonneg (fun _ _ => norm_nonneg _) _) hx
  have ht := h₀.trans (integral_mono (hi.norm.indicator hs)
    (ha.1.add (hu.1.const_mul (eps (4*n)))) hper)
  simp only [Pi.add_apply] at ht
  rw [integral_add ha.1 (hu.1.const_mul _),integral_const_mul] at ht
  have hsmall := (mul_le_of_le_one_right (eps_nonneg (4*n)) hu.2).trans
    (antitone_eps (by omega : n+2 ≤ 4*n))
  linarith only [ht,half_next (n+1),hsmall]

#print axioms good_mass
#print axioms active_mass

end Cyclic.Sharp.Star
end
