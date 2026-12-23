import SharpCoordFlatProj
import SharpDescentFibreMoment

/-! Averaging the restricted moments over all shifts of the parameter.
The selected coset has at least the original mean. -/
noncomputable section
namespace Cyclic.Sharp.Flat
open MeasureTheory Filter UnitAddTorus
open scoped Classical Matrix ComplexConjugate
set_option autoImplicit false
variable {d m s r : ℕ} {M : Matrix (Fin m) (Fin d) ℤ}
  (i : Primitive d s) (j : Primitive s r) {f : Ext M → ℂ}

variable {H : Torus s → Ext M → ℂ}

lemma band_measurable (h : Measurable (Function.uncurry H)) :
    Measurable (fun t => band i j (H t)) := by
  let F := fun z : (Torus s × Ext.Dual M) × Ext M =>
    H z.1.1 z.2 * conj (Ext.char z.1.2 z.2)
  have hc : Measurable (fun z : (Torus s × Ext.Dual M) × Ext M => Ext.char z.1.2 z.2) :=
    (Ext.measurable_char M).comp (f := fun z : (Torus s × Ext.Dual M) × Ext M => (z.1.2,z.2))
      (measurable_fst.snd.prodMk measurable_snd)
  have hm : Measurable F := (h.comp (f := fun z : (Torus s × Ext.Dual M) × Ext M => (z.1.1,z.2))
    (measurable_fst.fst.prodMk measurable_snd)).mul (Complex.continuous_conj.measurable.comp hc)
  have hh : Measurable (fun z : Torus s × Ext.Dual M => Ext.hat (H z.1) z.2) :=
    (hm.stronglyMeasurable.integral_prod_right' (ν := Ext.μ M)).measurable
  unfold band
  exact ((hh.norm.pow_const 4).stronglyMeasurable.integral_prod_right'
    (ν := (Ext.μ Mᵀ).restrict {ξ | j.dual (i.dual ξ.label) = 0})).measurable

lemma band_nonneg (f : Ext M → ℂ) : 0 ≤ band i j f :=
  integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _

lemma band_bound (hf : Measurable f) (hint : Integrable f (Ext.μ M)) (hb : ∀ x, ‖f x‖ ≤ 1)
    (h1 : (∫ x, ‖f x‖ ∂Ext.μ M) ≤ 1) : band i j f ≤ 1 := by
  apply (setIntegral_le_integral (Ext.hat_fourth_integrable hf hint hb)
    (s := {ξ | j.dual (i.dual ξ.label) = 0})
    (Eventually.of_forall fun _ => pow_nonneg (norm_nonneg _) _)).trans
  have h := (norm_integral_le_integral_norm _).trans (Ext.fourth_norm_le hf hint hb h1)
  rw [Ext.fourth_prod hf hint hb,Complex.norm_real] at h
  exact (le_abs_self _).trans h

lemma band_integrable (h : Fibre.Data H) : Integrable (fun t => band i j (H t)) (haar s) := by
  apply Integrable.of_bound (band_measurable i j h.meas).aestronglyMeasurable 1
  refine Eventually.of_forall fun t => ?_
  rw [Real.norm_of_nonneg (band_nonneg _ _ _)]
  exact band_bound i j (h.section_meas t) (h.integrable t) (h.unit t) (h.norm_integral t)

lemma shift_selection {g : Torus s → ℝ} (hg : Measurable g) (hgI : Integrable g (haar s)) :
    ∃ t : Torus s, (∫ u, g u ∂haar s) ≤
      ∫ w : Torus r, g (t + j.torus ((6 : ℕ) • w)) ∂haar r := by
  let F := fun (t : Torus s) (w : Torus r) => g (t + j.torus ((6 : ℕ) • w))
  have hm : Measurable (Function.uncurry F) := by
    have h6 : Measurable (fun p : Torus s × Torus r => (6 : ℕ) • p.2) :=
      (measurable_const (a := (6 : ℕ))).smul measurable_snd
    exact hg.comp (measurable_fst.add (j.torus_measurable.comp h6))
  have hI : Integrable (Function.uncurry F) ((haar s).prod (haar r)) := by
    rw [integrable_prod_iff' hm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun w => hgI.comp_add_right (j.torus ((6 : ℕ) • w)),?_⟩
    simp only [Function.uncurry,F,integral_add_right_eq_self (fun x => ‖g x‖)]
    exact integrable_const _
  have he : (∫ t, ∫ w, F t w ∂haar r ∂haar s) = ∫ u, g u ∂haar s := by
    rw [integral_integral_swap hI]
    simp only [F,integral_add_right_eq_self g]
    simp
  rw [← he]
  exact exists_integral_le hI.integral_prod_left

variable (hi : ∀ n, M *ᵥ i.iz n = 0)
include hi

theorem select_mean (h : Fibre.Data H) :
    ∃ t : Torus s, (∫ u, band i j (H u) ∂haar s) ≤
      (∫ w : Torus r, square (proj i j (H (t + j.torus ((6 : ℕ) • w)))) ∂haar r).re := by
  obtain ⟨t,ht⟩ := shift_selection j (band_measurable i j h.meas) (band_integrable i j h)
  have he (u : Torus s) : square (proj i j (H u)) = ↑(band i j (H u)) :=
    square_proj i j hi (h.section_meas u) (h.integrable u) (h.unit u)
  exact ⟨t,by simp only [he,integral_complex_ofReal,Complex.ofReal_re]; exact ht⟩

theorem select_exact (h : Fibre.Data H) {n : ℕ}
    (he : eps n ≤ ∫ t, band i j (H t) ∂haar s) :
    ∃ t : Torus s, eps n ≤
      (∫ w : Torus r, square (proj i j (H (t + j.torus ((6 : ℕ) • w)))) ∂haar r).re := by
  obtain ⟨t,ht⟩ := select_mean i j hi h
  exact ⟨t,he.trans ht⟩

theorem select (h : Fibre.Data H) {n : ℕ}
    (he : eps n ≤ ∫ t, band i j (H t) ∂haar s) :
    ∃ t : Torus s, eps (n+1) ≤
      (∫ w : Torus r, square (proj i j (H (t + j.torus ((6 : ℕ) • w)))) ∂haar r).re := by
  refine select_exact i j hi h (le_trans ?_ he)
  unfold eps
  gcongr
  · norm_num
  · exact Nat.le_succ _

#print axioms band_integrable
#print axioms select_mean
#print axioms select_exact
#print axioms select
end Cyclic.Sharp.Flat
