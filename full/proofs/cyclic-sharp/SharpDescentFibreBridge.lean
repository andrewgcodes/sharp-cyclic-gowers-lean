import SharpDescentFibre

/-! The selected Fourier mass gives exactly the mixed-test hypothesis
after one application of Fubini. -/
noncomputable section
namespace Cyclic.Sharp.Fibre
open MeasureTheory UnitAddTorus
open scoped Classical ComplexConjugate
set_option autoImplicit false

variable {d m t n : ℕ} {M : Mat d m} {H : Torus t → Ext M → ℂ}
    {q : TorusPair d → Ext M × Ext M} {E : TorusPair d → Prop} {γ : TorusPair d → Z t}

lemma Data.mixed_integrable (h : Data H) (hq : Measurable q) (hE : MeasurableSet {a | E a})
    (hγ : Measurable γ) :
    Integrable (fun p : Torus t × TorusPair d =>
      mixedR E γ (fun _ => 1) p.1 p.2 * S M H p.1 (q p.2)) ((haar t).prod (steps 2 d)) := by
  have hs : Measurable (fun p : Torus t × TorusPair d => S M H p.1 (q p.2)) :=
    h.S_measurable.comp (measurable_fst.prodMk (hq.comp measurable_snd))
  have he : Measurable (fun p : Torus t × TorusPair d => mixedR E γ (fun _ => 1) p.1 p.2) :=
    Mesh.mixedR_aux _ _ measurable_snd measurable_fst hE hγ measurable_const
  apply Integrable.of_bound (he.mul hs).aestronglyMeasurable 1
  apply Filter.Eventually.of_forall
  rintro ⟨z,a⟩
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_one₀ (Mixed.mixedR_unit E γ (fun _ => 1) (by simp) z a)
    (norm_nonneg _) (h.S_bound z _)

theorem Data.selected_integral (h : Data H) (hq : Measurable q)
    (hE : MeasurableSet {a | E a}) (hγ : Measurable γ)
    (hv : eps (2*n) ≤ (steps 2 d).real {a | E a})
    (hl : ∀ a, E a → eps (2*n) ≤ (mFourierCoeff (fun z => S M H z (q a)) (γ a)).re) :
    eps (4*n) ≤ ‖∫ z, ∫ a, mixedR E γ (fun _ => 1) z a * S M H z (q a)
      ∂steps 2 d ∂haar t‖ := by
  let J := fun z a => mixedR E γ (fun _ => 1) z a * S M H z (q a)
  have hi : Integrable (Function.uncurry J) ((haar t).prod (steps 2 d)) :=
    h.mixed_integrable hq hE hγ
  have he (a : TorusPair d) : ({a | E a} : Set _).indicator (fun _ => eps (2*n)) a ≤
      (∫ z, J z a ∂haar t).re := by
    by_cases ha : E a
    · rw [Set.indicator_of_mem (show a ∈ {a | E a} from ha)]
      simpa only [J,mixedR,ha,if_true,one_mul,coeff_integral,mFourier_neg] using hl a ha
    · simp [J,mixedR,ha]
  have ht : Integrable (fun a => ∫ z, J z a ∂haar t) (steps 2 d) := hi.integral_prod_right
  have hle := integral_mono ((integrable_const (eps (2*n))).indicator hE) ht.re he
  rw [integral_indicator_const _ hE,smul_eq_mul,integral_re ht] at hle
  change eps (4*n) ≤ ‖∫ z, ∫ a, J z a ∂steps 2 d ∂haar t‖
  rw [integral_integral_swap hi]
  have hδ : eps (4*n) = eps (2*n)*eps (2*n) := by
    rw [eps,eps,div_mul_div_comm,one_mul,← pow_add,show 4*n = 2*n+2*n by omega]
  rw [hδ]
  exact (mul_le_mul_of_nonneg_right hv (by unfold eps; positivity)).trans
    (hle.trans (Complex.re_le_norm _))

#print axioms Data.selected_integral

end Cyclic.Sharp.Fibre
