import OrdersControlOperatorPairing

/-! Squared L² contraction for both conditional operators. -/
noncomputable section
namespace Cyclic.Orders.Nil.Pair
open MeasureTheory
open scoped ComplexConjugate
set_option autoImplicit false
variable {d : ℕ} {G : Model d}
  {π σ : (H G).Space → G.Space} {A B : G.Readout} {F : (H G).Space → ℂ}

lemma integral_norm_pull (hp : MeasurePreserving π (H G).haar G.haar) (A : G.Readout) :
    (∫ z, ‖A (π z)‖^2 ∂(H G).haar) = ∫ x, ‖A x‖^2 ∂G.haar := by
  rw [← hp.map_eq]
  exact (integral_map hp.measurable.aemeasurable
    (A.continuous.norm.pow 2).aestronglyMeasurable).symm

lemma integral_norm_self (A : G.Readout) :
    (∫ x, ‖A x‖^2 ∂G.haar) = ‖G.pairing A A‖ := by
  simp only [Model.pairing,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    integral_complex_ofReal,Complex.norm_real]
  exact (Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)).symm

theorem conditional_contraction (hπ : Lifts G (H G).haar π) (hσ : Lifts G (H G).haar σ)
    (hb : Conditional G (H G).haar π F B) (h : ∀ z, ‖F z‖ ≤ ‖A (σ z)‖) :
    (∫ x, ‖B x‖^2 ∂G.haar) ≤ ∫ y, ‖A y‖^2 ∂G.haar := by
  have hi : Integrable (fun z => ‖B (π z)‖^2) (H G).haar :=
    ((B.continuous.comp hπ.cont).norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun z => ‖A (σ z)‖^2) (H G).haar :=
    ((A.continuous.comp hσ.cont).norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have haux : (∫ x, ‖B x‖^2 ∂G.haar) ≤
      ∫ z, (‖B (π z)‖^2+‖A (σ z)‖^2)/2 ∂(H G).haar := by
    rw [integral_norm_self,hb B]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) ((hi.add hj).div_const 2)
      (Filter.Eventually.of_forall fun z => ?_))
    simp only [norm_mul,Complex.norm_conj]
    refine (mul_le_mul_of_nonneg_left (h z) (norm_nonneg _)).trans ?_
    nlinarith only [sq_nonneg (‖B (π z)‖-‖A (σ z)‖)]
  rw [integral_div,integral_add hi hj,integral_norm_pull hπ.mp B,integral_norm_pull hσ.mp A] at haux
  linarith

theorem forward_contraction (a : Vec d) {Ψ : (H G).Readout} (hΨ : ∀ z, ‖Ψ z‖ ≤ 1)
    (hb : Conditional G (H G).haar (fst G) (forward G a Ψ A) B) :
    (∫ x, ‖B x‖^2 ∂G.haar) ≤ ∫ y, ‖A y‖^2 ∂G.haar := by
  refine conditional_contraction (lifts_fst G) (lifts_translated G a) hb (fun z => ?_)
  rw [forward,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hΨ z)

theorem reverse_contraction (a : Vec d) {Ψ : (H G).Readout} (hΨ : ∀ z, ‖Ψ z‖ ≤ 1)
    (hb : Conditional G (H G).haar (translated G a) (reverse G Ψ A) B) :
    (∫ x, ‖B x‖^2 ∂G.haar) ≤ ∫ y, ‖A y‖^2 ∂G.haar := by
  refine conditional_contraction (lifts_translated G a) (lifts_fst G) hb (fun z => ?_)
  rw [reverse,norm_mul,Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) (hΨ z)

#print axioms forward_contraction
#print axioms reverse_contraction
end Cyclic.Orders.Nil.Pair
