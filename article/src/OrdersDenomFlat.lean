import OrdersDenomFlatProduct
import OrdersDenomFlatFaces

/-! Haar Cauchy--Schwarz at the marked vertex. Reflect the lower
face successively in every direction. The final array is constant
at the input function from the empty vertex. -/

noncomputable section
namespace Cyclic.Orders.Toral
open MeasureTheory Sharp Finset
open Coord (Vertex affine)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {X : Type} [AddCommGroup X] [MeasurableSpace X] {s : ℕ}

namespace Flat
variable [MeasurableAdd₂ X] (m : Measure X) [IsProbabilityMeasure m] [m.IsAddLeftInvariant]
  (i : Fin s) {F : Vertex s → X → ℂ}

lemma reflect (hF : ∀ w, Measurable (F w)) (hb : ∀ w x, ‖F w x‖ ≤ 1) :
    ‖mixed m s (fun w => F (w.erase i))‖ =
      ∫ h, ‖faceMean m i F h‖^2 ∂law m s := by
  rw [mixed_pair m i (fun w => hF (w.erase i)) (fun w => hb _)]
  simp only [faceMean,Gowers.face_erase_insert,Gowers.face_erase,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,integral_complex_ofReal,Complex.norm_real]
  exact Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)

theorem reflect_le (hF : ∀ w, Measurable (F w)) (hb : ∀ w x, ‖F w x‖ ≤ 1) :
    ‖mixed m s F‖^2 ≤ ‖mixed m s (fun w => F (w.erase i))‖ := by
  let A := faceMean m i F
  let B := faceMean m i (fun w => F (insert i w))
  have hA : Measurable A := faceMean_meas m i hF
  have hB : Measurable B := faceMean_meas m i (fun w => hF _)
  have hA₁ (h) : ‖A h‖ ≤ 1 := faceMean_bound m i hb h
  have hB₁ (h) : ‖B h‖ ≤ 1 := faceMean_bound m i (F := fun w => F (insert i w))
    (fun w => hb _) h
  have hle (h) : ‖A h * conj (B h)‖ ≤ ‖A h‖ := by
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_of_le_one_right (norm_nonneg _) (hB₁ h)
  have hi : Integrable (fun h => A h * conj (B h)) (law m s) :=
    Integrable.of_bound (hA.mul (Complex.continuous_conj.measurable.comp hB)).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun h => (hle h).trans (hA₁ h))
  have hj : Integrable (fun h => ‖A h‖^2) (law m s) := by
    apply Integrable.of_bound (hA.norm.pow_const (2:ℕ)).aestronglyMeasurable 1
    apply Filter.Eventually.of_forall
    intro h
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (norm_nonneg _) (hA₁ h)
  rw [mixed_pair m i hF hb,reflect m i hF hb]
  exact MatrixCoeff.norm_mean_sq (by simp) hi hj
    (fun h => pow_le_pow_left₀ (norm_nonneg _) (hle h) 2)

theorem iterate (S : Finset (Fin s)) (hF : ∀ w, Measurable (F w))
    (hb : ∀ w x, ‖F w x‖ ≤ 1) :
    ‖mixed m s F‖^(2^S.card) ≤ ‖mixed m s (fun w => F (w \ S))‖ := by
  induction S using Finset.induction_on generalizing F with
  | empty => simp
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi,pow_succ',pow_mul]
    refine (pow_le_pow_left₀ (sq_nonneg _) (reflect_le m i hF hb) _).trans ?_
    have he (w : Vertex s) : (w \ S).erase i = w \ insert i S := by
      ext j
      simp only [mem_erase,mem_sdiff,mem_insert]
      tauto
    simpa only [he] using ih (F := fun w => F (w.erase i))
      (fun w => hF _) (fun w => hb _)

end Flat

theorem mixed_marked [MeasurableAdd₂ X] (m : Measure X) [IsProbabilityMeasure m]
    [m.IsAddLeftInvariant] (s : ℕ) (F : Vertex s → X → ℂ)
    (hF : ∀ w, Measurable (F w)) (hb : ∀ w x, ‖F w x‖ ≤ 1) :
    ‖mixed m s F‖^(2^s) ≤ ‖avg m s (F ∅)‖ := by
  have he (w : Vertex s) : w \ univ = ∅ := by ext; simp
  simpa only [card_univ,Fintype.card_fin,he,mixed,avg] using
    Flat.iterate m univ hF hb

#print axioms mixed_marked
#print axioms mixed_product
end Cyclic.Orders.Toral
end
