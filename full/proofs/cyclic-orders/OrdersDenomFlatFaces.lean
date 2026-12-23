import OrdersDenomFlatDefs

/-! Averaging one direction separates the two parallel face means.
Independence follows by translating the step and using Fubini. -/

noncomputable section
namespace Cyclic.Orders.Toral
open MeasureTheory Sharp Finset
open Coord (Vertex affine)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {X : Type} [AddCommGroup X] [MeasurableSpace X] {s : ℕ}

namespace Flat
variable [MeasurableAdd₂ X] (m : Measure X) [IsProbabilityMeasure m] [m.IsAddLeftInvariant]

lemma update (i : Fin s) (f : Args s X → ℂ) (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    (∫ h, ∫ t, f (Function.update h i t) ∂m ∂law m s) = ∫ h, f h ∂law m s := by
  have he (h : Args s X) (t : X) :
      Function.update h i (h i + t) = h + Pi.single i t := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    simp [hj]
  have hv : Measurable (fun z : Args s X × X => z.1 + Pi.single i z.2) := by
    apply measurable_pi_lambda
    intro j
    simp only [Pi.add_apply,Pi.single_apply]
    split
    · exact ((measurable_pi_apply j).comp measurable_fst).add measurable_snd
    exact ((measurable_pi_apply j).comp measurable_fst).add measurable_const
  have hi : Integrable (Function.uncurry (fun h t => f (h + Pi.single i t)))
      ((law m s).prod m) :=
    Integrable.of_bound (hf.comp hv).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun _ => hb _)
  calc
    _ = ∫ h, ∫ t, f (h + Pi.single i t) ∂m ∂law m s := by
      apply integral_congr_ae
      filter_upwards with h
      rw [← integral_add_left_eq_self (fun t => f (Function.update h i t)) (h i)]
      simp only [he]
    _ = _ := by
      rw [integral_integral_swap hi]
      simp only [integral_add_right_eq_self,integral_const,probReal_univ,one_smul]

lemma pair (f g : X → ℂ) (hf : Measurable f) (hg : Measurable g)
    (hb : ∀ x, ‖f x‖ ≤ 1) (hc : ∀ x, ‖g x‖ ≤ 1) :
    (∫ t, ∫ x, f x * conj (g (x+t)) ∂m ∂m) =
      (∫ x, f x ∂m) * conj (∫ y, g y ∂m) := by
  have he : Measurable (fun z : X × X => f z.2 * conj (g (z.2+z.1))) :=
    (hf.comp measurable_snd).mul
      (Complex.continuous_conj.measurable.comp (hg.comp (measurable_snd.add measurable_fst)))
  have hi : Integrable (Function.uncurry (fun t x => f x * conj (g (x+t)))) (m.prod m) := by
    apply Integrable.of_bound he.aestronglyMeasurable 1
    apply Filter.Eventually.of_forall
    intro z
    change ‖f z.2 * conj (g (z.2+z.1))‖ ≤ 1
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_one₀ (hb _) (norm_nonneg _) (hc _)
  rw [integral_integral_swap hi]
  simp only [integral_const_mul,integral_conj,integral_add_left_eq_self,integral_mul_const]

variable (i : Fin s) {F : Vertex s → X → ℂ}

def faceMean (F : Vertex s → X → ℂ) (h : Args s X) :=
  ∫ x, Gowers.face i F h x ∂m

omit [m.IsAddLeftInvariant] in
theorem faceMean_meas (hF : ∀ w, Measurable (F w)) : Measurable (faceMean m i F) :=
  (face_meas hF i).stronglyMeasurable.integral_prod_right.measurable

omit [MeasurableAdd₂ X] [m.IsAddLeftInvariant] in
theorem faceMean_bound (hb : ∀ w x, ‖F w x‖ ≤ 1) (h : Args s X) :
    ‖faceMean m i F h‖ ≤ 1 := unit_integral (face_unit hb i h)

theorem mixed_pair (hF : ∀ w, Measurable (F w)) (hb : ∀ w x, ‖F w x‖ ≤ 1) :
    mixed m s F = ∫ h, faceMean m i F h * conj (faceMean m i (fun w => F (insert i w)) h)
      ∂law m s := by
  unfold mixed
  rw [← update m i _ (mean_meas m hF) (mean_unit m hb)]
  apply integral_congr_ae
  filter_upwards with h
  simp only [Gowers.cube_split]
  exact pair m _ _ (face_meas hF i).of_uncurry_left
    (face_meas (F := fun w => F (insert i w)) (fun w => hF _) i).of_uncurry_left
    (face_unit hb i h)
    (face_unit (F := fun w => F (insert i w)) (fun w => hb _) i h)

#print axioms update
#print axioms mixed_pair
end Flat
end Cyclic.Orders.Toral
end
