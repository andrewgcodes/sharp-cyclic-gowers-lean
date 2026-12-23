import OrdersDenomFlatDefs
import OrdersShortProduct

/-! Decompose the mixed cube law by the finite coordinates of all
directions and the base. The remaining directions and base are
integrated against their original probability law. -/

noncomputable section
namespace Cyclic.Orders.Toral
open MeasureTheory Sharp Finset
open Coord (Vertex affine)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {X : Type} [AddCommGroup X] [MeasurableSpace X] {s : ℕ}

open scoped FiniteFactor
variable {B : Type} [Fintype B] [AddCommGroup B] [MeasurableSpace B]
  [MeasurableSingletonClass B]

namespace Flat
variable [MeasurableAdd₂ X] {F : Vertex s → X × B → ℂ}

omit [AddCommGroup X] [MeasurableAdd₂ X] in
lemma join_integral (m : Measure X) [IsProbabilityMeasure m]
    (f : Args s (X × B) → ℂ) (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    (∫ h, f h ∂law (m.prod (finiteHaar B)) s) =
      𝔼 b : Args s B, ∫ h, f (Sampling.join b h) ∂law m s := by
  have hp := Sampling.join_preserving m (finiteHaar B) s
  have hi : Integrable (fun p : Args s B × Args s X => f (Sampling.join p.1 p.2))
      ((law (finiteHaar B) s).prod (law m s)) :=
    Integrable.of_bound (hf.comp hp.measurable).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun _ => hb _)
  rw [← hp.map_eq,integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable]
  refine (integral_prod _ hi).trans ?_
  rw [law_finiteHaar,integral_finiteHaar_complex]

lemma base_integral (m : Measure X) [IsProbabilityMeasure m]
    (hF : ∀ w, Measurable (F w)) (hb : ∀ w z, ‖F w z‖ ≤ 1) (b : Args s B) (h : Args s X) :
    (∫ z, Gowers.cube F (Sampling.join b h) z ∂m.prod (finiteHaar B)) =
      𝔼 y : B, ∫ x, Gowers.cube F (Sampling.join b h) (x,y) ∂m := by
  have hi : Integrable (Gowers.cube F (Sampling.join b h)) (m.prod (finiteHaar B)) :=
    Integrable.of_bound (cube_meas hF).of_uncurry_left.aestronglyMeasurable 1
      (Filter.Eventually.of_forall (cube_unit hb _))
  rw [integral_prod_symm _ hi,integral_finiteHaar_complex]

lemma base_swap (m : Measure X) [IsProbabilityMeasure m]
    (hF : ∀ w, Measurable (F w)) (hb : ∀ w z, ‖F w z‖ ≤ 1) (b : Args s B) :
    (∫ h, ∫ z, Gowers.cube F (Sampling.join b h) z ∂m.prod (finiteHaar B) ∂law m s) =
      𝔼 y : B, ∫ h, ∫ x, Gowers.cube F (Sampling.join b h) (x,y) ∂m ∂law m s := by
  have hjoin : Measurable (Sampling.join (X:=X) b) :=
    measurable_pi_lambda _ fun j => (measurable_pi_apply j).prodMk measurable_const
  have hi (y : B) : Integrable
      (fun h => ∫ x, Gowers.cube F (Sampling.join b h) (x,y) ∂m) (law m s) := by
    have hfun : Measurable (fun p : Args s X × X =>
        Gowers.cube F (Sampling.join b p.1) (p.2,y)) :=
      (cube_meas hF).comp
        ((hjoin.comp measurable_fst).prodMk (measurable_snd.prodMk measurable_const))
    apply Integrable.of_bound hfun.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun h => unit_integral (fun _ => cube_unit hb _ _)
  simp_rw [base_integral m hF hb b]
  simp only [Fintype.expect_eq_sum_div_card]
  rw [integral_div,integral_finsetSum _ (fun y _ => hi y)]

end Flat

theorem mixed_prod [MeasurableAdd₂ X] (m : Measure X) [IsProbabilityMeasure m] (s : ℕ)
    (F : Vertex s → X × B → ℂ) (hF : ∀ w, Measurable (F w)) (hb : ∀ w z, ‖F w z‖ ≤ 1) :
    mixed (m.prod (finiteHaar B)) s F =
      𝔼 b : Args s B, 𝔼 y : B, ∫ h, ∫ x, ∏ w : Vertex s,
        Gowers.twist w.card (F w (affine x h w,affine y b w)) ∂m ∂law m s := by
  unfold mixed
  rw [Flat.join_integral m _ (Flat.mean_meas _ hF) (Flat.mean_unit _ hb)]
  refine expect_congr rfl fun b _ => ?_
  rw [Flat.base_swap m hF hb b]
  refine expect_congr rfl fun y _ => ?_
  apply integral_congr_ae
  filter_upwards with h
  apply integral_congr_ae
  filter_upwards with x
  unfold Gowers.cube
  refine prod_congr rfl fun w _ => ?_
  have he : Gowers.vertex (Sampling.join b h) (x,y) w = (affine x h w,affine y b w) := by
    ext <;> simp [Gowers.vertex,affine,Sampling.join,Prod.fst_sum,Prod.snd_sum]
  rw [he]

theorem mixed_product {d : ℕ} (s : ℕ) (F : Vertex s → Torus d × B → ℂ)
    (hF : ∀ w, Measurable (F w)) (hb : ∀ w z, ‖F w z‖ ≤ 1) :
    mixed ((haar d).prod (finiteHaar B)) s F =
      𝔼 b : Args s B, 𝔼 y : B, ∫ h, ∫ x, ∏ w : Vertex s,
        Gowers.twist w.card (F w (affine x h w,affine y b w)) ∂haar d ∂law (haar d) s :=
  mixed_prod (haar d) s F hF hb

#print axioms mixed_prod
#print axioms mixed_product
end Cyclic.Orders.Toral
end
