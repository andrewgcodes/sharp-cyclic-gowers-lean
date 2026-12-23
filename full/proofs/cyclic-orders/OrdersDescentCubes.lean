import OrdersDescentApprox
import OrdersGowersStable

/-! Transfer to the finite torus quotient. On a nonmetrizable compact group we
only use measurable translations. The mean over the base is measurable in
the completion of the step law by uniform approximation. -/
noncomputable section
namespace Cyclic.Orders.Toral
open MeasureTheory Sharp Filter
open scoped Classical
set_option autoImplicit false
variable {X : Type} [AddCommGroup X] [TopologicalSpace X] [MeasurableSpace X]
  {d s : ℕ} {f : X → ℂ} {F : Torus d → ℂ} {π : X →ₜ+ Torus d}

namespace Dual
variable (m : Measure X)

lemma pull_mean (hp : MeasurePreserving π m (haar d)) (hF : Measurable F)
    (a : Args s X) :
    (∫ x, derivs (F ∘ π) a x ∂m) =
      ∫ y, derivs F (fun i => π (a i)) y ∂haar d := by
  rw [← hp.map_eq,
    integral_map hp.measurable.aemeasurable (derivs_section hF _).aestronglyMeasurable]
  simp only [derivs, Gowers.cube, Function.comp_apply, Gowers.vertex, map_add, map_sum]

lemma pull_avg [IsProbabilityMeasure m] (hp : MeasurePreserving π m (haar d)) (hF : Measurable F)
    (s : ℕ) : avg m s (F ∘ π) = avg (haar d) s F := by
  let g := fun a : Args s (Torus d) => ∫ y, derivs F a y ∂haar d
  have hg : Measurable g :=
    ((derivs_measurable s hF).stronglyMeasurable.integral_prod_right (ν := haar d)).measurable
  have ha : MeasurePreserving (fun a : Args s X => fun i => π (a i)) (law m s)
      (law (haar d) s) :=
    measurePreserving_pi (fun _ => m) (fun _ => haar d) (f := fun _ => π) (fun _ => hp)
  change (∫ a : Args s X, ∫ x, derivs (F ∘ π) a x ∂m ∂law m s) = ∫ a, g a ∂law (haar d) s
  simp only [pull_mean m hp hF]
  rw [← ha.map_eq, integral_map ha.measurable.aemeasurable hg.aestronglyMeasurable]

end Dual

variable [IsTopologicalAddGroup X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [BorelSpace X] (m : Measure X) [IsProbabilityMeasure m] [m.WeaklyRegular]

theorem torus_approx_l1 (hf : AEStronglyMeasurable f m) (hb : ∀ᵐ x ∂m, ‖f x‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d, ∃ π : X →ₜ+ Torus d, Function.Surjective π ∧ ∃ F : Torus d → ℂ,
      Continuous F ∧ (∀ y, ‖F y‖ ≤ 1) ∧ (∫ x, ‖f x - F (π x)‖ ∂m) ≤ ε := by
  have hi := Integrable.of_bound hf 1 hb
  obtain ⟨u,hu,hiu⟩ := hi.exists_boundedContinuous_integral_sub_le (half_pos hε)
  let g := fun x => Coord.clip (u x)
  obtain ⟨d,π,hπ,F,hF,hbF,he⟩ := torus_approx g
    (Assembly.clip_continuous.comp u.continuous) (fun _ => Coord.norm_clip _) (half_pos hε)
  refine ⟨d,π,hπ,F,hF,hbF,?_⟩
  have hμ := (hi.sub hiu).norm
  refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (hμ.add (integrable_const (ε/2))) ?_) ?_
  · filter_upwards [hb] with x hx
    have hclip : ‖f x - g x‖ ≤ ‖f x - u x‖ := by
      simpa only [g, Coord.clip_eq hx] using Coord.clip_contract (f x) (u x)
    exact (norm_sub_le_norm_sub_add_norm_sub _ (g x) _).trans (add_le_add hclip (he x))
  · simp only [Pi.add_apply]
    rw [integral_add hμ (integrable_const _), integral_const, probReal_univ, one_smul]
    exact (add_le_add hu le_rfl).trans_eq (add_halves _)

variable [m.IsAddLeftInvariant]

theorem compact_mean_integrable (s : ℕ)
    (hf : AEStronglyMeasurable f m) (hb : ∀ᵐ x ∂m, ‖f x‖ ≤ 1) :
    Integrable (fun a : Args s X => ∫ x, derivs f a x ∂m) (law m s) := by
  obtain ⟨g,hg,hgb,he⟩ := unit_representative hf hb
  have hmean (a : Args s X) : (∫ x, derivs f a x ∂m) = ∫ x, derivs g a x ∂m :=
    integral_congr_ae (derivs_congr m a he)
  simp only [hmean]
  refine Integrable.of_bound (AEMeasurable.aestronglyMeasurable ?_) 1
    (Eventually.of_forall fun a => unit_integral (derivs_unit hgb a))
  apply aemeasurable_of_unif_approx
  intro ε hε
  obtain ⟨d,π,hπ,F,hF,hbF,hl⟩ := torus_approx_l1 m hg.aestronglyMeasurable
    (Eventually.of_forall hgb) (div_pos hε (show 0 < (2:ℝ)^s by positivity))
  have hp := Dual.push m (Dual.total_of_surj π hπ)
  refine ⟨fun a => ∫ x, derivs (F ∘ π) a x ∂m, ?_, Eventually.of_forall fun a => ?_⟩
  · simp only [Dual.pull_mean m hp hF.measurable]
    exact (((derivs_measurable s hF.measurable).stronglyMeasurable.integral_prod_right
      (ν := haar d)).measurable.comp
      (measurable_pi_lambda _ (fun i => hp.measurable.comp (measurable_pi_apply i)))).aemeasurable
  · rw [dist_comm, dist_eq_norm]
    exact (mean_derivs_dist m hg (hF.measurable.comp hp.measurable) hgb
      (fun x => hbF (π x)) a).trans ((le_div_iff₀' (by positivity)).mp hl)

#print axioms Dual.pull_avg
#print axioms torus_approx_l1
#print axioms compact_mean_integrable
end Cyclic.Orders.Toral
end
