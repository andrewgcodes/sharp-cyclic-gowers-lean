import OrdersGowersAverage

/-! Stability under replacement on a null set, and the L¹ error
estimate. The conditional version only uses measurability of single
translations, so it also applies to products with the product σ-algebra
when the topology is not second countable. -/
noncomputable section
namespace Cyclic.Orders.Toral
open MeasureTheory Sharp
open scoped Classical ComplexConjugate BigOperators ENNReal
set_option autoImplicit false
variable {X : Type} [AddCommGroup X] [MeasurableSpace X] {J t : ℕ}
variable {f g : X → ℂ} {F : Args J X → X → ℂ}

open Filter Finset

omit [AddCommGroup X] in
theorem unit_representative {m : Measure X} (hf : AEStronglyMeasurable f m)
    (hb : ∀ᵐ x ∂m, ‖f x‖ ≤ 1) : ∃ g : X → ℂ, Measurable g ∧ (∀ x, ‖g x‖ ≤ 1) ∧ f =ᵐ[m] g := by
  let g := hf.mk f
  have hg : Measurable g := hf.stronglyMeasurable_mk.measurable
  refine ⟨fun x => if ‖g x‖ ≤ 1 then g x else 0,?_,?_,?_⟩
  · exact hg.ite (measurableSet_le hg.norm measurable_const) measurable_const
  · intro x
    dsimp only
    split
    next h => exact h
    next => simp
  · filter_upwards [hb,hf.ae_eq_mk] with x hx he
    change f x = g x at he
    simp only [← he,if_pos hx]

omit [MeasurableSpace X] in
lemma derivs_dist (hb : ∀ x, ‖f x‖ ≤ 1) (hc : ∀ x, ‖g x‖ ≤ 1)
    (a : Args J X) (x : X) :
    ‖derivs f a x - derivs g a x‖ ≤
    ∑ w : Word J, ‖f (Gowers.vertex a x w) - g (Gowers.vertex a x w)‖ := by
  unfold derivs Gowers.cube
  apply le_trans (Sharp.prod_dist _ _ _
    (fun _ => by rw [Gowers.norm_twist]; exact hb _)
    (fun _ => by rw [Gowers.norm_twist]; exact hc _))
  refine sum_le_sum (fun w _ => ?_)
  unfold Gowers.twist
  split
  · exact le_rfl
  · rw [← map_sub,Complex.norm_conj]

section Translations
variable [MeasurableAdd X] (m : Measure X) [m.IsAddLeftInvariant]

theorem derivs_congr (a : Args J X) (h : f =ᵐ[m] g) :
    derivs f a =ᵐ[m] derivs g a := by
  have he : ∀ᵐ x ∂m, ∀ w : Word J,
      f (Gowers.vertex a x w) = g (Gowers.vertex a x w) :=
    ae_all_iff.mpr fun w =>
      (measurePreserving_add_right m (∑ j ∈ w, a j)).quasiMeasurePreserving.ae h
  filter_upwards [he] with x hx
  simp only [derivs,Gowers.cube,hx]

theorem avg_congr (J : ℕ) (h : f =ᵐ[m] g) : avg m J f = avg m J g :=
  integral_congr_ae (Eventually.of_forall fun a => integral_congr_ae (derivs_congr m a h))

variable [IsProbabilityMeasure m]

lemma derivs_section (hf : Measurable f) (a : Args J X) : Measurable (derivs f a) := by
  unfold derivs Gowers.cube
  apply Finset.measurable_fun_prod
  intro w _
  have hm := hf.comp (measurable_id.add_const (∑ j ∈ w, a j))
  unfold Gowers.twist
  split
  · exact hm
  · exact Complex.continuous_conj.measurable.comp hm

lemma mean_derivs_dist (hf : Measurable f) (hg : Measurable g)
    (hb : ∀ x, ‖f x‖ ≤ 1) (hc : ∀ x, ‖g x‖ ≤ 1) (a : Args J X) :
    ‖(∫ x, derivs f a x ∂m) - ∫ x, derivs g a x ∂m‖ ≤
      (2:ℝ)^J * ∫ x, ‖f x-g x‖ ∂m := by
  have hi : Integrable (fun x => ‖f x-g x‖) m := by
    apply Integrable.of_bound (hf.sub hg).norm.aestronglyMeasurable 2
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans ((add_le_add (hb _) (hc _)).trans_eq (by norm_num))
  let u (w : Word J) (x : X) := ‖f (Gowers.vertex a x w)-g (Gowers.vertex a x w)‖
  have hu (w : Word J) : Integrable (u w) m := hi.comp_add_right _
  have he (w : Word J) : (∫ x, u w x ∂m) = ∫ x, ‖f x-g x‖ ∂m :=
    integral_add_right_eq_self (fun x => ‖f x-g x‖) (∑ j ∈ w, a j)
  have hf' := Integrable.of_bound (μ := m) (derivs_section hf a).aestronglyMeasurable 1
    (Eventually.of_forall (derivs_unit hb a))
  have hg' := Integrable.of_bound (μ := m) (derivs_section hg a).aestronglyMeasurable 1
    (Eventually.of_forall (derivs_unit hc a))
  rw [← integral_sub hf' hg']
  apply (norm_integral_le_of_norm_le (integrable_finsetSum univ (fun w _ => hu w))
    (Eventually.of_forall (derivs_dist hb hc a))).trans_eq
  rw [integral_finsetSum _ (fun w _ => hu w)]
  simp [he,Word]

theorem avg_dist_ae_of_integrable (J : ℕ) (hf : AEStronglyMeasurable f m)
    (hg : AEStronglyMeasurable g m) (hb : ∀ᵐ x ∂m, ‖f x‖ ≤ 1) (hc : ∀ᵐ x ∂m, ‖g x‖ ≤ 1)
    (hif : Integrable (fun a : Args J X => ∫ x, derivs f a x ∂m) (law m J))
    (hig : Integrable (fun a : Args J X => ∫ x, derivs g a x ∂m) (law m J)) :
    ‖avg m J f - avg m J g‖ ≤ (2:ℝ)^J * ∫ x, ‖f x-g x‖ ∂m := by
  obtain ⟨F,hF,h₁,he⟩ := unit_representative hf hb
  obtain ⟨G,hG,h₂,hs⟩ := unit_representative hg hc
  change ‖(∫ a, ∫ x, derivs f a x ∂m ∂law m J) -
    (∫ a, ∫ x, derivs g a x ∂m ∂law m J)‖ ≤ _
  rw [← integral_sub hif hig]
  have hd : (∫ x, ‖f x-g x‖ ∂m) = ∫ x, ‖F x-G x‖ ∂m := by
    apply integral_congr_ae
    filter_upwards [he,hs] with x h1 h2
    rw [h1,h2]
  apply le_trans (norm_integral_le_of_norm_le_const
    (C := (2:ℝ)^J * ∫ x, ‖f x-g x‖ ∂m) _)
  · simp
  apply Eventually.of_forall
  intro a
  rw [integral_congr_ae (derivs_congr m a he),integral_congr_ae (derivs_congr m a hs),hd]
  exact mean_derivs_dist m hF hG h₁ h₂ a

end Translations

variable [MeasurableAdd₂ X] (m : Measure X) [IsProbabilityMeasure m] [m.IsAddLeftInvariant]

theorem avg_dist (J : ℕ) (hf : Measurable f) (hg : Measurable g)
    (hb : ∀ x, ‖f x‖ ≤ 1) (hc : ∀ x, ‖g x‖ ≤ 1) :
    ‖avg m J f - avg m J g‖ ≤ (2:ℝ)^J * ∫ x, ‖f x-g x‖ ∂m :=
  avg_dist_ae_of_integrable m J hf.aestronglyMeasurable hg.aestronglyMeasurable
    (Eventually.of_forall hb) (Eventually.of_forall hc)
    (mean_derivs_integrable m J hf hb) (mean_derivs_integrable m J hg hc)

theorem avg_dist_ae (J : ℕ) (hf : AEStronglyMeasurable f m)
    (hg : AEStronglyMeasurable g m) (hb : ∀ᵐ x ∂m, ‖f x‖ ≤ 1) (hc : ∀ᵐ x ∂m, ‖g x‖ ≤ 1) :
    ‖avg m J f - avg m J g‖ ≤ (2:ℝ)^J * ∫ x, ‖f x-g x‖ ∂m := by
  obtain ⟨F,hF,h₁,he⟩ := unit_representative hf hb
  obtain ⟨G,hG,h₂,hs⟩ := unit_representative hg hc
  have hd : (∫ x, ‖f x-g x‖ ∂m) = ∫ x, ‖F x-G x‖ ∂m := by
    apply integral_congr_ae
    filter_upwards [he,hs] with x h1 h2
    rw [h1,h2]
  rw [avg_congr m J he,avg_congr m J hs,hd]
  exact avg_dist m J hF hG h₁ h₂

#print axioms avg_congr
#print axioms avg_dist_ae_of_integrable
#print axioms avg_dist_ae

end Cyclic.Orders.Toral
end
