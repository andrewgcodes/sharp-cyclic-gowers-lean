import SharpPartnersStarHaar
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical ENNReal
namespace Cyclic.Sharp.Star
open Euclid (Four Three Coupling omit1 omit2 omit3 omit4)
set_option autoImplicit false

variable {X Y G : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace G]
  {m : Measure G} {μ : Measure G} {p : G → ℝ}

lemma density_mass {m : Measure X} {p : X → ℝ} (hi : Integrable p m) (hp : ∀ x, 0 ≤ p x) :
    density m p Set.univ = ENNReal.ofReal (∫ x, p x ∂m) := by
  rw [density,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp)]

lemma density_map {m : Measure X} {n : Measure Y} {f : X → Y} {g : Y → ℝ}
    (hf : MeasurePreserving f m n) (hg : Measurable g) :
    (density m (g ∘ f)).map f = density n g := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hf.measurable hs,density,density,withDensity_apply _ (hf.measurable hs),
    withDensity_apply _ hs,← lintegral_indicator (hf.measurable hs),← lintegral_indicator hs]
  have hm := hf.lintegral_comp (hg.ennreal_ofReal.indicator hs)
  simpa only [Set.indicator,Set.mem_preimage,Function.comp_apply] using hm

lemma law_density [SFinite m] (hm : Measurable p) (hp : ∀ x, 0 ≤ p x) :
    density (law m) (product p) = law (density m p) := by
  have h := hm.ennreal_ofReal
  unfold density law
  rw [prod_withDensity h h,prod_withDensity h (by fun_prop),prod_withDensity h (by fun_prop),
    prod_withDensity h (by fun_prop)]
  simp only [product,ENNReal.ofReal_mul (hp _)]

lemma first3_map [SFinite μ] (hm : μ Set.univ ≤ 1) :
    (law μ).map first3 ≤ μ.prod (μ.prod μ) := by
  let e : Param G → Three G × G × G := fun z => (first3 z,z.2.2.2)
  have he : MeasurePreserving e (law μ) ((μ.prod (μ.prod μ)).prod (μ.prod μ)) :=
    ((measurePreserving_prodAssoc μ (μ.prod μ) (μ.prod μ)).symm MeasurableEquiv.prodAssoc).comp
      ((MeasurePreserving.id μ).prod
        ((measurePreserving_prodAssoc μ μ (μ.prod μ)).symm MeasurableEquiv.prodAssoc))
  rw [show first3 = Prod.fst ∘ e from rfl,← Measure.map_map measurable_fst he.measurable,
    he.map_eq,Measure.map_fst_prod]
  have h : (μ.prod μ) Set.univ ≤ 1 := by
    rw [← Set.univ_prod_univ,Measure.prod_prod]
    exact mul_le_one₀ hm (by positivity) hm
  exact Measure.le_iff.mpr fun _ _ => mul_le_of_le_one_left (by positivity) h

lemma law_total [SFinite μ] (hm : μ Set.univ ≤ 1) : law μ Set.univ ≤ 1 := by
  have h : (μ.prod μ) Set.univ ≤ 1 := by
    rw [← Set.univ_prod_univ,Measure.prod_prod]
    exact mul_le_one₀ hm (by positivity) hm
  have hu := first3_map hm Set.univ
  rw [Measure.map_apply (show Measurable (first3 (G:=G)) by unfold first3; fun_prop)
    MeasurableSet.univ,Set.preimage_univ] at hu
  apply hu.trans
  rw [← Set.univ_prod_univ,Measure.prod_prod]
  exact mul_le_one₀ hm (by positivity) h

variable [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]

omit [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G] in
lemma product_nn (hp : ∀ x, 0 ≤ p x) (z : Param G) : 0 ≤ product p z :=
  mul_nonneg (hp _) (mul_nonneg (hp _) (mul_nonneg (hp _) (mul_nonneg (hp _) (hp _))))

omit [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G] in
lemma w_nn (hp : ∀ x, 0 ≤ p x) (j : Vertex) (z : Param G) : 0 ≤ w p j z :=
  product_nn hp _

@[local fun_prop] lemma measurable_branch {a b : X → Y} (c : Prop) [Decidable c]
    (ha : Measurable a) (hb : Measurable b) : Measurable (fun z => if c then a z else b z) := by
  by_cases h : c
  · simpa only [if_pos h] using ha
  · simpa only [if_neg h] using hb

@[fun_prop] lemma measurable_coords (j : Vertex) : Measurable (coords (G:=G) j) := by
  unfold coords point
  fun_prop

@[fun_prop] lemma measurable_w (hm : Measurable p) (j : Vertex) : Measurable (w p j) := by
  exact (show Measurable (product p) by unfold product; fun_prop).comp (measurable_coords _)

lemma star_law [SFinite m] [m.IsAddLeftInvariant] (hm : Measurable p) (hp : ∀ x, 0 ≤ p x)
    (j : Vertex) : (density (law m) (w p j)).map (coords j) = law (density m p) :=
  (density_map (coords_preserving m j) (g := product p)
    (by unfold product; fun_prop)).trans (law_density hm hp)

#print axioms star_law
#print axioms first3_map

end Cyclic.Sharp.Star
end
