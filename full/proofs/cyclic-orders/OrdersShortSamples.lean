import OrdersShortSampleGrid
import OrdersShortFiniteHaar

/-! The finite factor is sampled exactly. Apply the sampling theorem
on the first factor to every section at once, and use the full finite
group as the second coordinate of the sampling homomorphism. -/
noncomputable section
namespace Cyclic.Orders.Toral
open MeasureTheory Finset Sharp
open scoped Classical ENNReal BigOperators
set_option autoImplicit false

variable {X B : Type} {J : ℕ}

namespace Sampling

def join (b : Args J B) (x : Args J X) : Args J (X × B) := fun j => (x j,b j)

def slice (S : Set (Args J (X × B))) (b : Args J B) : Set (Args J X) := (join b) ⁻¹' S

section
variable [MeasurableSpace X] [MeasurableSpace B]

theorem join_preserving (m : Measure X) (ν : Measure B) [IsProbabilityMeasure m]
    [IsProbabilityMeasure ν] (J : ℕ) :
    MeasurePreserving (Function.uncurry (join (J := J) (X := X) (B := B)))
      ((law ν J).prod (law m J)) (law (m.prod ν) J) := by
  have h := measurePreserving_arrowProdEquivProdArrow X B (Fin J) (fun _ => m) (fun _ => ν)
  exact (h.symm (MeasurableEquiv.arrowProdEquivProdArrow X B (Fin J))).comp
    Measure.measurePreserving_swap

lemma slice_measurable {S : Set (Args J (X × B))} (hs : MeasurableSet S) (b : Args J B) :
    MeasurableSet (slice S b) := by
  have hm : Measurable (join (X := X) b) :=
    measurable_pi_lambda _ (fun i => (measurable_pi_apply i).prodMk measurable_const)
  exact hm hs

theorem slice_mass [Fintype B] [Nonempty B] [MeasurableSingletonClass B]
    (m : Measure X) [IsProbabilityMeasure m] {S : Set (Args J (X × B))}
    (hs : MeasurableSet S) :
    (law (m.prod (finiteHaar B)) J).real S =
      𝔼 b : Args J B, (law m J).real (slice S b) := by
  have hp := join_preserving m (finiteHaar B) J
  let U : Set (Args J B × Args J X) := Function.uncurry join ⁻¹' S
  have hi : Integrable (U.indicator (1 : Args J B × Args J X → ℝ))
      ((law (finiteHaar B) J).prod (law m J)) :=
    (integrable_const (1:ℝ)).indicator (hp.measurable hs)
  unfold U at hi
  rw [← hp.measureReal_preimage hs.nullMeasurableSet,← integral_indicator_one (hp.measurable hs),
    integral_prod _ hi,
    law_finiteHaar,integral_finiteHaar]
  exact expect_congr rfl fun b _ => integral_indicator_one (slice_measurable hs b)
end

section
variable [AddCommGroup X] [AddCommGroup B] [Fintype B]
    {H : Type} [AddCommGroup H] [Fintype H]

def lift (i : H →+ X) (B : Type) [AddCommGroup B] : B × H →+ X × B :=
  AddMonoidHom.mk' (fun z => (i z.2,z.1)) (fun u v => Prod.ext (map_add i u.2 v.2) rfl)

omit [Fintype B] [Fintype H] in
lemma chunk_join (i : H →+ X) (t : Args J X) (a : Args J (B × H)) :
    chunk (lift i B) (join (0 : Args J B) t) a =
      join (fun j => (a j).1) (chunk i t (fun j => (a j).2)) := by
  funext j
  change (t j + i (a j).2, (0:B)+(a j).1) = (t j + i (a j).2,(a j).1)
  rw [zero_add]

theorem slice_probability (S : Set (Args J (X × B))) (i : H →+ X) (t : Args J X) :
    Cube.pr (fun a => chunk (lift i B) (join (0 : Args J B) t) a ∈ S) =
      𝔼 b : Args J B, Cube.pr (fun a => chunk i t a ∈ slice S b) := by
  let e : Args J (B × H) ≃ Args J B × Args J H :=
    Equiv.arrowProdEquivProdArrow (Fin J) (fun _ => B) (fun _ => H)
  let f := fun z : Args J B × Args J H =>
    if chunk i t z.2 ∈ slice S z.1 then (1:ℝ) else 0
  rw [Gowers.pr_expect]
  refine (Fintype.expect_equiv e _ f ?_).trans ?_
  · intro a
    rw [chunk_join]
    rfl
  · rw [← univ_product_univ,expect_product]
    exact expect_congr rfl fun b _ => (Gowers.pr_expect _).symm
end
end Sampling

theorem Samples.prod_finite [AddCommGroup X] [MeasurableSpace X] {m : Measure X}
    [IsProbabilityMeasure m] (h : Samples m) [AddCommGroup B] [Fintype B]
    [MeasurableSpace B] [MeasurableSingletonClass B] (ν : Measure B) [IsProbabilityMeasure ν]
    [ν.IsAddLeftInvariant] : Samples (m.prod ν) := by
  rw [eq_finiteHaar ν]
  intro J I _ S hs ε he
  let T := fun z : I × Args J B => Sampling.slice (S z.1) z.2
  obtain ⟨H,hH,hF,i,t,ht⟩ := h J T (fun z => Sampling.slice_measurable (hs _) z.2) ε he
  refine ⟨B × H,inferInstance,inferInstance,Sampling.lift i B,Sampling.join 0 t,?_⟩
  intro j
  rw [Sampling.slice_probability,Sampling.slice_mass m (hs j),← expect_sub_distrib]
  exact (abs_expect_le _ _).trans (expect_le univ_nonempty fun b _ => ht (j,b))

theorem samples_product (d : ℕ) (B : Type) [AddCommGroup B] [Fintype B]
    [MeasurableSpace B] [MeasurableSingletonClass B] :
    Samples ((haar d).prod (finiteHaar B)) :=
  (samples_haar d).prod_finite (finiteHaar B)

#print axioms Sampling.slice_mass
#print axioms samples_haar
#print axioms Samples.prod_finite
#print axioms samples_product
end Cyclic.Orders.Toral
end
