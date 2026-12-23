import SharpPartnersConcentrationCore
import SharpPartnersReflect

noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical ENNReal
namespace Cyclic.Sharp.Star
open Euclid (Four Three Coupling omit1 omit2 omit3 omit4)
set_option autoImplicit false

variable {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
  [MeasurableSpace D]

def interchange (z : (A × B) × (C × D)) := ((z.1.1,z.2.1),z.1.2,z.2.2)

lemma interchange_law (a : Measure A) (b : Measure B) (c : Measure C) (d : Measure D)
    [SFinite a] [SFinite b] [SFinite c] [SFinite d] :
    MeasurePreserving interchange ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) := by
  have h₁ := measurePreserving_prodAssoc a b (c.prod d)
  have h₂ := (measurePreserving_prodAssoc b c d).symm MeasurableEquiv.prodAssoc
  have h₃ := (Measure.measurePreserving_swap (μ:=b) (ν:=c)).prod (MeasurePreserving.id d)
  have h₄ := measurePreserving_prodAssoc c b d
  have h₅ := (measurePreserving_prodAssoc a c (b.prod d)).symm MeasurableEquiv.prodAssoc
  exact h₅.comp (((MeasurePreserving.id a).prod (h₄.comp (h₃.comp h₂))).comp h₁)

variable {X G H : Type} [MeasurableSpace G] [MeasurableSpace H] [MeasurableSpace X]
  {m : Measure G} {τ : Measure H} {ρ : Measure X} [SFinite m] [SFinite τ]

instance law_sfinite (m : Measure G) [SFinite m] : SFinite (law m) := by unfold law; infer_instance

def zip (e : G × H → X) (z : Param G × Param H) : Param X :=
  (e (z.1.1,z.2.1), e (z.1.2.1,z.2.2.1), e (z.1.2.2.1,z.2.2.2.1),
    e (z.1.2.2.2.1,z.2.2.2.2.1),e (z.1.2.2.2.2,z.2.2.2.2.2))

theorem zip_law {e : G × H → X} (he : MeasurePreserving e (m.prod τ) ρ) :
    MeasurePreserving (zip e) ((law m).prod (law τ)) (law ρ) := by
  have h₂ := (he.prod he).comp (interchange_law m m τ τ)
  have h₃ := (he.prod h₂).comp (interchange_law m (m.prod m) τ (τ.prod τ))
  have h₄ := (he.prod h₃).comp
    (interchange_law m (m.prod (m.prod m)) τ (τ.prod (τ.prod τ)))
  exact (he.prod h₄).comp (interchange_law m (m.prod (m.prod (m.prod m)))
    τ (τ.prod (τ.prod (τ.prod τ))))

lemma zip_integral {e : G × H → X} (he : MeasurePreserving e (m.prod τ) ρ)
    {f : Param X → ℂ} (hi : Integrable f (law ρ)) :
    (∫ z, f z ∂law ρ) = ∫ x, ∫ y, f (zip e (x,y)) ∂law τ ∂law m := by
  have h := zip_law he
  have hm : AEStronglyMeasurable f (((law m).prod (law τ)).map (zip e)) := by
    rw [h.map_eq]; exact hi.aestronglyMeasurable
  have hh := (h.integrable_comp hi.aestronglyMeasurable).mpr hi
  rw [← h.map_eq,integral_map h.measurable.aemeasurable hm]
  exact integral_prod _ hh

variable [AddCommGroup G] [AddCommGroup H] [AddCommGroup X]

omit [MeasurableSpace G] [MeasurableSpace H] [MeasurableSpace X] in
theorem zip_point (e : G × H ≃+ X) (x : Param G) (y : Param H) (j : Vertex) :
    point j (zip e (x,y)) = e (point j x, point j y) := by
  have he (b : Bool) (g : G) (h : H) :
      (if b then e (g,h) else 0) = e ((if b then g else 0),if b then h else 0) := by
    cases b
    · exact (map_zero e).symm
    · rfl
  simp only [point,zip,he,← map_add,Prod.mk_add_mk]

def project (e : G × H ≃+ X) (x : X) := (e.symm x).1

def conditional (τ : Measure H) (e : G × H ≃+ X) (T : Param X → ℂ) (f : X → ℂ) (x : Param G) :=
  ∫ z, Reflect.integrand T (Reflect.same f) (zip e (x,z)) ∂law τ

def fibrePower (τ : Measure H) (e : G × H ≃+ X) (f : X → ℂ) (x : G) :=
  ∫ z, power f (e (x,z)) ∂τ

#print axioms zip_law
#print axioms zip_point

end Cyclic.Sharp.Star
end
