import SharpPartnersStarTrim

noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical ENNReal
namespace Cyclic.Sharp.Star
open Euclid (Four Three Coupling omit1 omit2 omit3 omit4)
set_option autoImplicit false

variable {G : Type} [MeasurableSpace G] {μ : Measure G}

def trans12 (t : Three G) := (t.2.1,t.1,t.2.2)
def trans23 (t : Three G) := (t.1,t.2.2,t.2.1)

lemma trans12_preserving (μ : Measure G) [SFinite μ] :
    MeasurePreserving trans12 (μ.prod (μ.prod μ)) (μ.prod (μ.prod μ)) :=
  Change.front_preserving Measure.measurePreserving_swap μ

lemma trans23_preserving (μ : Measure G) [SFinite μ] :
    MeasurePreserving trans23 (μ.prod (μ.prod μ)) (μ.prod (μ.prod μ)) :=
  (MeasurePreserving.id μ).prod Measure.measurePreserving_swap

variable [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
  {m : Measure G} [SFinite m] [m.IsAddLeftInvariant] {p : G → ℝ}

omit [MeasurableNeg G] in
@[fun_prop] lemma measurable_face : Measurable (face (G:=G)) := by unfold face; fun_prop

omit [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G] in
lemma face_zero (z : Param G) :
    (face z).1 - (face z).2.1 - (face z).2.2.1 + (face z).2.2.2 = 0 := by
  simp only [face]
  abel

/-- After permuting its slots, the first three coordinates of the star
have the product law, multiplied by the mass of the last two slots. -/
lemma marginal (hp : Base m p) {ρ : Measure (Param G)}
    (j : Vertex) (hρ : ρ ≤ density (law m) (w p j))
    (f : Four G → Three G) (hf : Measurable f)
    (σ : Three G → Three G)
    (hs : MeasurePreserving σ ((density m p).prod ((density m p).prod (density m p)))
      ((density m p).prod ((density m p).prod (density m p))))
    (he : f ∘ face = σ ∘ (first3 ∘ coords j)) :
    (ρ.map face).map f ≤ (density m p).prod ((density m p).prod (density m p)) := by
  let _ := hp.finite
  have h₃ : Measurable (first3 (G:=G)) := by unfold first3; fun_prop
  have h := Measure.map_mono hρ (measurable_coords j)
  rw [star_law hp.meas hp.nn j] at h
  rw [Measure.map_map hf measurable_face,he,
    ← Measure.map_map hs.measurable (h₃.comp (measurable_coords j)),
    ← Measure.map_map h₃ (measurable_coords j)]
  exact (Measure.map_mono ((Measure.map_mono h h₃).trans (first3_map hp.mass))
    hs.measurable).trans_eq hs.map_eq

variable {ρ : Measure (Param G)}

theorem marginal1 (hp : Base m p) (hρ : ρ ≤ density (law m) (w p diagonal)) :
    (ρ.map face).map omit1 ≤ (density m p).prod ((density m p).prod (density m p)) := by
  let _ := hp.finite
  have s₁ := trans12_preserving (density m p)
  have s₂ := trans23_preserving (density m p)
  apply marginal hp diagonal hρ omit1 Euclid.measurable_omit1 _ (s₁.comp (s₂.comp s₁))
  funext z
  simp [omit1,face,trans12,trans23,first3,coords,point]
  abel

theorem marginal2 (hp : Base m p) (hρ : ρ ≤ density (law m) (w p north)) :
    (ρ.map face).map omit2 ≤ (density m p).prod ((density m p).prod (density m p)) := by
  let _ := hp.finite
  have s₁ := trans12_preserving (density m p)
  have s₂ := trans23_preserving (density m p)
  apply marginal hp north hρ omit2 Euclid.measurable_omit2 _ (s₁.comp s₂)
  funext z
  simp [omit2,face,trans12,trans23,first3,coords,point]
  abel

theorem marginal3 (hp : Base m p) (hρ : ρ ≤ density (law m) (w p east)) :
    (ρ.map face).map omit3 ≤ (density m p).prod ((density m p).prod (density m p)) := by
  let _ := hp.finite
  apply marginal hp east hρ omit3 Euclid.measurable_omit3 _
    (trans12_preserving (density m p))
  funext z
  simp [omit3,face,trans12,first3,coords,point]

theorem marginal4 (hp : Base m p) (hρ : ρ ≤ density (law m) (w p root)) :
    (ρ.map face).map omit4 ≤ (density m p).prod ((density m p).prod (density m p)) := by
  apply marginal hp root hρ omit4 Euclid.measurable_omit4 _ (MeasurePreserving.id _)
  funext z
  simp [omit4,face,first3,coords,point]

#print axioms marginal1
#print axioms marginal2
#print axioms marginal3
#print axioms marginal4

end Cyclic.Sharp.Star
end
