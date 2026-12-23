import SharpPartnersStarDefs

noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical ENNReal
namespace Cyclic.Sharp.Star
open Euclid (Four Three Coupling omit1 omit2 omit3 omit4)
set_option autoImplicit false

namespace Change
variable {G Y : Type} [MeasurableSpace G] [MeasurableSpace Y]

def front (f : G × G → G × G) (z : G × G × Y) :=
  ((f (z.1,z.2.1)).1,(f (z.1,z.2.1)).2,z.2.2)

lemma front_preserving {m : Measure G} [SFinite m] {f : G × G → G × G}
    (h : MeasurePreserving f (m.prod m) (m.prod m)) (u : Measure Y) [SFinite u] :
    MeasurePreserving (front f) (m.prod (m.prod u)) (m.prod (m.prod u)) :=
  (measurePreserving_prodAssoc m m u).comp
    ((h.prod (MeasurePreserving.id u)).comp
      ((measurePreserving_prodAssoc m m u).symm MeasurableEquiv.prodAssoc))

def on2 (f : G × G → G × G) (z : Param G) : Param G :=
  ((f (z.1,z.2.2.1)).1,z.2.1,(f (z.1,z.2.2.1)).2,z.2.2.2)

def on3 (f : G × G → G × G) (z : Param G) : Param G :=
  ((f (z.1,z.2.2.2.1)).1,z.2.1,z.2.2.1,(f (z.1,z.2.2.2.1)).2,z.2.2.2.2)

def on4 (f : G × G → G × G) (z : Param G) : Param G :=
  ((f (z.1,z.2.2.2.2)).1,z.2.1,z.2.2.1,z.2.2.2.1,(f (z.1,z.2.2.2.2)).2)

variable {m : Measure G} [SFinite m] {f : G × G → G × G}

lemma on2_preserving (h : MeasurePreserving f (m.prod m) (m.prod m)) :
    MeasurePreserving (on2 f) (law m) (law m) := by
  have e := (MeasurePreserving.id m).prod
    (front_preserving (Measure.measurePreserving_swap (μ := m) (ν := m)) (m.prod m))
  exact e.comp ((front_preserving h (m.prod (m.prod m))).comp e)

lemma on3_preserving (h : MeasurePreserving f (m.prod m) (m.prod m)) :
    MeasurePreserving (on3 f) (law m) (law m) := by
  have e := (MeasurePreserving.id m).prod ((MeasurePreserving.id m).prod
    (front_preserving (Measure.measurePreserving_swap (μ := m) (ν := m)) m))
  exact e.comp ((on2_preserving h).comp e)

lemma on4_preserving (h : MeasurePreserving f (m.prod m) (m.prod m)) :
    MeasurePreserving (on4 f) (law m) (law m) := by
  have e := (MeasurePreserving.id m).prod ((MeasurePreserving.id m).prod
    ((MeasurePreserving.id m).prod (Measure.measurePreserving_swap (μ := m) (ν := m))))
  exact e.comp ((on3_preserving h).comp e)

variable [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G] [m.IsAddLeftInvariant]

def reverse (j : Bool) (z : G × G) := (z.1 + (if j then z.2 else 0),
  if j then -z.2 else z.2)

lemma reverse_preserving (m : Measure G) [SFinite m] [m.IsAddLeftInvariant] (j : Bool) :
    MeasurePreserving (reverse j) (m.prod m) (m.prod m) := by
  cases j
  · simpa only [show reverse (G:=G) false = id by ext <;> simp [reverse]] using
      (MeasurePreserving.id (m.prod m))
  · exact (measurePreserving_add_prod_neg m m).comp Measure.measurePreserving_swap

end Change

open Change

variable {G : Type} [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]

/-- Reflection of one edge at a time is the two-variable shear
(x,h) ↦ (x+h,-h). A separate negation invariance assumption is unnecessary. -/
theorem coords_preserving (m : Measure G) [SFinite m] [m.IsAddLeftInvariant] (j : Vertex) :
    MeasurePreserving (coords j) (law m) (law m) := by
  have r₁ := front_preserving (reverse_preserving m j.1) (m.prod (m.prod m))
  have r₂ := on2_preserving (reverse_preserving m j.2.1)
  have r₃ := on3_preserving (reverse_preserving m j.2.2.1)
  have r₄ := on4_preserving (reverse_preserving m j.2.2.2)
  have h := measurePreserving_prod_add m m
  have h₁ := front_preserving h (m.prod (m.prod m))
  exact (on4_preserving h).comp ((on3_preserving h).comp ((on2_preserving h).comp
    (h₁.comp (r₄.comp (r₃.comp (r₂.comp r₁))))))

#print axioms coords_preserving

end Cyclic.Sharp.Star
end
