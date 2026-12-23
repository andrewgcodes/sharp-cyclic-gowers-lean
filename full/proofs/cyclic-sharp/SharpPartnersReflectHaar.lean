import SharpPartnersReflectSplit

noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical ENNReal ComplexConjugate Matrix
namespace Cyclic.Sharp.Reflect
open Euclid (Three Four)
open Cyclic.Sharp.Star (Param law)
set_option autoImplicit false

open Star.Change (front_preserving)
variable {G : Type} [MeasurableSpace G]

def shiftFirst (i : Fin 4) (z : Param G) : Param G := (z.1,dirs z i,others i z)

lemma shiftFirst_preserving (m : Measure G) [SFinite m] (i : Fin 4) :
    MeasurePreserving (shiftFirst i) (law m) (law m) := by
  have s := Measure.measurePreserving_swap (μ:=m) (ν:=m)
  have h₁ := (MeasurePreserving.id m).prod (front_preserving s (m.prod m))
  have h₂ := (MeasurePreserving.id m).prod ((MeasurePreserving.id m).prod (front_preserving s m))
  have h₃ := (MeasurePreserving.id m).prod ((MeasurePreserving.id m).prod
    ((MeasurePreserving.id m).prod s))
  fin_cases i
  · exact MeasurePreserving.id _
  · exact h₁
  · exact h₁.comp h₂
  · exact h₁.comp (h₂.comp h₃)

def shared (m : Measure G) := m.prod (m.prod m)
def splitLaw (m : Measure G) := (m.prod m).prod (shared m)

variable [AddCommGroup G] [MeasurableAdd₂ G]

def split (i : Fin 4) (z : Param G) : (G × G) × Three G :=
  ((z.1,z.1 + dirs z i),others i z)

theorem split_preserving (m : Measure G) [SFinite m] [m.IsAddLeftInvariant] (i : Fin 4) :
    MeasurePreserving (split i) (law m) (splitLaw m) := by
  have h := (measurePreserving_prodAssoc m m (m.prod (m.prod m))).symm MeasurableEquiv.prodAssoc
  have h' := (measurePreserving_prod_add m m).prod (MeasurePreserving.id (m.prod (m.prod m)))
  exact h'.comp (h.comp (shiftFirst_preserving m i))

#print axioms split_preserving

end Cyclic.Sharp.Reflect
end
