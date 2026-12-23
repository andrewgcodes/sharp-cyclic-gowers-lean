import SharpDescentCoverPerm

/-! The product of counting measure on affine frequency parameters and
the horizontal parameter law is sent to five copies of the extension
measure. This is a reordering of independent coordinates. -/
noncomputable section
namespace Cyclic.Sharp.Vertical.Cells
open MeasureTheory
open Cyclic.Sharp.Star (Param law)
set_option autoImplicit false

variable {A B C D X Y : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] [MeasurableSpace X] [MeasurableSpace Y]

lemma swap_mid (b : Measure B) (c : Measure C) (d : Measure D)
    [SFinite b] [SFinite c] [SFinite d] :
    MeasurePreserving (fun p : B × C × D => (p.2.1,p.1,p.2.2))
      (b.prod (c.prod d)) (c.prod (b.prod d)) :=
  (measurePreserving_prodAssoc c b d).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id d)).comp
      ((measurePreserving_prodAssoc b c d).symm MeasurableEquiv.prodAssoc))

lemma shuffle (a : Measure A) (b : Measure B) (c : Measure C) (d : Measure D)
    [SFinite a] [SFinite b] [SFinite c] [SFinite d] :
    MeasurePreserving (fun p : (A × B) × C × D => ((p.1.1,p.2.1),p.1.2,p.2.2))
      ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) :=
  ((measurePreserving_prodAssoc a c (b.prod d)).symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id a).prod (swap_mid b c d)).comp
      (measurePreserving_prodAssoc a b (c.prod d)))

lemma zip_step {a : Measure A} {b : Measure B} {c : Measure C} {d : Measure D}
    [SFinite a] [SFinite b] [SFinite c] [SFinite d]
    {u : Measure X} {v : Measure Y} {f : A × C → X} {g : B × D → Y}
    (hf : MeasurePreserving f (a.prod c) u) (hg : MeasurePreserving g (b.prod d) v) :
    MeasurePreserving (fun p : (A × B) × C × D =>
        (f (p.1.1,p.2.1),g (p.1.2,p.2.2)))
      ((a.prod b).prod (c.prod d)) (u.prod v) :=
  (hf.prod hg).comp (shuffle a b c d)

def zip_five (f : A × B → X) (p : Param A × Param B) : Param X :=
  (f (p.1.1,p.2.1),f (p.1.2.1,p.2.2.1),f (p.1.2.2.1,p.2.2.2.1),
    f (p.1.2.2.2.1,p.2.2.2.2.1),f (p.1.2.2.2.2,p.2.2.2.2.2))

lemma zip_five_preserving {a : Measure A} {b : Measure B} [SFinite a] [SFinite b]
    {u : Measure X} {f : A × B → X} (hf : MeasurePreserving f (a.prod b) u) :
    MeasurePreserving (zip_five f) ((law a).prod (law b)) (law u) :=
  zip_step hf (zip_step hf (zip_step hf (zip_step hf hf)))

variable {d m : ℕ} (N : Matrix (Fin m) (Fin d) ℤ)

def merge (p : Directions m × Mask 1 d) : Param (Ext N) :=
  zip_five (fun u => Ext.mk N u.2 u.1) (discrete m p.1,horizontal p.2)

lemma merge_base (p : Directions m) (a : Mask 1 d) :
    (merge N (p,a)).1 = Ext.mk N (a origin) p.2 := rfl

lemma merge_dir (p : Directions m) (a : Mask 1 d) (i : Fin 4) :
    Reflect.dirs (merge N (p,a)) i = Ext.mk N (a (axis i)) (p.1 i) := by
  fin_cases i <;> rfl

theorem merge_preserving :
    MeasurePreserving (merge N) (Measure.count.prod (maskMeasure 1 d)) (law (Ext.μ N)) := by
  have h : MeasurePreserving (fun u : Z m × Torus d => Ext.mk N u.2 u.1)
      (Measure.count.prod (haar d)) (Ext.μ N) :=
    (Ext.measurePreserving_mk N).comp Measure.measurePreserving_swap
  exact (zip_five_preserving h).comp ((discrete_preserving m).prod (horizontal_preserving d))

#print axioms zip_five_preserving
#print axioms merge_preserving

end Cyclic.Sharp.Vertical.Cells
