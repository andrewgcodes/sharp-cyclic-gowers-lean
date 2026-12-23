import OrdersCrossingOffsets

/-! Each coordinate is either fixed in both evaluations
or changes with the common diagonal argument. A translation
of the coordinate preserves this property. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
open Sharp (eps)
open Cyclic.Orders.Flag (X avg)
open NearFour (blockIndex)
open NearFour.Exact (InBox)
open Cyclic.Orders.Flag (box_neg box_sub box_mono)
variable {p r e L H T N : ℕ} {U : Fin e → ZMod p}
variable {x y a b z : ZMod p}


lemma Along.mono (h : Along U L x y a b) (hle : L ≤ H) :
    Along U H x y a b := by
  obtain ⟨u,hu,he⟩ := h
  exact ⟨u,box_mono hu hle,he⟩

lemma Along.translate (h : Along U L x y a b) (hz : InBox U L z) :
    Along U (L+1) x y (z+a) (z+b) := by
  obtain ⟨u,hu,he⟩ := h
  refine ⟨z+u,box_sum hz hu,?_⟩
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩
  exact Or.inr ⟨(add_assoc _ _ _).symm,(add_assoc _ _ _).symm⟩

def LinesIn (U : Fin e → ZMod p) (L : ℕ) (x y : ZMod p) (v w : X p r) :=
  ∀ i, Along U L x y (v i) (w i)

lemma LinesIn.mono {v w : X p r} (h : LinesIn U L x y v w) (hle : L ≤ H) :
    LinesIn U H x y v w :=
  fun i => (h i).mono hle

lemma LinesIn.old {v w : X p (r+2)} (h : LinesIn U L x y v w)
    {u u' t t' : ZMod p} (hu : Along U L x y u u') (ht : Along U L x y t t') :
    LinesIn U L x y (oldPoint v u t) (oldPoint w u' t') := by
  intro i
  cases i using Fin.cases with
  | zero => simpa only [oldPoint,Fin.cons_zero] using hu
  | succ j =>
    cases j using Fin.cases with
    | zero => simpa only [oldPoint,Fin.cons_succ,Fin.cons_zero] using ht
    | succ i =>
      simp only [oldPoint,Fin.cons_succ,rest_apply]
      exact h i.castSucc.succ

#print axioms Along.mono
#print axioms Along.translate
#print axioms LinesIn.mono
#print axioms LinesIn.old

end Cyclic.Orders.Joint.Crossing
end
