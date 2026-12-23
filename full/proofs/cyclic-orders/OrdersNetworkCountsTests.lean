import OrdersNetworkCountsContract

/-! A single direction works for every member of a finite collection of
cube tests. Integrality of Boolean inversion keeps the pulled-back
labels in the original character lattice. -/

noncomputable section
namespace Cyclic.Orders.Nil.Balance
open Sampling MeasureTheory Finset
open Sharp.Vertical (pairing)
open Sharp (Z)
open scoped Classical
set_option autoImplicit false
variable {d k p arity : ℕ} {G : Model d}

namespace Lines

variable (L : Test (cubeModel G arity))

lemma component_deg (i : Fin d) (a b : Param arity ℤ) :
    curveGrading.deg L.k (fun n => component L i (real (line a b n) ^ L.k)) := by
  simp_rw [component_apply]
  refine curveGrading.sum (f := fun t : Terms arity (G.w i) => fun n =>
    (L.l (key G arity i t):ℝ) * Sampling.coeff t.val (real (line a b n)^L.k)) ?_
  intro t _
  refine curveGrading.scale _ (coeff_deg t.val (f := fun n => real (line a b n)^L.k) ?_)
  intro w
  simp only [Pi.pow_apply,real,atWord_line]
  exact curveGrading.pow (linear_deg (atWord a w) (atWord b w)) _

lemma component_int (v : Param arity ℤ) (i : Fin d) :
    Coord.Resolution.IsZ (component L i (real v ^ L.k)) := by
  rw [component_apply]
  apply Coord.Resolution.IsZ.sum
  intro t
  apply Coord.Resolution.IsZ.mul ⟨_,rfl⟩
  apply Sampling.coeff_integral
  intro w
  exact ⟨(atWord v w)^L.k,by rw [Int.cast_pow]; rfl⟩

def label (v : Param arity ℤ) : Z d := fun i => (component_int L v i).choose

lemma label_real (v : Param arity ℤ) (i : Fin d) :
    (label L v i:ℝ) = component L i (real v ^ L.k) := (component_int L v i).choose_spec.symm

def contract (v : Param arity ℤ) (h : label L v ≠ 0) : Test G where
  k := L.k
  pos := L.pos
  le := L.le
  l := label L v
  ne := h
  support := by
    intro i hi
    exact Int.cast_eq_zero.mp ((label_real L v i).trans (component_weight L hi _))
  kills := by
    intro i j hij
    have hp : BoolPoly L.k (real v ^ L.k) :=
      (Coord.BoolPoly.grading arity).pow (Coord.BoolPoly.affine_poly v.1 v.2) L.k
    change (∑ a, (label L v a:ℝ) * G.comm (axis i 1) (axis j 1) a) = 0
    simp_rw [label_real]
    exact component_kills L i j hij hp

theorem direction (S : Finset (Test (cubeModel G arity))) :
    ∃ v : Param arity ℤ, ∀ L ∈ S, label L v ≠ 0 := by
  choose i hi using fun L : Test (cubeModel G arity) => component_detects L
  obtain ⟨v,hv⟩ := simultaneous S (fun L v => component L (i L) (real v ^ L.k)) hi
    (fun L a b => ⟨L.k,component_deg L (i L) a b⟩)
  refine ⟨v,?_⟩
  intro J hJ hz
  apply hv J hJ
  rw [← label_real,hz,Pi.zero_apply,Int.cast_zero]

#print axioms contract
#print axioms direction
end Lines
end Cyclic.Orders.Nil.Balance
end
