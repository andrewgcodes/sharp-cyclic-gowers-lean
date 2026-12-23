import OrdersCrossingColumnChange
import Mathlib.Logic.Equiv.Fin.Rotate

/-! Undo one cyclic change of pivot. Every call to the old
mixture fixes its first tail coordinate to a numerical sample.
Thus agreement on the initial tail coordinates grows by one
each time a call to the old mixture is followed backwards. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
open Sharp (eps)
variable {p r m J : ℕ}
variable {I : Type} [Fintype I] [Nonempty I]
open Cyclic.Orders.Flag (X avg)
variable {T N B k : ℕ} {δ ε : ℝ}


def rest (v : X p (r+2)) : X p r :=
  Fin.tail (Fin.tail v ∘ (finRotate (r+1)).symm)

def lastStep (v : X p (r+2)) := (Fin.tail v ∘ (finRotate (r+1)).symm) 0

def oldPoint (v : X p (r+2)) (x y : ZMod p) : X p (r+2) :=
  Fin.cons x (Fin.cons y (rest v))

def agrees (k : ℕ) (v w : X p (r+1)) :=
  ∀ i : Fin r, i.val < k → Fin.tail v i = Fin.tail w i

lemma rest_apply (v : X p (r+2)) (i : Fin r) :
    rest v i = Fin.tail v i.castSucc := by
  have he : (finRotate (r+1)).symm i.succ = i.castSucc := by
    apply (Equiv.symm_apply_eq _).mpr
    exact (finRotate_of_lt i.isLt).symm
  change Fin.tail v ((finRotate (r+1)).symm i.succ) = _
  rw [he]

lemma agrees_old {v w : X p (r+2)} (h : agrees k v w) (x x' y : ZMod p) :
    agrees (k+1) (oldPoint v x y) (oldPoint w x' y) := by
  intro i hi
  simp only [oldPoint,Fin.tail_cons]
  cases i using Fin.cases with
  | zero => simp only [Fin.cons_zero]
  | succ j =>
    rw [Fin.cons_succ,Fin.cons_succ,rest_apply,rest_apply]
    exact h j.castSucc (Nat.lt_of_succ_lt_succ hi)

lemma agrees_full {v w : X p (r+1)} (h : agrees r v w) :
    Fin.tail v = Fin.tail w :=
  funext fun i => h i i.isLt

#print axioms rest_apply
#print axioms agrees_old
#print axioms agrees_full

end Cyclic.Orders.Joint.Crossing
end
