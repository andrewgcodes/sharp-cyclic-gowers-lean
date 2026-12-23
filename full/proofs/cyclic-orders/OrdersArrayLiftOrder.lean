import OrdersArrayLiftLevel
import OrdersShortRawModel
import Mathlib.Data.Fin.Tuple.Sort

/-! Sort the actual coefficient positions by remaining
weight. The enumeration uses the same finite type as
the exact layer count. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
variable (G : Model d) (m : ℕ)


def dim := Fintype.card (Slots G.w G.step m 1)

def enumeration : Fin (dim G m) ≃ Coeff G.w m 1 :=
  (Fintype.equivFin (Slots G.w G.step m 1)).symm.trans (slotEquiv G.degree).symm

def order : Fin (dim G m) ≃ Coeff G.w m 1 :=
  (Tuple.sort (fun i => weight (enumeration G m i))).trans (enumeration G m)

def key (u : Coeff G.w m 1) := (order G m).symm u

def grade (a : Fin (dim G m)) := weight (order G m a)

lemma grade_sorted : Monotone (grade G m) :=
  Tuple.monotone_sort (fun i => weight (enumeration G m i))

lemma grade_pos (a : Fin (dim G m)) : 1 ≤ grade G m a :=
  weight_positive (order G m a)

lemma grade_bound (a : Fin (dim G m)) : grade G m a ≤ G.step :=
  (weight_le (order G m a)).trans (G.degree _)

lemma grade_key (u : Coeff G.w m 1) : grade G m (key G m u) = weight u := by
  rw [grade,key,Equiv.apply_symm_apply]

theorem dim_bound (h : profile G.w G.step A n) (hn : 1 ≤ n)
    (hm : m ≤ A*n) (hk : 1 ≤ G.step) :
    dim G m ≤ layerCost G.step A*n^(G.step-1) :=
  h.dimension hn hm hk

#print axioms grade_sorted
#print axioms grade_pos
#print axioms grade_bound
#print axioms grade_key
#print axioms dim_bound

end Cyclic.Orders.Joint.ArrayLift
end
