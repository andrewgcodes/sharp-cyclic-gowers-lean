import OrdersShearForms
import OrdersApexClock
import OrdersPartnersQuantProduct

/-! Put the two shear models in a single ordered product.
Projection to each original factor is nonexpanding, and
the product retains both unit heights. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
open ArrayLift (Layer profile)
open Nil (Vec)
open Gowers
variable {s : ℕ} {B : ℝ} {a b : ℂ} {X Y : Vec r} {U V : Vec s}


def widths (r s : ℕ) : Bool → ℕ
  | false => dim 3 r
  | true => dim 2 s

def factors (r s : ℕ) : ∀ i, Nil.Model (widths r s i)
  | false => (raw 3 r).model
  | true => (raw 2 s).model

def total (r s : ℕ) := Nil.Interleaved.dim (widths r s)

def combined (r s : ℕ) : Nil.Model (total r s) :=
  Nil.Interleaved.model (factors r s)

def pairVec (x : Vec (dim 3 r)) (u : Vec (dim 2 s)) : ∀ i, Vec (widths r s i)
  | false => x
  | true => u

def combine (x : Vec (dim 3 r)) (u : Vec (dim 2 s)) :=
  Nil.Interleaved.pack (factors r s) (pairVec x u)

lemma total_eq (r s : ℕ) : total r s = dim 3 r + dim 2 s := by
  rw [total,Nil.Interleaved.dim_eq,Fintype.sum_bool]
  exact add_comm _ _

lemma combined_step (r s : ℕ) : (combined r s).step = 3 := by
  change univ.sup (fun i => (factors r s i).step) = 3
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    cases i
    · exact le_rfl
    exact (by decide : 2 ≤ 3)
  exact Finset.le_sup (f:=fun i => (factors r s i).step) (mem_univ false)

theorem combined_heights (r s : ℕ) :
    (combined r s).Rationality 1 ∧ (combined r s).PresentationHeight 1 := by
  refine Nil.Interleaved.unit_heights (factors r s) ?_ ?_
  · intro i
    cases i
    · exact (unit_heights 3 r).1
    exact (unit_heights 2 s).1
  intro i
  cases i
  · exact (unit_heights 3 r).2
  exact (unit_heights 2 s).2

theorem combined_realized (r s : ℕ) : (combined r s).Realized :=
  Nil.Model.realized _ (combined_heights r s).1 (combined_heights r s).2

lemma combined_projection (x y : Vec (dim 3 r)) (u v : Vec (dim 2 s)) (i : Bool) :
    (factors r s i).dist (pairVec x u i) (pairVec y v i) ≤
      (combined r s).dist (combine x u) (combine y v) := by
  have h := Nil.Interleaved.distance (factors r s) (combine x u) (combine y v) i
  unfold combine at h
  rw [Nil.Interleaved.read_pack,Nil.Interleaved.read_pack] at h
  exact h

#print axioms total_eq
#print axioms combined_step
#print axioms combined_heights
#print axioms combined_realized
#print axioms combined_projection

end Cyclic.Orders.Joint.Shear
end
