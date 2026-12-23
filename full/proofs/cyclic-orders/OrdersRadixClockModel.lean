import OrdersRadixProgressionRows
import OrdersPartnersQuantProduct

/-! Adjoin one circle to a finite family of models. The circle
has weight one, even if the family is empty or the ambient step is
larger. The enlarged dimension does not depend on the period. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
open Nil (Vec Model)
open Nil.Transfer (circle circle_heights)
open ArrayLift (Layer IntegerLaw SignedAxes IntForm)
variable {ι : Type} [Fintype ι] {d : ι → ℕ} {k N : ℕ}
variable (G : ∀ i, Model (d i)) (hk : 1 ≤ k)


def clockWidth (d : ι → ℕ) : Option ι → ℕ
  | none => 1
  | some i => d i

def clockFactors : ∀ i, Model (clockWidth d i)
  | none => circle (k+1) (Nat.succ_le_succ hk)
  | some i => G i

def clockModel := Nil.Interleaved.model (clockFactors G hk)

lemma clock_dimension (d : ι → ℕ) :
    Nil.Interleaved.dim (clockWidth d) = 1 + ∑ i, d i := by
  rw [Nil.Interleaved.dim_eq,Fintype.sum_option]
  rfl

theorem clock_step (hs : ∀ i, (G i).step = k) : (clockModel G hk).step = k := by
  apply Nil.Interleaved.step_const (clockFactors G hk)
  intro i
  cases i with
  | none => rfl
  | some i => exact hs i

theorem clock_heights (hr : ∀ i, (G i).Rationality 1)
    (hh : ∀ i, (G i).PresentationHeight 1) :
    (clockModel G hk).Rationality 1 ∧ (clockModel G hk).PresentationHeight 1 := by
  refine Nil.Interleaved.unit_heights (clockFactors G hk) ?_ ?_
  · intro i
    cases i with
    | none => exact (circle_heights (Nat.succ_le_succ hk)).1
    | some i => exact hr i
  intro i
  cases i with
  | none => exact (circle_heights (Nat.succ_le_succ hk)).2
  | some i => exact hh i

theorem clock_realized (hr : ∀ i, (G i).Rationality 1)
    (hh : ∀ i, (G i).PresentationHeight 1) : (clockModel G hk).Realized :=
  Model.realized _ (clock_heights G hk hr hh).1 (clock_heights G hk hr hh).2

#print axioms clock_dimension
#print axioms clock_step
#print axioms clock_heights
#print axioms clock_realized

end Cyclic.Orders.Joint.Radix
end
