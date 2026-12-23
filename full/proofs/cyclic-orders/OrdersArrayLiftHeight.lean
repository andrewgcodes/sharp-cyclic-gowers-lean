import OrdersArrayLiftFactors

/-! Signed elementary commutators remain signed
elementary commutators after adjoining sample monomials.
Both unit heights therefore survive the ordered conversion. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
variable (G : Model d) (m : ℕ)
open Nil (axis axis_self)
open Finsupp (degree)


theorem raw_unit (h : Closed G m) (hs : SignedAxes G) :
    (raw G m h).UnitComm := by
  intro a b
  rcases hs (letter G m a) (letter G m b) with hz|⟨c,hc⟩
  · left
    intro s t
    apply value_ext G m
    intro z
    rw [comm_value,hz,value_zero]
  have hn : G.comm (axis (letter G m a) 1) (axis (letter G m b) 1) c ≠ 0 := by
    rcases hc with hp|hp <;> rw [hp,axis_self] <;> norm_num
  obtain ⟨l,hl,he⟩ := combined_index G m a b c (comm_weight G hn)
  right
  rcases hc with hp|hp
  · refine Or.inl ⟨l,?_⟩
    intro s t
    apply value_ext G m
    intro z
    rw [comm_value,hp,value_axis,hl,factor_mul G m he]
    congr 1
    ring
  refine Or.inr ⟨l,?_⟩
  intro s t
  apply value_ext G m
  intro z
  rw [comm_value,hp,value_axis,hl,factor_mul G m he]
  congr 1
  ring

theorem model_heights (h : Closed G m) (hs : SignedAxes G) :
    (raw G m h).model.Rationality 1 ∧ (raw G m h).model.PresentationHeight 1 :=
  (raw G m h).heights (raw_unit G m h hs)

theorem model_realized (h : IntegerLaw G) (hs : SignedAxes G) :
    (raw G m (closed_of_integer G h m)).model.Realized := by
  obtain ⟨hr,hp⟩ := model_heights G m (closed_of_integer G h m) hs
  exact Nil.Model.realized _ hr hp

#print axioms raw_unit
#print axioms model_heights
#print axioms model_realized

end Cyclic.Orders.Joint.ArrayLift
end
