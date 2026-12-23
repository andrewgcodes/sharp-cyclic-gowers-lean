import OrdersCrossingParameters
import OrdersGowersFlagFourth

/-! The clock is the first direction of the
original test. To exchange it with the second direction,
commute the actual derivatives before forming the rows. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p : ℕ} [NeZero p] (f : ZMod p → ℂ)
open Cyclic.Orders.Flag (X der avg corner der_bound)
variable {r : ℕ}


omit [NeZero p] in
lemma insert_clock (t : ZMod p) (h : X p r) :
    der f (Fin.cons t h : X p (r+1)) = clockDiff (der f h) t := by
  funext x
  unfold clockDiff der corner
  rw [prod_vertices_succ,map_prod]
  congr 1
  · apply prod_congr rfl
    intro u _
    have hu : u.card ≤ r := (card_le_univ u).trans_eq (Fintype.card_fin _)
    rw [vertex_cons,card_map,show r+1-u.card=r-u.card+1 by omega,twist_succ]
  · apply prod_congr rfl
    intro u _
    rw [vertex_cons_insert,card_insert_of_notMem (zero_notMem_succ _),card_map,
      Nat.add_sub_add_right]

lemma switch_correlation (x y : ZMod p) :
    autocorr (clockDiff f y) x = autocorr (clockDiff f x) y := by
  refine expect_congr rfl fun t _ => ?_
  simp only [clockDiff,map_mul,starRingEnd_self_apply,add_right_comm t x y]
  ring

lemma two_directions (x y : ZMod p) (h : X p r) :
    avg f (Fin.cons x (Fin.cons y h) : X p (r+2)) =
      autocorr (clockDiff (der f h) x) y := by
  rw [Flag.BoxSmooth.avg_cons,insert_clock,switch_correlation]

#print axioms insert_clock
#print axioms switch_correlation
#print axioms two_directions

end Cyclic.Orders.Joint.Crossing
end
