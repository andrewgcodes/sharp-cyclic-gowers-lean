import OrdersChartStable

/-! The underlying lift stack is chosen independently of the
size of the future catalogue. The test on weights is imposed
only when interpreting a word. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec Lifts Freiman Separate)
open Menu (eval cost Offer shifted)
open Cyclic.Orders.Joint.Dilation (Seed Covers)
open Denom.Exact (IBox)

open Cyclic.Orders.Joint.Drift (Space step real)
open Cyclic.Orders.Joint.Activation (fill take live)
open NearFour.Metric (Close)
namespace Return.Anchored
variable {p : ℕ} [Fact (Nat.Prime p)] {H m n l w g x j k A J K t b : ℕ}
    {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → ℝ}
    {Z : Return H m n l w g x j D F} (Y : Z.Anchored k A J K t b)
    {I : Type} [Fintype I] {d : ℕ}
open Cyclic.Orders.Joint.Probe (allCorners incidences)
open Cyclic.Orders.Joint.Response.Board.Chosen.Clocks (Active missing)
open Cyclic.Orders.Joint.Pilot (Star)

open Cyclic.Orders.Joint.Activation (ListData)
open Cyclic.Orders.Joint.Catalogue (Lawful Fails)
variable {B s : ℕ} {E G : Type} [NormedAddCommGroup E] [AddCommGroup G]
   {π : E →+ G} {R : ℝ}

def Required (o : Fin 6) (q : Pairs p) :=
  (cost q.weights ≤ 2^Z.board.b → (Y.clocks.tasks o).valid (q.ends,q.weights)) ∧
    q.value (Y.pair.Z o) = 0

theorem required (o : Fin 6) :
    Tests p (Z.board.n+Z.board.n+Z.board.l+1 + K*t^b) (Y.Required o) := by
  unfold Required
  apply Tests.and _ (show Tests p (K*t^b) (fun q => q.value (Y.pair.Z o) = 0) from
    ⟨_,_,Y.pair.lifts o,fun _ he => he⟩)
  fin_cases o
  · exact ⟨_,_,Z.board.refs.third.lifts,fun q he h => ⟨h,q.mass,(q.evaluation _).trans he⟩⟩
  · exact ⟨_,_,Z.board.refs.second.lifts,fun q he h => ⟨h,q.mass,(q.evaluation _).trans he⟩⟩
  · exact ⟨_,_,Z.board.refs.third.lifts,fun q he h => ⟨h,q.mass,(q.evaluation _).trans he⟩⟩
  · exact ⟨_,_,Z.board.refs.first.lifts,fun q he h => ⟨h,q.mass,(q.evaluation _).trans he⟩⟩
  · exact ⟨_,_,Z.board.refs.second.lifts,fun q he h => ⟨h,q.mass,(q.evaluation _).trans he⟩⟩
  exact ⟨_,_,Z.board.refs.first.lifts,fun q he h => ⟨h,q.mass,(q.evaluation _).trans he⟩⟩

theorem all_tests :
    Tests p (6*(Z.board.n+Z.board.n+Z.board.l+1 + K*t^b))
      (fun q => ∀ o, Y.Required o q) :=
  Tests.all (m:=5) Y.Required Y.required

theorem covers {X : ZMod p → Vec d} (ht : ∀ q : Pairs p, q.value X = 0 → ∀ o, Y.Required o q)
    (hc : 10*((B+1)^5*s) ≤ 2^Z.board.b) (o : Fin 6) :
    Y.CoversWord o B s X := by
  intro q hq he
  refine ⟨(ht q he o).1 ?_,(ht q he o).2⟩
  apply le_trans _ hc
  have hh := sum_le_sum (s:=univ) (fun i _ => hq i)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hh
  rw [cost,Pairs.weights,Fin.sum_univ_add (a:=5) (b:=5)]
  simp only [Fin.append_left,Fin.append_right,Pi.neg_apply,Int.natAbs_neg]
  omega

#print axioms all_tests
#print axioms covers
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
