import OrdersWalkBoundCost

/-! The first arity of the compression argument, for
arbitrary old integer generators and all bounded cyclic inputs. -/
noncomputable section
namespace Cyclic.Orders.Joint.Walks
open Finset Balls
open NearFour.Metric.Record (margin margin_eq mulBase budget)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {j u m n l s d t e : ℕ}



open Ordered (Idx D)
open NearFour.Exact.Spectral (boxBalls)
open Denom.Exact (IBox)
open Spread (Cost Cycle Shape)

theorem compact_one (N : ℕ) : Spread.Compact 1 N bill := by
  intro n l d e _ hn hl hd he W F hF
  let f := fun x : Cycle l => F (Fin.cons x Fin.elim0)
  have hH : Fintype.card (Cycle l) ≤ 2^(l+1) := by
    unfold Spread.Cycle
    rw [ZMod.card,pow_succ']
  have hh : Palette n (boxBalls e W) f := from_chain hF
  obtain ⟨g,i,r,hr,P,h⟩ := on_all (by omega) he hl hH hh
  refine ⟨fun z => g (i (z 0)),IBox (side*n) P,(row g i).mono (tags_mono (by omega)),
    (count n (side*n) P).mono le_rfl (price (by omega) hd hr),?_⟩
  intro z
  have hz : Fin.cons (z 0) (Fin.elim0 : Shape 0 l) = z := by
    rw [show (Fin.elim0 : Shape 0 l) = Fin.tail z by exact Subsingleton.elim _ _,Fin.cons_self_tail]
  have hx := h (z 0)
  unfold f at hx
  rw [hz] at hx
  exact hx

theorem compact_remaining {N : ℕ}
    (h₂ : ∃ c : ℕ, 1 ≤ c ∧ Spread.Compact 2 N c)
    (h₃ : ∃ c : ℕ, 1 ≤ c ∧ Spread.Compact 3 N c) :
    ∃ C : ℕ, ∀ n ≥ max N 2, Gain.Tables C n := by
  apply Spread.of_compact
  intro j hj h
  rcases (show j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl
  · exact ⟨bill,by unfold bill;omega,compact_one N⟩
  · exact h₂
  exact h₃

#print axioms compact_one
#print axioms compact_remaining
end Cyclic.Orders.Joint.Walks
end
