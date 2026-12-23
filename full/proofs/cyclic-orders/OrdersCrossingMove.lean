import OrdersCrossingLists

/-! One step sends a list on the full derivative product
to another list of the same arity. The new index consists
of two previous indices. Choose any order for the tail. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p : ℕ} [Fact (Nat.Prime p)] (f : ZMod p → ℂ)
variable {T : ℕ}
variable {ε α : ℝ}
open Cyclic.Orders.NearFour.Sweep (Seed site variance)
variable {I : Type} [Fintype I]
variable {δ : ℝ} {B : ℕ}
variable {N : ℕ}
variable {A : I → ZMod p → ZMod p → ℂ} {c : ZMod p → I → ℂ}
open Cyclic.Orders.Flag (X der avg der_bound)
variable {r : ℕ} {η : ℝ}


variable [Nonempty I] [NeZero T] [NeZero N]

def TestList.move (L : TestList p (r+1) I) (σ : Equiv.Perm (Fin (r+1)))
    (T N B : ℕ) [NeZero T] [NeZero N] (d : Draw p) (q : ZMod p) :
    TestList p (r+1) (I × I) where
  table w i y := nextList (L.slices (Fin.tail (w ∘ σ))) d q i y ((w ∘ σ) 0)
  coeff w := nextCoeff (L.slices (Fin.tail (w ∘ σ))) (L.privateAt (Fin.tail (w ∘ σ)))
    T N B d q ((w ∘ σ) 0)
  unit w i y := next_list_bdd (L.slices_unit (Fin.tail (w ∘ σ))) d q i y ((w ∘ σ) 0)
  mass w := next_budget (L.slices_unit (Fin.tail (w ∘ σ)))
    (L.slices_mass (Fin.tail (w ∘ σ))) d q ((w ∘ σ) 0)

lemma TestList.move_eq (L : TestList p (r+1) I) (σ : Equiv.Perm (Fin (r+1)))
    (d : Draw p) (q : ZMod p) :
    (L.move σ T N B d q).test = advance σ (updateTest L.slices L.privateAt T N B d q) := by
  funext v
  let w := Fin.tail v ∘ σ
  have he := update_blend L.slices L.privateAt T N B d q (Fin.tail w) (w 0) (v 0)
  simp only [advance,exchangeHeads,orderTail,Fin.tail_cons,Fin.cons_zero]
  exact he.symm

theorem TestList.move_gain (L : TestList p (r+1) I) (σ : Equiv.Perm (Fin (r+1)))
    (ht : Tuning p (Fintype.card (I × I)) T N B (η^8/2) δ ε)
    (hf : Bdd f) (hη : 0 ≤ η) (hs : η ≤ (𝔼 v, avg f v * conj (L.test v)).re) :
    ∃ d q, η^16/2 * seedGain T δ ≤
      (𝔼 v, avg f v * conj ((L.move σ T N B d q).test v)).re := by
  obtain ⟨d,q,hq⟩ := original_update f ht hf L.bounded L.slices L.privateAt
    L.slices_unit L.slices_mass L.slices_eq hη hs
  refine ⟨d,q,?_⟩
  rw [TestList.move_eq,advance_score]
  exact hq

#print axioms TestList.move_eq
#print axioms TestList.move_gain

end Cyclic.Orders.Joint.Crossing
end
