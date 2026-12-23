import OrdersCommonLeaves

/-! Five signed endpoint differences give a ten-slot letter.
All endpoints are retained, including every occurrence with a
zero weight. -/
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


structure Pairs (p : ℕ) where
  plus : Fin 5 → ZMod p
  minus : Fin 5 → ZMod p
  weight : Fin 5 → ℤ

namespace Pairs
variable {p d n : ℕ} {V : Type} [AddCommGroup V] (q : Pairs p)

def ends : Ends p := Fin.append q.plus q.minus
def weights : Ten → ℤ := Fin.append q.weight (-q.weight)

def value (f : ZMod p → V) :=
  ∑ i, q.weight i • (f (q.plus i)-f (q.minus i))

lemma evaluation (f : ZMod p → V) : Slots q.ends q.weights f = q.value f := by
  unfold Slots eval
  rw [Fin.sum_univ_add (a:=5) (b:=5)]
  simp only [ends,weights,Fin.append_left,Fin.append_right,Function.comp_apply,value,
    Pi.neg_apply,neg_smul,smul_add,smul_neg,sum_add_distrib,sum_neg_distrib,sub_eq_add_neg]

lemma mass : ∑ i, q.weights i = 0 := by
  rw [Fin.sum_univ_add (a:=5) (b:=5)]
  simp only [weights,Fin.append_left,Fin.append_right,Pi.neg_apply,sum_neg_distrib,add_neg_cancel]

lemma size (h : ∀ i, (q.weight i).natAbs ≤ 2^n) : cost q.weights ≤ 2^(n+4) := by
  have hh := sum_le_sum (s:=univ) (fun i _ => h i)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hh
  rw [cost,Fin.sum_univ_add (a:=5) (b:=5),pow_add]
  simp only [weights,Fin.append_left,Fin.append_right,Pi.neg_apply,Int.natAbs_neg]
  omega

lemma admissible (Z : ZMod p → Vec d) (h : ∀ i, (q.weight i).natAbs ≤ 2^n)
    (hz : q.value Z = 0) : Letter (n+4) Z q.ends q.weights :=
  ⟨q.size h,q.mass,(q.evaluation Z).trans hz⟩

theorem on_all (P : ZMod p → Prop) :
    (∀ i, P (q.ends i)) ↔ ∀ i, P (q.plus i) ∧ P (q.minus i) := by
  constructor
  · intro h i
    exact ⟨by simpa only [ends,Fin.append_left] using h (i.castAdd 5),
      by simpa only [ends,Fin.append_right] using h (i.natAdd 5)⟩
  intro h i
  change Fin (5+5) at i
  cases i using Fin.addCases with
  | left i => simpa only [ends,Fin.append_left] using (h i).1
  | right i => simpa only [ends,Fin.append_right] using (h i).2

theorem matched {I : Type} (f : ZMod p → I) (R : I → V)
    (h : ∀ i, f (q.plus i) = f (q.minus i)) :
    Slots q.ends q.weights (R ∘ f) = 0 := by
  rw [evaluation,value]
  exact sum_eq_zero fun i _ => by simp [h i]

#print axioms admissible
#print axioms on_all
end Pairs
end Cyclic.Orders.Joint.Response
end
