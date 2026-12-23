import OrdersReplicasTags

/-! Match a signed word against the list for one
shifted row. Only the difference of the two endpoint errors
is needed per edge. -/
noncomputable section
namespace Cyclic.Orders.Joint.Replicas
open Finset
open Denom.Exact (IBox)
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open Menu (eval cost)
open NearFour (Formal)
open NearFour.Exact.Spectral (boxBalls)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H I : Type} [Fintype H] [Fintype I] [AddCommGroup I]
   {l n k d r e A m : ℕ} {W : Fin d → ℝ} {U : Fin r → ℝ}

open Cyclic.Orders.NearFour
open Cyclic.Orders.Joint.Stack (Family Data Mark)
open Drop (Trio total move)
variable [AddCommGroup H]
  {f : I → H → ℝ} {F : Family n W e f} {K : ℕ}
  (D : Data n m W e f F K)


open NearFour.Three (box_add box_sub)
open NearFour.Formal (Valid eval_sub eval_sub_fun eval_add_fun)
variable {a b h : I} {i j : Formal H}

def Alone (n : ℕ) (f : I → H → ℝ) (p : I → H → Idx (Wide.tags n))
    (P : I → Fin r → ℝ) (W : Fin d → ℝ) :=
  ∃ g : I → Idx (Wide.tags n) → ℝ, ∀ a x,
    Wide.Pair (P a) W 1 (Walks.side*n) (f a x - g a (p a x))

omit [Fintype I] in
lemma private_lists (hn : 1 ≤ n) (he : e ≤ n) (hl : l ≤ n^2)
    (hh : Fintype.card H ≤ 2^(l+1)) (F : Family n W e f) :
    ∃ (p : I → H → Idx (Wide.tags n)) (P : I → Fin (Walks.factor₀*n^2) → ℝ),
      Alone n f p P W := by
  choose g p P h using fun a => Wide.row hn he hl hh (F.regular a)
  exact ⟨p,P,g,h⟩

omit [Fintype I] [AddCommGroup I] [AddCommGroup H] in
lemma paid {p : I → H → Idx (Wide.tags n)} {P : I → Fin r → ℝ}
    (h : Alone n f p P W)
    (ha : i.Valid (p a)) (hi : i.length ≤ 2^l) :
    Wide.Pair (P a) W (l+1+1) (l+1+Walks.side*n) (i.eval (f a)) := by
  obtain ⟨g,hg⟩ := h
  have hlen : cost (Stack.net i) ≤ 2^(l+1) := (Stack.net_mass i).trans
    ((Nat.mul_le_mul_right 2 hi).trans_eq (pow_succ _ _).symm)
  have he : (fun x => f a x - g a (p a x)) = f a - (g a ∘ p a) := rfl
  have ht := Wide.evaluate (hg a) hlen
  rw [Stack.net_eval,he,Formal.eval_sub_fun,
    ha.eval_eq_zero (g a ∘ p a) (fun _ _ hx => congrArg (g a) hx),sub_zero] at ht
  exact ht

#print axioms private_lists
#print axioms paid
end Cyclic.Orders.Joint.Replicas
end
