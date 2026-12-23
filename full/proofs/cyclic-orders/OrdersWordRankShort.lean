import OrdersWordRankCapture

/-! It suffices to count sums of at most two to the
power n actual terms. Each term may be chosen with repetition.
This comparison loses only one bit per digit. -/
noncomputable section
namespace Cyclic.Orders.Joint.Packing
open Finset Sharp
open Cube (pr)
open Denom.Exact (IBox ev)
open scoped Classical BigOperators
set_option autoImplicit false
variable {d n k m t a : ℕ} {V X : Type} [AddCommGroup V]


variable (A : V → Prop)

def Sum (L : ℕ) (v : V) :=
  ∃ (I : ℕ) (P : Fin I → V) (z : Fin I → ℕ), (∀ i, A (P i)) ∧ (∑ i, z i) ≤ L ∧
    v = ∑ i, z i • P i

theorem restrict (T : Finset V) (hT : T.card < 2^(n*k))
    (hp : ∀ x, Sum A (2^m) x → x ∈ T) (hk : k * 2^n ≤ 2^m) : Limited n k A := by
  apply few A T hT
  intro P hP u
  refine hp _ ⟨k,P,fun i => (u i).val,hP,?_,rfl⟩
  apply (sum_le_sum (s:=univ) (fun i _ => (u i).isLt.le)).trans
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact hk

#print axioms restrict
end Cyclic.Orders.Joint.Packing
end
