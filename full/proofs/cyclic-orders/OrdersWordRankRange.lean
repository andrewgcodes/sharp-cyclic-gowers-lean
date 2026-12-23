import OrdersWordRankGreedy

/-! An upper bound for the number of sums at one
prescribed length controls the number of generators. -/
noncomputable section
namespace Cyclic.Orders.Joint.Packing
open Finset Sharp
open Cube (pr)
open Denom.Exact (IBox ev)
open scoped Classical BigOperators
set_option autoImplicit false
variable {d n k m t a : ℕ} {V X : Type} [AddCommGroup V]


def Limited (n k : ℕ) (A : V → Prop) :=
  ∀ P : Fin k → V, (∀ j, A (P j)) →
    (Cube.values (number (n:=n) P)).card < 2^(n*k)

lemma few (A : V → Prop) (T : Finset V) (hc : T.card < 2^(n*k))
    (h : ∀ P : Fin k → V, (∀ i, A (P i)) → ∀ u : Digits n k, number P u ∈ T) :
    Limited n k A := by
  intro P hP
  apply lt_of_le_of_lt _ hc
  apply Finset.card_le_card
  intro x hx
  obtain ⟨u,_,rfl⟩ := mem_image.mp hx
  exact h P hP u

theorem generate (A : V → Prop) (h : Limited n k A) :
    ∃ d < k, ∃ P : Fin d → V, (∀ i, A (P i)) ∧ ∀ x, A x → Multiple n P x := by
  rcases dichotomy A n k with hc | ⟨P,hP,hh⟩
  · exact hc
  have ht := h P hP
  rw [Cube.values,card_image_of_injective _ hh,card_univ] at ht
  simp only [Digits,Fintype.card_fun,Fintype.card_fin,← pow_mul,lt_self_iff_false] at ht

#print axioms generate
end Cyclic.Orders.Joint.Packing
end
