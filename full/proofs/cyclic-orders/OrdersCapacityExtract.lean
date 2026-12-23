import OrdersCapacityTuple

/-! Select a basis from actual hidden vectors. A word is
charged by its ordinary signed length. -/
noncomputable section
namespace Cyclic.Orders.Joint.Capacity
open Finset Module
open NearFour.ShortGrid (Coeff)
open Menu (cost eval)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I E : Type} [Fintype I] [AddCommGroup E] {d p B H : ℕ}

def dimension (y : I → Coeff d) :=
  finrank ℚ (Submodule.span ℚ (Set.range (liftRow ∘ y)))

omit [Fintype I] in
theorem independent (y : I → Coeff d) :
    ∃ b : Fin (dimension y) → I, LinearIndependent ℚ (liftRow ∘ y ∘ b) := by
  obtain ⟨ι,f,hf,he,hi⟩ := exists_linearIndependent' ℚ (liftRow ∘ y)
  let _ := hi.finite
  let _ := Fintype.ofFinite ι
  have h : dimension y = Fintype.card ι := by
    rw [dimension,← he,finrank_span_eq_card hi]
  let e := (Fintype.equivFinOfCardEq h.symm).symm
  exact ⟨f ∘ e,hi.comp e e.injective⟩

omit [Fintype I] in
lemma dimension_le (y : I → Coeff d) : dimension y ≤ d := by
  obtain ⟨_,h⟩ := independent y
  simpa only [Fintype.card_fin,Module.finrank_pi] using h.fintype_card_le_finrank

lemma eval_sum {J : Type} [Fintype J] (x : I → E) (w : J → I → ℤ) :
    eval x (∑ j, w j) = ∑ j, eval x (w j) := by
  simp only [eval,Finset.sum_apply,sum_smul]
  rw [sum_comm]

lemma cost_sum {J : Type} [Fintype J] (w : J → I → ℤ) (hw : ∀ j, cost (w j) ≤ H) :
    cost (∑ j, w j) ≤ Fintype.card J * H := by
  have h : ∑ j, cost (w j) ≤ Fintype.card J * H :=
    (sum_le_sum (s:=univ) (fun j _ => hw j)).trans_eq (by rw [sum_const,card_univ,smul_eq_mul])
  apply le_trans _ h
  simp only [cost,Finset.sum_apply]
  conv_rhs => rw [sum_comm]
  apply sum_le_sum
  intro i _
  apply (Nat.cast_le (α:=ℤ)).mp
  rw [Nat.cast_sum]
  simp only [← Int.abs_eq_natAbs]
  exact abs_sum_le_sum_abs _ _

#print axioms independent
#print axioms cost_sum
end Cyclic.Orders.Joint.Capacity
end
