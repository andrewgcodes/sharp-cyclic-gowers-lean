import OrdersCoordIdealCentral

/-! To intersect an arbitrary family with D, at most dim D members
are needed. Each additional ideal costs at most its own codimension. -/
noncomputable section
namespace Cyclic.Orders.Nil
open Finset Module Cyclic.Sharp.Vertical
open scoped Classical commutatorElement
set_option autoImplicit false
variable {d R S : ℕ} {G : Model d} {D K W : Submodule ℚ (VecQ d)}

namespace Model

def smallIdeals (G : Model d) (S : ℕ) : Set (Submodule ℚ (VecQ d)) :=
  {W | G.ideal W ∧ finrank ℚ (VecQ d ⧸ W) ≤ S}

theorem finite_intersection (D : Submodule ℚ (VecQ d)) (P : Set (Submodule ℚ (VecQ d))) :
    ∃ A : Finset (Submodule ℚ (VecQ d)), (↑A : Set _) ⊆ P ∧ A.card ≤ finrank ℚ D ∧
      D ⊓ A.inf id = D ⊓ sInf P := by
  suffices ∀ n : ℕ, ∀ E : Submodule ℚ (VecQ d), finrank ℚ E ≤ n →
      ∃ A : Finset (Submodule ℚ (VecQ d)), (↑A : Set _) ⊆ P ∧ A.card ≤ n ∧
        E ⊓ A.inf id = E ⊓ sInf P from this _ D le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro E hE
    by_cases h : E ≤ sInf P
    · exact ⟨∅,by simp,by simp,by simp [inf_eq_left.mpr h]⟩
    obtain ⟨W,hW,hne⟩ : ∃ W ∈ P, ¬E ≤ W := by
      by_contra! he
      exact h (le_sInf he)
    have hlt : E ⊓ W < E := lt_of_le_not_ge inf_le_left (fun he => hne (he.trans inf_le_right))
    have hf := (Submodule.finrank_lt_finrank_of_lt hlt).trans_le hE
    obtain ⟨A,hA,hcard,he⟩ := ih _ hf _ le_rfl
    refine ⟨insert W A,?_,(card_insert_le W A).trans (by omega),?_⟩
    · intro T ht
      rcases mem_insert.mp ht with rfl|ht
      · exact hW
      exact hA ht
    rw [inf_insert,id_eq,← inf_assoc,he,inf_assoc,inf_eq_right.mpr (sInf_le hW)]

lemma cut_cost (A : Finset (Submodule ℚ (VecQ d)))
    (h : (↑A : Set _) ⊆ G.smallIdeals S) :
    G.ideal (A.inf id) ∧ finrank ℚ (VecQ d ⧸ A.inf id) ≤ A.card*S := by
  induction A using Finset.induction_on with
  | empty =>
    rw [inf_empty,card_empty,Nat.zero_mul]
    refine ⟨G.ideal_top,?_⟩
    have he := (⊤ : Submodule ℚ (VecQ d)).finrank_quotient_add_finrank
    rw [finrank_top] at he
    omega
  | @insert W A hw ih =>
    have hh : G.ideal W ∧ finrank ℚ (VecQ d ⧸ W) ≤ S := h (mem_insert_self W A)
    obtain ⟨hi,hc⟩ := ih (fun _ hA => h (mem_insert_of_mem hA))
    rw [inf_insert,id_eq,card_insert_of_notMem hw,Nat.succ_mul,add_comm]
    exact ⟨hh.1.inf hi,(codim_inf_le _ _).trans (Nat.add_le_add hh.2 hc)⟩

theorem ideal_cut (hK : G.ideal K) (hk : finrank ℚ (VecQ d ⧸ K) ≤ R)
    (hd : finrank ℚ D ≤ R) (S : ℕ) :
    ∃ A : Finset (Submodule ℚ (VecQ d)), (↑A : Set _) ⊆ G.smallIdeals S ∧ A.card ≤ R ∧
      D ⊓ A.inf id = D ⊓ sInf (G.smallIdeals S) ∧ G.ideal (K ⊓ A.inf id) ∧
        finrank ℚ (VecQ d ⧸ (K ⊓ A.inf id)) ≤ R + R*S := by
  obtain ⟨A,hA,hcard,he⟩ := finite_intersection D (G.smallIdeals S)
  obtain ⟨hi,hc⟩ := cut_cost A hA
  exact ⟨A,hA,hcard.trans hd,he,hK.inf hi,(codim_inf_le _ _).trans
    (Nat.add_le_add hk (hc.trans (Nat.mul_le_mul_right S (hcard.trans hd))))⟩

#print axioms finite_intersection
#print axioms ideal_cut
end Model
end Cyclic.Orders.Nil
end
