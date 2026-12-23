import SharpPartnersRareAffine

noncomputable section
namespace Cyclic.Sharp.Balance
open Coord Vertical
open scoped Classical BigOperators
set_option autoImplicit false

variable {d e p : ℕ} {G : Model d} {H : Model e}
variable {ι : ∀ {p : ℕ}, Cycle G p → ℤ → Cycle H p}

open Counting

lemma Rarity.union
    (hr : ∀ L : Test H, Rare G (fun g h => L.value (ι g h).path))
    (S : Finset (Test H)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (T : Finset (Test G)) (N : ℕ), ∀ (p : ℕ) [NeZero p], N ≤ p →
    ∀ g : Cycle G p, Avoid T g.path →
      (𝔼 h : ZMod p, if Avoid S (ι g (h.val:ℤ)).path then (0:ℝ) else 1) ≤ ε := by
  let δ := ε / (S.card + (1:ℝ))
  have hδ : 0 < δ := by unfold δ; positivity
  have hsum : size S * δ ≤ ε := by
    rw [size,Fintype.card_coe]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  choose T N h using fun L : S => hr L.val δ hδ
  refine ⟨Finset.univ.biUnion T,Finset.univ.sup N,?_⟩
  intro p _ hp g ha
  have he (L : S) : Cube.pr (fun x : ZMod p => L.val.hit (ι g x.val).path) ≤ δ := by
    have hn := (Finset.le_sup (f := N) (Finset.mem_univ L)).trans hp
    refine h L p hn g (fun K hK => ha K ?_)
    exact Finset.mem_biUnion.mpr ⟨L,Finset.mem_univ _,hK⟩
  have hu := (Cube.pr_union_bound he).trans hsum
  rw [Gowers.pr_expect] at hu
  apply le_trans _ hu
  apply Finset.expect_le_expect
  intro x _
  by_cases hx : Avoid S (ι g (x.val:ℤ)).path
  · rw [if_pos hx]
    split <;> norm_num
  · rw [if_neg hx]
    unfold Avoid at hx
    push Not at hx
    obtain ⟨L,hL,ht⟩ := hx
    rw [if_pos ⟨⟨L,hL⟩,ht⟩]

#print axioms Rarity.union

end Cyclic.Sharp.Balance
end
