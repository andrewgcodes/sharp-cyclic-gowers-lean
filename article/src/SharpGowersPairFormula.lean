import SharpGowersPairCycle
import SharpGowersPairLabels
import SharpPartnersRareDefs

/-! The lower-degree model has exactly the two kinds of leading
characters needed in the rarity argument. -/
noncomputable section
namespace Cyclic.Sharp.Balance.Pair
open Coord Vertical
open MeasureTheory (Measure)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {d p : ℕ} (G : Model d)

variable (k : ℕ)


lemma test_degree (L : Test (model G k)) : L.k = 1 ∨ L.k = 2 := by
  have h : L.k ≤ 2 := by
    by_contra! hn
    apply L.ne
    exact funext fun i => L.support i (ne_of_lt (lt_of_le_of_lt (wt_bounds G k i).2 hn))
  have := L.pos
  omega

theorem formula : PairFormula G (model G k) (cycle G k) := by
  intro L
  rcases test_degree G k L with hL | hL
  · obtain ⟨u,l,hn,he⟩ := first_labels G k L hL
    refine Or.inl ⟨u,l,hn,?_⟩
    intro p g h
    rw [Test.value,hL]
    simp only [lead,map_sub (pairing L.l),cycle_path,he,Int.cast_one,Int.cast_zero,
      one_smul,zero_smul,map_zero,add_zero,sub_zero]
    simp only [firstValue,g.lead_one,g.lead_two,Cycle.t,smul_smul,mul_comm (h:ℝ) 2]
  · obtain ⟨l,u,hn,hC,hD,he⟩ := second_labels G k L hL
    refine Or.inr ⟨l,u,hn,hC,hD,?_⟩
    intro p g h
    have hv := g.shift_v h u hD
    rw [Test.value,hL,secondValue,g.lead_two,g.lead_three]
    simp only [lead,map_add (pairing L.l),map_sub (pairing L.l),map_smul (pairing L.l),
      cycle_path,he,Int.cast_ofNat,Int.cast_zero,
      Int.cast_one,map_add,map_smul,smul_eq_mul]
    rw [map_sub] at hv
    simp only [map_sub]
    linear_combination 2 * hv

#print axioms formula

end Cyclic.Sharp.Balance.Pair
end
