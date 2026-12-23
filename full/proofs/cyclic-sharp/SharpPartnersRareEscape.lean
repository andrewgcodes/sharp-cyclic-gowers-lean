import SharpPartnersRareValues
import SharpPartnersRareUnion
import SharpShortEscapeDefs
import SharpCoordCycle

noncomputable section
namespace Cyclic.Sharp.Balance
open Coord Vertical
open scoped Classical BigOperators
set_option autoImplicit false

variable {d e p : ℕ} {G : Model d} {H : Model e}
variable {ι : ∀ {p : ℕ}, Cycle G p → ℤ → Cycle H p}

namespace Rarity

theorem first_skew (esc : EscapeStatement) (k : Z (count G 1)) {l : Z (count G 2)}
    (hC : ¬∀ a b, pairing l (C G a b) = 0) :
    Rare G (fun g h => firstValue G k l g h) := by
  intro ε hε
  obtain ⟨S,hs,h⟩ := esc (obstructionForm G l) (obstruction_integral l)
    (obstruction_nonsymmetric hC) ε hε
  let T : S → Test G := fun a => Test.one G a.val (hs _ a.property)
  refine ⟨Finset.univ.image T,0,?_⟩
  intro p _ _ g ha
  have hS (a : Z (count G 1)) (ha' : a ∈ S) : ¬∃ z : ℤ, pairing a g.a = z := by
    have hn := ha (T ⟨a,ha'⟩) (Finset.mem_image_of_mem T (Finset.mem_univ _))
    simpa only [Test.hit,T,eval_one,g.lead_one] using hn
  simp only [first_expansion,g.lead_one]
  exact h p g.a g.integral_a hS (pairing k g.a) (pairing l (part G 2 (lead 2 g.path)))

theorem first (esc : EscapeStatement) {k : Z (count G 1)} {l : Z (count G 2)}
    (hne : k ≠ 0 ∨ l ≠ 0) : Rare G (fun g h => firstValue G k l g h) := by
  by_cases hC : ∀ a b, pairing l (C G a b) = 0
  · exact first_affine hne hC
  · exact first_skew esc k hC

theorem single (esc : EscapeStatement) (hι : PairFormula G H ι) (L : Test H) :
    Rare G (fun g h => L.value (ι g h).path) := by
  rcases hι L with ⟨k,l,hne,he⟩ | ⟨l,μ,hne,hC,hD,he⟩
  · simp only [he]
    exact first esc hne
  · simp only [he]
    exact second hne hC hD

#print axioms first_skew
#print axioms single
end Rarity

theorem pair_rare_of_escape (esc : EscapeStatement) (hι : PairFormula G H ι)
    (S : Finset (Test H)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (T : Finset (Test G)) (N : ℕ), ∀ (p : ℕ) [NeZero p], N ≤ p →
    ∀ g : Cycle G p, Avoid T g.path →
      (𝔼 h : ZMod p, if Avoid S (ι g (h.val:ℤ)).path then (0:ℝ) else 1) ≤ ε :=
  Rarity.union (Rarity.single esc hι) S hε

#print axioms pair_rare_of_escape

end Cyclic.Sharp.Balance
end
