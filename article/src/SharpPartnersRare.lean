import SharpPartnersRareEscape
import SharpShortEscape

/-! A finite family of paired tests generates a finite obstruction
list on the original model. Uniformity covers all large periods. -/
noncomputable section
namespace Cyclic.Sharp.Balance
open Coord
open scoped Classical BigOperators
set_option autoImplicit false
variable {d e p : ℕ} {G : Model d} {H : Model e}
variable {ι : ∀ {p : ℕ}, Cycle G p → ℤ → Cycle H p}

theorem pair_rare (hι : PairFormula G H ι) (S : Finset (Test H)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (T : Finset (Test G)) (N : ℕ), ∀ (p : ℕ) [NeZero p], N ≤ p →
    ∀ g : Cycle G p, Avoid T g.path →
      (𝔼 h : ZMod p, if Avoid S (ι g (h.val:ℤ)).path then (0:ℝ) else 1) ≤ ε :=
  pair_rare_of_escape escape_statement hι S hε

#print axioms pair_rare
end Cyclic.Sharp.Balance
end
