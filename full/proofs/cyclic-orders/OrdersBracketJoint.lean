import OrdersBracket
import OrdersBracketRank

noncomputable section
namespace Cyclic.Orders.Nil.Model
open Blocks
set_option autoImplicit false
variable {d : ℕ}

theorem blocks_of_jointRank (G : Model d) (hk : 1 ≤ G.step) :
    ∃ (n : ℕ) (f : Fin n → Shape G.step), 1 ≤ n ∧ n ≤ 2^G.step * G.jointRank + 1 ∧
      ∃ P : Units.Presentation (ambient f) G,
        ∀ i, (P.S ⊓ (ambient f).layerQ i).map P.q = G.layerQ i :=
  ((G.jointCost_iff _).mpr le_rfl).filtered_blocks hk

#print axioms blocks_of_jointRank
end Cyclic.Orders.Nil.Model
end
