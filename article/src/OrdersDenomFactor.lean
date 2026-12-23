import OrdersDenomQuotChart
import OrdersDenomQuotSpace
import OrdersShortLattice

/-! Every rational ideal gives an ordered factor of the expected
dimension. Both the filtration and the genuine lattice map onto the
target. A continuous kernel-invariant function descends continuously. -/

noncomputable section
namespace Cyclic.Orders.Nil
open Module Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d e : ℕ}

namespace Model
variable (G : Model d) (W : Submodule ℚ (VecQ d))

theorem factor (h : G.ideal W) : G.Factor W := by
  obtain ⟨e,_,⟨P⟩⟩ := quotient_basis W
  exact P.factor_of_chart G h (P.target_lat G h).straighten

theorem factor_readout (h : G.ideal W) (f : G.Readout) (hf : G.invariantBy W f) :
    ∃ (e : ℕ) (H : Model e), H.step = G.step ∧ e = finrank ℚ (VecQ d ⧸ W) ∧
      ∃ (π : G.Hom H) (hπ : Strict π),
        (∀ x, π.toFun x = 0 ↔ G.log x ∈ realSpace W) ∧
        ∃ g : H.Readout, ∀ x, g (hπ.induced x) = f x := by
  obtain ⟨a,H,hs,hd,π,hπ,hker⟩ := G.factor W h
  exact ⟨a,H,hs,hd,π,hπ,hker,hπ.descend f (fun z hz => hf z ((hker z).mp hz))⟩

#print axioms factor
#print axioms factor_readout
end Model
end Cyclic.Orders.Nil
end
