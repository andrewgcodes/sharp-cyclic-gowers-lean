import SharpPartnersBridgeDirect
import SharpNetworkTransportDefs

noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical ENNReal ComplexConjugate Matrix
namespace Cyclic.Sharp.Lifted
open Euclid (Three Four)
open Cyclic.Sharp.Star (Param law)
set_option autoImplicit false

open UnitAddTorus

/-- Restrict the third derivative direction to a torus annihilating
the prescribed frequency list. Every adapted split gives the bound. -/
def RestrictionStatement : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {d m n : ℕ} (M : Mat d m)
    (P : Z d → Cover d m → ℝ) (Q : Cover d m → ℂ)
    (T : Param (Ext M) → ℂ) (V : Finset (Z d)),
    2 ≤ n → M.rank ≤ n → Data M P Q →
    (∀ a, Summable (fun l => ‖value M Q (Ext.mk M a l)‖^2)) →
    (∀ a, (∑' l, ‖value M Q (Ext.mk M a l)‖^2) ≤ 1) →
    Reflect.Phase T → (∀ z, raw4 Q z = Reflect.integrand T (Reflect.same (value M Q)) z) →
    eps n ≤ (Reflect.mixed (Ext.μ M) T (Reflect.same (value M Q))).re →
    ∃ W : Finset (Z d), V ⊆ W ∧ rank W ≤ C*n + rank V ∧ (∀ i, M.row i ∈ W) ∧
      ∀ u : Split (Split.freq W),
      eps (C*n) ≤ ∫ t, ∫ q,
        ‖Signal.S (Ext.μ M) (J Q) (Ext.lift M (u.realEquiv.symm (0,Ext.rep t),0)) q‖^2
        ∂(Ext.μ M).prod (Ext.μ M) ∂haar (d-(Split.freq W).rank)

end Cyclic.Sharp.Lifted
end
