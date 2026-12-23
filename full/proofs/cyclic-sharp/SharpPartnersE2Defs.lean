import SharpGowersRadicalDefs
import SharpDenomPrimitiveDefs
import SharpCoordDualChar
import SharpPartnersBundleDefs

noncomputable section
open MeasureTheory Filter Topology
open scoped Classical ENNReal Matrix
namespace Cyclic.Sharp
set_option autoImplicit false
namespace Lifted.E2
open Coord Vertical
open scoped ComplexConjugate InnerProductSpace

variable {d m s n : ℕ} {M : Mat d m} {P : Z d → Cover d m → ℝ}
variable {Q : Cover d m → ℂ} {i : Primitive d s} {b : LinearMap.BilinForm ℝ (Vec d)}
variable {τ : Z s →+ Ext.Dual M}

def v (i : Primitive d s) (z : Torus s) : Cover d m := (i.re (Ext.rep z),0)

def β (i : Primitive d s) (b : LinearMap.BilinForm ℝ (Vec d)) (z : Torus s) (x : Cover d m) :=
  b x.1 (i.re (Ext.rep z))

/-- Transformation under a change of representative of the shift. -/
def Period (M : Mat d m) (Q : Cover d m → ℂ) (i : Primitive d s)
    (b : LinearMap.BilinForm ℝ (Vec d)) (τ : Z s →+ Ext.Dual M) : Prop :=
  ∀ n : Z s, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x, Q (x + (i.re (realZ n),0)) =
    c * Gowers.e (b x.1 (i.re (realZ n))) * conj (Ext.char (τ n) (Ext.lift M x)) * Q x

def weight (M : Mat d m) (Q : Cover d m → ℂ) (i : Primitive d s)
    (b : LinearMap.BilinForm ℝ (Vec d)) (τ : Z s →+ Ext.Dual M) (a : Bundle τ) : ℝ :=
  ‖Ext.hat (correctedK M Q (v i) (β i b) a.base) a.label‖^2

def Capture : Prop :=
  ∃ C : ℕ, ∀ {d m s n : ℕ} {M : Mat d m} {P : Z d → Cover d m → ℝ}
    {Q : Cover d m → ℂ} {i : Primitive d s} {b : LinearMap.BilinForm ℝ (Vec d)}
    {τ : Z s →+ Ext.Dual M},
    2 ≤ n → Data M P Q → Gauge M Q (v i) (β i b) → Period M Q i b τ →
    eps n ≤ (∫ z, ∫ ξ, ‖Ext.hat (correctedK M Q (v i) (β i b) z) ξ‖^4
      ∂Ext.μ Mᵀ ∂haar s) →
    (∀ {r : ℕ} (g : Ext.Dual M →+ Z r) (A : Matrix (Fin r) (Fin s) ℤ),
      Measurable g → Function.Surjective g → (∀ z, g (τ z) = A *ᵥ z) → A.rank ≤ C*n) ∧
    (∀ {r : ℕ} (g : Ext.Dual M →+ Z r), Measurable g → (∀ z, g (τ z) = 0) →
      ∃ W : Finset (Z r), rank W ≤ 4567104*n ∧
        eps (4567104*n) ≤ ∫ z, ∫ ξ in {ξ | g ξ ∈ W},
          ‖Ext.hat (correctedK M Q (v i) (β i b) z) ξ‖^4 ∂Ext.μ Mᵀ ∂haar s)

end Lifted.E2
end Cyclic.Sharp
end
