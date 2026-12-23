import CoordDefs
import GowersGlueDefs

/-! Geometric interface between a fibre descriptor and the sampling argument. -/
noncomputable section
namespace Cyclic.Coord.Fibre
set_option autoImplicit false

def Distance {p k : ℕ} [NeZero p] (B : ℕ) (ρ : Gowers.Glue.DistFn p k) : Prop :=
  ∃ d ≤ B, ∃ G : Model d, G.PresentationHeight (2^B) ∧
    ∃ g : Gowers.Glue.X p k → Vec d, G.Polynomial g ∧
    ∃ R : ℝ, 1 ≤ R ∧ R ≤ (2:ℝ)^B ∧ ∀ x y, ρ x y = R * G.dist (g x) (g y)

end Cyclic.Coord.Fibre
