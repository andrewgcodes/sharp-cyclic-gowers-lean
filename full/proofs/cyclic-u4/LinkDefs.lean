import CoordDefs

/-! Intermediate polynomial tests with a joint bound on dimension and bit costs. -/
noncomputable section
namespace Cyclic.Coord
set_option autoImplicit false

def Test {H : Type} [AddCommGroup H] (B : ℕ) (f : H → ℂ) : Prop :=
  ∃ d ≤ B, ∃ G : Model d, G.PresentationHeight (2^B) ∧
    ∃ g : H → Vec d, G.Polynomial g ∧ ∃ F, G.Decoder 1 ((2:ℝ)^B) F ∧
      ∀ x, F (g x) = f x

def TestReal {H : Type} [AddCommGroup H] (B : ℕ) (f : H → ℝ) : Prop :=
  Test B (fun x => (f x : ℂ))

end Cyclic.Coord
