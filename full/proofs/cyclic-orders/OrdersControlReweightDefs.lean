import OrdersShortBCH

/-! Rational filtrations on a fixed ordered group. All maps in the
conclusion preserve and detect the original lattice. -/
noncomputable section
namespace Cyclic.Orders.Nil
set_option autoImplicit false
variable {d : ℕ}

def Reweight : Prop :=
  ∀ {d : ℕ} (G : Model d) (P : ℕ → Submodule ℚ (VecQ d)) (s : ℕ),
    Antitone P → P (s+1) = ⊥ → (∀ i, G.layerQ i ≤ P i) →
    (∀ i j, ∀ x ∈ P i, ∀ y ∈ P j, G.bracketQ x y ∈ P (i+j)) →
      ∃ H : Model d, H.step = s ∧ ∃ π : G.Hom H, Continuous π.toFun ∧
        Function.Bijective π.toFun ∧ (∀ x, integral (π.toFun x) ↔ integral x) ∧
        ∀ i x, H.level i (π.toFun x) ↔ G.log x ∈ realSpace (P i)

namespace Reweight
structure Chart (P : ℕ → Submodule ℚ (VecQ d)) (s : ℕ) where
  w : Fin d → ℕ
  positive : ∀ i, 1 ≤ w i
  degree : ∀ i, w i ≤ s
  sorted : Monotone w
  f : VecQ d ≃ₗ[ℚ] VecQ d
  col : ∀ i, f.symm (Pi.single i 1) ∈ P (w i)
  row : ∀ n x, x ∈ P n → ∀ i, w i < n → f x i = 0

end Reweight
end Cyclic.Orders.Nil
