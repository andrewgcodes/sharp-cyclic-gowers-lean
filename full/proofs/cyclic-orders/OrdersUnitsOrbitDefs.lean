import OrdersAgreementDefs
import OrdersNetworkQuantAction

/-! Interface for lifting a polynomial and its circle coefficient into
the translation module. The top coordinates are prescribed simultaneously.
The coherent and pointwise bases differ by a controlled lattice element. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Trans
open Nil
open scoped Classical
set_option autoImplicit false

def Witness {d : ℕ} {H : Type} [AddCommGroup H] (G : Model d) (Q : Bin.Index G)
    (D k B : ℕ) (r : H → Vec d) (v Z : H → ℝ) : Prop :=
  NP D B Z ∧ ∀ x : H, ∀ h : Fin k → H,
    ∃ (g : Vertex k → Vec d) (V : Vertex k → Quant.Coeff G)
      (γ : Vertex k → Vec d) (W : Vertex k → Quant.Coeff G),
      G.Cube g ∧ (∀ i, BoolPoly (D - Bin.grade G i) (fun u => V u i)) ∧
      ∀ u, integral (γ u) ∧ ‖γ u‖ ≤ (2:ℝ)^B ∧ ‖G.inv (γ u)‖ ≤ (2:ℝ)^B ∧
        Quant.Whole G (W u) ∧ (∀ i, |W u i| ≤ (2:ℝ)^B) ∧
        r (affine x h u) = G.mul (g u) (γ u) ∧
        (∀ i, Bin.grade G i = G.step → V u i + W u i = if i=Q then v (affine x h u) else 0) ∧
        Z (affine x h u) = Quant.read G (V u) 0 + Quant.read G (W u) (g u)

def Orbit (e D k : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {H₀ H : Type} [AddCommGroup H₀] [AddCommGroup H] {L d : ℕ},
    2 ≤ L → d ≤ L → ∀ (G : Model d), G.step = e → G.ChartBound ((2:ℝ)^L) →
    ∀ (Q : Bin.Index G), Bin.grade G Q = e →
    ∀ (π : H₀ →+ H), Function.Surjective π →
    ∀ (r : H → Vec d) (v : H → ℝ), (∀ x, ‖r x‖ ≤ (2:ℝ)^L) → (∀ x, |v x| ≤ (2:ℝ)^L) →
    ∀ (g : H₀ → Vec d) (l : H₀ → ℝ),
      (∀ (j : ℕ) x (h : Fin j → H₀), G.Cube (fun u => g (affine x h u))) →
      (∀ (j : ℕ) x (h : Fin j → H₀), BoolPoly (D-e) (fun u => l (affine x h u))) →
      (∀ x, G.EquivMod (g x) (r (π x))) → (∀ x, ∃ z : ℤ, l x - v (π x) = z) →
      (∀ x y, π x = π y → ∀ z, integral z → ∃ j : ℤ,
        (l y - l x) * Bin.mon Q.val (G.mul z (G.inv (g x))) = j) →
      ∃ Z, Witness G Q D k (L^C) r v Z

end Cyclic.Orders.Agreement.Trans
end
