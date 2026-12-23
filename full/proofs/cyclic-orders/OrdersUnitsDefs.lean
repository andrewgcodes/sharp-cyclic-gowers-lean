import OrdersBalanceProduct
import OrdersShortMixedCoefficient
import OrdersCoordLayer
import OrdersControlTransferBlock

noncomputable section
namespace Cyclic.Orders.Nil.Units
set_option autoImplicit false

structure Presentation {e d : ℕ} (U : Model e) (G : Model d) where
  S : Submodule ℚ (VecQ e)
  q : VecQ e →ₗ[ℚ] VecQ d
  bracket : ∀ x ∈ S, ∀ y ∈ S, U.bracketQ x y ∈ S ∧
    q (U.bracketQ x y) = G.bracketQ (q x) (q y)
  lift : ∀ i : Fin d, ∃ x ∈ S, x ∈ U.layerQ (G.w i) ∧ q x = Pi.single i 1
  grade : ∀ m : ℚ, ∀ x ∈ S, (fun i => m^U.w i * x i) ∈ S
  scale : ∀ m : ℚ, ∀ x y : VecQ e, (fun i => m^U.w i * U.bracketQ x y i) =
    U.bracketQ (fun i => m^U.w i * x i) (fun i => m^U.w i * y i)

def Blocks {d : ℕ} (G : Model d) (D : ℕ) : Prop :=
  ∃ (n : ℕ) (d' : Fin n → ℕ) (J : ∀ i, Model (d' i)), 1 ≤ n ∧ n ≤ D ∧
    (∀ i, (J i).step = G.step ∧ d' i ≤ (G.step+1)^2) ∧
    Nonempty (Presentation (Interleaved.model J) G)

end Cyclic.Orders.Nil.Units
end
