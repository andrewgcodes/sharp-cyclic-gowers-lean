import OrdersPartnersNearFourBatch
import OrdersNetworkNearFourPower

noncomputable section
namespace Cyclic.Orders.NearFour
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


namespace Kernel

def Noise : Prop :=
  ∀ b : ℕ, 1 ≤ b → ∃ C : ℕ, 1 ≤ C ∧ ∀ A : ℕ, 1 ≤ A → ∃ n₀ : ℕ,
  ∀ n : ℕ, 2 ≤ n → n₀ ≤ n → ∃ m r : ℕ, A*n ≤ m ∧ r ≤ 2^n ∧
  ∀ {G I : Type} [Fintype G] [AddCommGroup G] [Fintype I],
  Real.log (Fintype.card G) ≤ (n:ℝ)^3 → ∀ (p : Law I) (N : Law G) (V : I → Law G),
    N.rd N ≤ (b:ℝ)*n → N.cost (p.bind (fun i => convPow ((V i).dif (V i)) r)) ≤ (b:ℝ)*n →
    ∃ (Ω : Type) (_ : Fintype Ω) (μ F : Law Ω) (R : Ω → I → Prop) (P : Ω → Law G),
      Batch p μ R m ∧ F.dominated id μ ∧ F.KL μ ≤ ((C*m*n:ℕ):ℝ) ∧
      1/2 ≤ F.probability (fun f => N.cost (P f) ≤ (C:ℝ)*n) ∧
      ∀ f i, R f i → ∀ y : Fourier.Char G,
        ‖∑ z, ((P f).mass z:ℂ)*y z‖ ≤ ‖∑ z, (((V i).dif (V i)).mass z : ℂ)*y z‖

end Kernel

end Cyclic.Orders.NearFour
end
