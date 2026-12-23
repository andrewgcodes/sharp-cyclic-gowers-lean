import OrdersGowersExactFourDefs
import GowersChoice
import OrdersFibreExactFourKernelDefs

noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

def Measured : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∃ R : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], R ≤ p → ∀ f : ZMod p → ℝ, Glue.unit f →
    eps (A*t^8) ≤ U 4 (fun x => (f x:ℂ)) →
    ∃ m r : ℕ, ∃ (γ : Fin m → ZMod p) (χ : Fin r → ZMod p) (Z : ZMod p → Vec m)
      (T : Tri m) (s₁ s₂ : ZMod p) (E : ZMod p × ZMod p → Prop),
      r ≤ C*t^10 ∧ Packet (C*t^8) f γ χ Z T s₁ s₂ E

namespace Test
variable {p m : ℕ}

def vec (γ : Fin m → ZMod p) (y : ZMod p) : Vec m := fun i => center (γ i*y)

def bias [NeZero p] (γ : Fin m → ZMod p) (w f : ZMod p → ℝ)
    (h : ZMod p × ZMod p) (V : Vec m → ℝ) : ℝ :=
  (𝔼 y, (w y:ℂ) * ((autocorrR (faceFn f ![h.1,h.2]) y:ℂ) * e (-V (vec γ y)))).re

abbrev Form (m : ℕ) := Vec m →ₗ[ℝ] ℝ
abbrev Index (p : ℕ) := ZMod p × ZMod p

def mean [NeZero p] (γ : Fin m → ZMod p) (w f : ZMod p → ℝ)
    (V : Index p → Form m) : ℝ := 𝔼 h, bias γ w f h (V h)

end Test
end Cyclic.Orders.NearFour.Exact
end
