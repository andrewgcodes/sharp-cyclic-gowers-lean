import OrdersDenomDefs

/-! The all-vertices version of the entropy and rank estimates. -/
noncomputable section
namespace Cyclic.Orders.Near
open Finset Sharp
open scoped Classical BigOperators RealInnerProductSpace
set_option autoImplicit false
variable {d k n : ℕ} {Ω H V : Type} [Fintype Ω] [Fintype H]

def Star (ν : Law Ω) (X : Word d → Ω → H) : Prop :=
  ∀ μ : Law Ω, sublaw μ ν → ((d:ℝ)+1) * (𝔼 w, divAt μ ν (X w)) ≤ 2*μ.KL ν

def Wide (k d : ℕ) : Prop :=
  ∀ (f : Word d → ℝ), low (k+1) f → ∀ w : Word d,
    1/(4*9^k:ℝ) ≤ Cube.pr (fun u => f w ^ 2 ≤ 2*((d:ℝ)+1)^k * f u ^ 2)

def NearSparse (k : ℕ) (ε : ℝ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {n : ℕ}, 2 ≤ n → ∀ {H V : Type}
    [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
    (A : H → Prop) (q : H → V),
    eps n ≤ Cube.pr (exactCube (d := k+1) A q) →
    ∃ S : H → Prop, (∀ x, S x → A x) ∧ eps (C*n) ≤ Cube.pr S ∧
      ∃ R : ℕ, On q S R ∧ (R:ℝ) ≤ (C:ℝ)*(n:ℝ)^((k:ℝ)+ε)

end Cyclic.Orders.Near
end
