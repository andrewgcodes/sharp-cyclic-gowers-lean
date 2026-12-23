import OrdersRadixRootLift

/-! The real linear functional has no coefficient restriction.
Apply it only after separating the integer remainder from the chosen
lifts. Each omitted term keeps its own original index. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
open Nil (Vec)
open ArrayLift (Whole)
variable {d n U : ℕ} {I J : Type} [Fintype I] [Fintype J]
variable {m : I → ℤ} {H D₀ W₀ : Vec d}
  {D W : I → Vec d} {E V : J → Vec d}


def boundedPart (C : Vec d →ₗ[ℝ] ℝ) (m : I → ℤ) (A₀ : ℝ) (A : I → ℝ)
    (W₀ : Vec d) (W : I → Vec d) :=
  (A₀ + C W₀) + ∑ i, (m i:ℝ) * (A i + C (W i))

theorem root_scalar (C : Vec d →ₗ[ℝ] ℝ) (A₀ : ℝ) (A : I → ℝ) (L : J → ℝ)
    (H W₀ : Vec d) (m : I → ℤ) (W : I → Vec d) (V : J → Vec d) :
    C H + A₀ + (∑ i, (m i:ℝ) * A i) + ∑ j, L j =
      boundedPart C m A₀ A W₀ W + C (rootCarry H m W₀ W V) +
        ∑ j, (L j + C (V j)) := by
  simp only [boundedPart,rootCarry,rootSum,map_sub,map_add,map_sum,map_smul,
    smul_eq_mul,mul_add,sum_add_distrib]
  ring

theorem root_decomposition (C : Vec d →ₗ[ℝ] ℝ) (A₀ : ℝ) (A : I → ℝ) (L : J → ℝ)
    {X : ℝ} (hx : X = C H + A₀ + (∑ i, (m i:ℝ) * A i) + ∑ j, L j)
    (hh : Nil.integral (H - rootSum m D₀ D E)) (h₀ : Nil.integral (D₀-W₀))
    (hd : ∀ i, Nil.integral (D i-W i)) (he : ∀ j, Nil.integral (E j-V j)) :
    Nil.integral (rootCarry H m W₀ W V) ∧
      X = boundedPart C m A₀ A W₀ W + C (rootCarry H m W₀ W V) +
        ∑ j, (L j + C (V j)) :=
  ⟨carry_integral hh h₀ hd he,hx.trans (root_scalar C A₀ A L H W₀ m W V)⟩

#print axioms root_scalar
#print axioms root_decomposition

end Cyclic.Orders.Joint.Radix
end
