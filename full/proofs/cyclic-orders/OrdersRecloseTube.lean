import OrdersRecloseGraph

/-! A long basis vector forces its pullback dual
coordinate into an operator norm neighborhood of the real
row space. The integer condition is exact on every integral
vector. -/
noncomputable section
namespace Cyclic.Orders.Joint.Reclose
open Finset Module
open NearFour (Vec)
open Coord (integral)
open NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k A t : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (χ : Vec d →ₗ[ℝ] V) (M : ℝ)


def Tube (ρ : ℝ) (k : Vec d →ₗ[ℝ] ℝ) :=
  (∀ x, integral x → ∃ n : ℤ, k x = n) ∧
    ∃ α : V →ₗ[ℝ] ℝ, ∀ x, |k x - α (χ x)| ≤ ρ * ‖x‖

def vertical (M : ℝ) : V →ₗ[ℝ] Vec d × V :=
  (0 : V →ₗ[ℝ] Vec d).prod (M • LinearMap.id)

lemma tube_of_long {B K ρ : ℝ} (hB : 0 < B) (hK : K ≤ ρ*B)
    (k : Vec d × V →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ grid χ M, ∃ n : ℤ, k x = n)
    (hk : ∀ x, |k x| * B ≤ K * ‖x‖) :
    Tube χ ρ (k.comp (graph χ M)) := by
  refine ⟨fun x hx => hint _ (graph_mem χ M hx),k.comp (vertical M),?_⟩
  intro x
  have he : graph χ M x - vertical M (χ x) = (x,0) := by
    change (x,M • χ x) - (0,M • χ x) = _
    simp
  rw [LinearMap.comp_apply,LinearMap.comp_apply,← map_sub,he]
  apply le_of_mul_le_mul_right _ hB
  refine (hk (x,0)).trans ?_
  rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),mul_right_comm ρ]
  exact mul_le_mul_of_nonneg_right hK (norm_nonneg x)

#print axioms tube_of_long

end Cyclic.Orders.Joint.Reclose
end
