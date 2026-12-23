import OrdersModelCube
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Matrix.Basis

/-! Weighted unitriangular matrices. An edge records one unconstrained
off-diagonal entry and has filtration weight equal to its gap. -/

noncomputable section
namespace Cyclic.Orders.Nil.Tri
open Finset
open scoped Classical Matrix BigOperators
set_option autoImplicit false
variable {ι : Type} [Fintype ι]

abbrev Edge (w : ι → ℕ) := {p : ι × ι // w p.1 < w p.2}

def dim (w : ι → ℕ) := Fintype.card (Edge w)

theorem dim_le (w : ι → ℕ) : dim w ≤ (Fintype.card ι)^2 := by
  simpa only [Edge,dim,Fintype.card_prod,pow_two] using
    Fintype.card_le_of_injective (Subtype.val : Edge w → ι × ι) Subtype.val_injective

variable {d : ℕ} [DecidableEq ι]

structure Rep (G : Model d) (w : ι → ℕ) (ρ : Vec d → Matrix ι ι ℝ) : Prop where
  degree : ∀ a, w a ≤ G.step
  shape : ∀ x a b, ¬ w a < w b → ρ x a b = if a = b then 1 else 0
  mul : ∀ x y, ρ (G.mul x y) = ρ x * ρ y
  lattice : ∀ x, integral x → ∀ a b, ∃ n : ℤ, ρ x a b = (n:ℝ)
  level : ∀ n x, G.level n x → ∀ a b, w a < w b → w b < w a + n → ρ x a b = 0
  recover : ∀ i, ∃ a b, w a < w b ∧ ∀ x, ρ x a b = x i
  cont : ∀ a b, Continuous (fun x => ρ x a b)

#print axioms dim_le
end Cyclic.Orders.Nil.Tri
end
