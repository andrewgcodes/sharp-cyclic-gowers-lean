import OrdersDenomMatrixRaw
import OrdersShortRawModel
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Ordered coordinates for the full weighted matrix group. The
coordinate chart preserves the integer lattice in both directions,
and the filtration is exactly vanishing below the prescribed gap. -/

noncomputable section
namespace Cyclic.Orders.Nil.Tri
open Finset
open scoped Classical Matrix BigOperators
set_option autoImplicit false
variable {ι : Type} [Fintype ι]

variable (w : ι → ℕ) [DecidableEq ι] (k : ℕ) (hw : ∀ a, w a ≤ k)

abbrev model := (raw w k hw).model

def matrix (x : Vec (dim w)) := read w ((raw w k hw).encode x)
def coordinates (A : Matrix ι ι ℝ) := (raw w k hw).decode (pack w A)

@[simp] theorem coordinates_matrix (x : Vec (dim w)) :
    coordinates w k hw (matrix w k hw x) = x := by
  rw [coordinates,matrix,pack_read,Raw.decode_encode]

theorem matrix_coordinates {A : Matrix ι ι ℝ}
    (h : ∀ a b, ¬ w a < w b → A a b = if a = b then 1 else 0) :
    matrix w k hw (coordinates w k hw A) = A := by
  rw [matrix,coordinates,Raw.encode_decode,read_pack w h]

theorem matrix_inj : Function.Injective (matrix w k hw) :=
  Function.LeftInverse.injective (coordinates_matrix w k hw)

theorem matrix_mul (x y : Vec (dim w)) :
    matrix w k hw ((model w k hw).mul x y) =
      matrix w k hw x * matrix w k hw y := by
  unfold matrix model
  rw [Raw.encode_mul]
  exact read_join w _ _

@[simp] theorem matrix_zero : matrix w k hw 0 = 1 := by
  rw [matrix,Raw.encode_zero,read_zero]

theorem matrix_inv (x : Vec (dim w)) :
    matrix w k hw ((model w k hw).inv x) = (matrix w k hw x)⁻¹ := by
  symm
  apply Matrix.inv_eq_left_inv
  rw [← matrix_mul,Model.inv_mul,matrix_zero]

theorem matrix_level (n : ℕ) (x : Vec (dim w)) :
    (model w k hw).level n x ↔
      ∀ a b, w a < w b → w b < w a + n → matrix w k hw x a b = 0 := by
  rw [model,Raw.model_level,← Raw.encode_level_iff]
  constructor
  · intro h a b hab hgap
    rw [matrix,read_key w _ hab]
    apply h
    change weight w _ < n
    rw [weight_key]
    omega
  · intro h
    unfold Raw.level
    refine keys w ?_
    intro a b hab hgap
    change weight w _ < n at hgap
    rw [weight_key] at hgap
    have he := h a b hab (by omega)
    rwa [matrix,read_key w _ hab] at he

theorem matrix_integral (x : Vec (dim w)) :
    integral x ↔ ∀ a b, ∃ n : ℤ, matrix w k hw x a b = (n:ℝ) := by
  constructor
  · intro h
    exact entry_integral w ((raw w k hw).encode_integral h)
  · intro h
    rw [← coordinates_matrix w k hw x]
    exact (raw w k hw).decode_integral (fun j => h _ _)

theorem matrix_axis {a b : ι} (h : w a < w b) (s : ℝ) :
    matrix w k hw (axis (key w a b h) s) = 1 + Matrix.single a b s := by
  rw [matrix,Raw.encode_axis,read_axis]

#print axioms matrix_mul
#print axioms matrix_inv
#print axioms matrix_level
#print axioms matrix_integral
end Cyclic.Orders.Nil.Tri
end
