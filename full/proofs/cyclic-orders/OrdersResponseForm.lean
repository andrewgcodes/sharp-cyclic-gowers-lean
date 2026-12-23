import OrdersResponseScalar
import OrdersApexExactFourFinish
import OrdersBracketExactFourResidual
import OrdersNearFourPairs
import OrdersOrderedNearFour

/-! Recover vector-valued affine expressions from a scalar calculation.
Only the visible tuple is rational. Neither the scalar coefficients
nor the values of the hidden lifts need to be rational. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open NearFour (Freiman Separate)
open Sharp (eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

open NearFour (Vec BiAffine Lifts)
open NearFour.Exact.Pivot (axis expansion)
variable {V : Type} [AddCommGroup V] [Module ℝ V] {p r s d n : ℕ}

def GridPoint (p : ℕ) (x : Vec r) := ∀ i, ∃ z : ℤ, (p:ℝ)*x i = z

lemma on_grid [NeZero p] {Z : ZMod p → Vec r} (h : Lifts n Z) (a : ZMod p) :
    GridPoint p (Z a) := by
  intro i
  obtain ⟨t,ht⟩ := h.character i
  obtain ⟨u,hu⟩ := ht a
  refine ⟨((t*a).val:ℤ) + (p:ℤ)*u,?_⟩
  rw [hu,mul_add,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne p))]
  push_cast
  rfl

lemma push_mul [NeZero p] {x : ℝ} (hx : ∃ z : ℤ, (p:ℝ)*x = z)
    (b : ℝ →+ V) (u : ℝ) : b (x*u) = x • b u := by
  obtain ⟨z,hz⟩ := hx
  apply (smul_right_injective V (Nat.cast_ne_zero.mpr (NeZero.ne p) : (p:ℝ) ≠ 0))
  change (p:ℝ) • b (x*u) = (p:ℝ) • (x • b u)
  rw [Nat.cast_smul_eq_nsmul,← map_nsmul,← Nat.cast_smul_eq_nsmul ℝ p (x*u),
    smul_eq_mul,← mul_assoc,smul_smul,hz,Int.cast_smul_eq_zsmul,
    ← smul_eq_mul,Int.cast_smul_eq_zsmul,map_zsmul]

def row (b : ℝ →+ V) (u : Vec r →ₗ[ℝ] ℝ) : Vec r →ₗ[ℝ] V :=
  ∑ i, (LinearMap.proj i : Vec r →ₗ[ℝ] ℝ).smulRight (b (u (axis i)))

lemma row_eq [NeZero p] (b : ℝ →+ V) (u : Vec r →ₗ[ℝ] ℝ)
    {x : Vec r} (hx : GridPoint p x) : row b u x = b (u x) := by
  conv_rhs => rw [← expansion x,map_sum,map_sum]
  simp only [row,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,
    map_smul,smul_eq_mul]
  exact sum_congr rfl fun i _ => (push_mul (hx i) _ _).symm

def matrix (b : ℝ →+ V) (u : Vec r →ₗ[ℝ] Vec s →ₗ[ℝ] ℝ) :
    Vec r →ₗ[ℝ] Vec s →ₗ[ℝ] V :=
  ∑ i, (LinearMap.proj i : Vec r →ₗ[ℝ] ℝ).smulRight (row b (u (axis i)))

lemma matrix_eq [NeZero p] (b : ℝ →+ V) (u : Vec r →ₗ[ℝ] Vec s →ₗ[ℝ] ℝ)
    {x : Vec r} {y : Vec s} (hx : GridPoint p x) (hy : GridPoint p y) :
    matrix b u x y = b (u x y) := by
  conv_rhs => rw [← expansion x,map_sum,LinearMap.sum_apply,map_sum]
  simp only [matrix,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,
    map_smul,LinearMap.smul_apply,smul_eq_mul]
  exact sum_congr rfl fun i _ => by rw [row_eq b _ hy,push_mul (hx i)]

structure Form (r s : ℕ) (V : Type) [AddCommGroup V] [Module ℝ V] where
  const : V
  left : Vec r →ₗ[ℝ] V
  right : Vec s →ₗ[ℝ] V
  bil : Vec r →ₗ[ℝ] Vec s →ₗ[ℝ] V

def Form.eval (P : Form r s V) (x : Vec r) (y : Vec s) :=
  P.const + P.left x + P.right y + P.bil x y

def push (b : ℝ →+ V) (P : BiAffine r s) : Form r s V :=
  ⟨b P.const,row b P.left,row b P.right,matrix b P.bil⟩

lemma push_eq [NeZero p] (b : ℝ →+ V) (P : BiAffine r s)
    {x : Vec r} {y : Vec s} (hx : GridPoint p x) (hy : GridPoint p y) :
    (push b P).eval x y = b (P.eval x y) := by
  simp only [push,Form.eval,BiAffine.eval,row_eq b _ hx,row_eq b _ hy,matrix_eq b _ hx hy,map_add]

#print axioms push_eq
end Cyclic.Orders.Joint.Response
end
