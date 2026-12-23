import OrdersNearFourDefs

/-! The two entries of a state are its visible argument and the active
projection of its lattice point. All three arguments of the measured
form live in the same active space. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Cubic
open scoped BigOperators
set_option autoImplicit false

variable {V : Type} [AddCommGroup V] [Module ℝ V]

abbrev Form (V : Type) [AddCommGroup V] [Module ℝ V] :=
  V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ

def Blocks (small : V → Prop) (M : ℕ) (x : V) : Prop :=
  ∃ m ≤ M, ∃ u : Fin m → V, (∀ i, small (u i)) ∧ ∑ i, u i = x

def skew (T : Form V) (l x z : V) := T l x z - T x l z

def eval (T : Form V) (p z : V) := T p z z / 2 - T p p z / 2 + T p p p / 6

def phase (T : Form V) (x : V × V) := eval T x.2 x.1

def change (T : Form V) (l : V) (x : V × V) :=
  phase T (x + (l,l)) - phase T x

def increment (T : Form V) (l : V) (x a b : V × V) :=
  change T l (x+a+b) - change T l (x+a) - change T l (x+b) + change T l x

end Cyclic.Orders.NearFour.Exact.Cubic
end
