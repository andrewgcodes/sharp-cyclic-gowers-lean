import OrdersApexNearFourDefs

/-! A translation representation on the sparse cubic matrix pattern.
The pair rows use ordered ordinary products, including both orientations.
A right integer shift is a change of representative of the orbit. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Letter
open scoped Classical Matrix
set_option autoImplicit false

abbrev ShearMatrix (r s : ℕ) := Matrix (Letter r s) (Letter r s) ℝ

structure ShearHom (r s : ℕ) where
  B : Vec r → ShearMatrix r s
  zero : B 0 = 1
  add : ∀ u v, B (u+v) = B u * B v
  valid : ∀ u, (shear r s).Valid 1 (fun _ => B u)
  lattice : ∀ u, Nil.integral u → ∀ i j, ∃ z : ℤ, B u i j = (z:ℝ)
  graded : ∀ {X : Type} (D : Nil.Grading X) {u : X → Vec r},
    (∀ i, D.deg 1 (fun t => u t i)) → ∀ i j,
      D.deg (i.wt - j.wt) (fun t => B (u t) i j)
  x_base : ∀ u i, B u (.x i) .base = u i
  pair_base : ∀ u i j, B u (.pair i j) .base = u i * u j
  pair_x : ∀ u i j k, B u (.pair i j) (.x k) =
    (if i=k then u j else 0) + (if j=k then u i else 0)

def AffineLift {H : Type} [AddCommGroup H] {r : ℕ} (f : H → Vec r) : Prop :=
  ∀ x y, Nil.integral (f x + f y - f (x+y))

end Cyclic.Orders.NearFour
end
