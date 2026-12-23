import OrdersUnitsNearFourAffine
import OrdersApexNearFourGroup
import OrdersDescentNearFourDefs

/-! A lifted additive tuple gives a genuine polynomial quotient orbit.
The cube lift is made on all its visible coordinates jointly. -/
noncomputable section
namespace Cyclic.Orders.NearFour.ShearHom
open scoped Classical Matrix
set_option autoImplicit false
variable {r s : ℕ} (B : ShearHom r s)

lemma matrix_atOne (u : Vec r) :
    (shear r s).matrix 1 (B.atOne u) = fun _ => B.B u :=
  (shear r s).matrix_coords 1 (B.valid u)

theorem atOne_add (u v : Vec r) :
    B.atOne (u+v) = ((shear r s).model 1).mul (B.atOne u) (B.atOne v) := by
  apply (shear r s).matrix_inj 1
  rw [B.matrix_atOne,Pattern.matrix_mul,B.matrix_atOne,B.matrix_atOne,B.add]
  rfl

theorem atOne_integral {u : Vec r} (hu : Nil.integral u) : Nil.integral (B.atOne u) := by
  rw [Pattern.matrix_integral (shear r s) 1,B.matrix_atOne]
  exact fun _ => B.lattice _ hu

theorem atOne_equiv {u v : Vec r} (h : Nil.integral (v-u)) :
    ((shear r s).model 1).EquivMod (B.atOne u) (B.atOne v) := by
  have hh := ((shear r s).model 1).equiv_mul (B.atOne_integral h) (B.atOne u)
  rw [← B.atOne_add,add_sub_cancel] at hh
  exact hh

theorem atOne_cube {j : ℕ} {g : Nil.Vertex j → Vec r}
    (hg : ∀ i, Nil.BoolPoly 1 (fun t => g t i)) :
    ((shear r s).model 1).Cube (fun t => B.atOne (g t)) :=
  (shear r s).coords_cube 1 (M := fun t _ => B.B (g t)) (fun _ => B.valid _)
    (fun _ i l _ => B.graded (Coord.BoolPoly.grading j) (u := g) hg i l)

theorem atOne_polynomial {H : Type} [AddCommGroup H] {f : H → Vec r} (hf : AffineLift f) :
    ((shear r s).model 1).Polynomial (fun x => B.atOne (f x)) := by
  intro j x h
  obtain ⟨g,hg,hi⟩ := hf.cube j x h
  exact ⟨_,B.atOne_cube hg,fun u => B.atOne_equiv (hi u)⟩

#print axioms atOne_add
#print axioms atOne_cube
#print axioms atOne_polynomial
end Cyclic.Orders.NearFour.ShearHom
end
