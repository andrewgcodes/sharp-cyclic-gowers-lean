import OrdersDescentNearFourNormalize
import OrdersApexNearFour

/-! Synchronized products of translated orbits. All corrections are
constant in the live parameters. The unmarked matrix entries agree as
real numbers even on the lifts of every cube. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Align
open scoped Classical Matrix
set_option autoImplicit false
variable {r s m : ℕ} [NeZero m] {H : Type} [AddCommGroup H] (B : ShearHom r s)

def offset (v : Vec r) := (shear r s).coords 1 (fun _ => left (B.B (-frac v)))
def adjust (v : Vec r) := (shear r s).coords 1 (fun _ => right (B.B (-frac v)))

lemma adjust_int (v : Vec r) : Nil.integral (adjust B v) :=
  (shear r s).coords_integral 1 (fun _ => right_int _)

def single (v u : Vec r) :=
  ((shear r s).model 1).mul (((shear r s).model 1).mul (offset B v) (B.atOne (u + frac v))) (adjust B v)

lemma common (v u : Vec r) (i j : Letter r s) (hn : ¬i.mark j) :
    (shear r s).matrix 1 (single B v u) 0 i j = B.B u i j := by
  have hv : valid (B.B (-frac v)) := B.valid _
  rw [single,(shear r s).matrix_mul,(shear r s).matrix_mul,offset,adjust,(shear r s).matrix_coords 1 hv.left_valid,
    (shear r s).matrix_coords 1 (right_valid _),B.matrix_atOne,Pi.mul_apply,Pi.mul_apply]
  rw [aligned hv (B.valid _) i j hn,← B.add,show -frac v + (u + frac v) = u by abel]

def groupMatrix (v : Fin m → Vec r) (u : Vec r) (t : Fin m) := (shear r s).matrix 1 (single B (v t) u) 0

omit [NeZero m] in
lemma group_valid (v : Fin m → Vec r) (u : Vec r) : (shear r s).Valid m (groupMatrix B v u) := by
  refine ⟨fun t => ((shear r s).valid_matrix 1 (single B (v t) u)).off 0,?_⟩
  intro t t' i j h
  exact (common B (v t) u i j h).trans (common B (v t') u i j h).symm

def packed (v : Fin m → Vec r) (u : Vec r) := (shear r s).coords m (groupMatrix B v u)

lemma site (v : Fin m → Vec r) (u : Vec r) (t : Fin m) :
    (shear r s).site m t (packed B v u) = single B (v t) u := by
  apply (shear r s).one_inj
  dsimp only
  rw [(shear r s).site_matrix,packed,(shear r s).matrix_coords m (group_valid B v u)]
  rfl

lemma site_equiv (v : Fin m → Vec r) (t : Fin m) {u w : Vec r}
    (h : Nil.integral (u + v t - w)) :
    ((shear r s).model 1).EquivMod ((shear r s).site m t (packed B v u)) (((shear r s).model 1).mul (offset B (v t)) (B.atOne w)) := by
  rw [site,single]
  refine (((shear r s).model 1).equiv_mul (adjust_int B _) _).symm.trans ?_
  apply Nil.Model.EquivMod.mul_left
  apply Nil.Model.EquivMod.symm
  apply B.atOne_equiv
  convert h.sub (frac_int (v t)) using 1
  abel

lemma cube {a : ℕ} (v : Fin m → Vec r) (g : Nil.Vertex a → Vec r)
    (hg : ∀ i, Nil.BoolPoly 1 (fun t => g t i)) :
    ((shear r s).model m).Cube (fun w => packed B v (g w)) := by
  apply (shear r s).coords_cube m (M:=fun w => groupMatrix B v (g w)) (fun _ => group_valid B _ _)
  intro t i j hij
  have hc : ((shear r s).model 1).Cube (fun w => single B (v t) (g w)) :=
    ((Nil.Model.Cube.const ((shear r s).model 1) (offset B (v t))).mul
      (B.atOne_cube (g:=fun w => g w + frac (v t)) fun l =>
        (hg l).add (Coord.BoolPoly.const _))).mul (Nil.Model.Cube.const ((shear r s).model 1) (adjust B (v t)))
  exact ((shear r s).matrix_cube 1 _).mp hc 0 i j hij

lemma polynomial (v : Fin m → Vec r) {u : H → Vec r} (hu : AffineLift u) :
    ((shear r s).model m).Polynomial (fun x => packed B v (u x)) := by
  intro a x h
  obtain ⟨g,hg,he⟩ := hu.cube a x h
  refine ⟨_,cube B v g hg,?_⟩
  intro w
  apply ((shear r s).equiv_sites m _ _).mpr
  intro t
  rw [site,site,single,single]
  refine (((shear r s).model 1).equiv_mul (adjust_int B _) _).symm.trans
    (((B.atOne_equiv ?_).mul_left _).trans (((shear r s).model 1).equiv_mul (adjust_int B _) _))
  rw [add_sub_add_right_eq_sub]
  exact he w

#print axioms site_equiv
#print axioms polynomial
end Cyclic.Orders.NearFour.Align
end
