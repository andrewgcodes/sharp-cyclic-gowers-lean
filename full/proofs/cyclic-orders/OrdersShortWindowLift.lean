import OrdersShortWindowDefs

/-! Inside the window, affine addition on every two-dimensional face
is an equality of integers. The individual lifted steps may be negative. -/
noncomputable section
namespace Cyclic.Orders.Nil
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {s M d : ℕ} [NeZero M]
variable {h : Fin s → ZMod M} {x : ZMod M}

namespace Window

lemma val_pair {a b c d : ZMod M} (he : a+b = c+d)
    (ha : 4*a.val < M) (hb : 4*b.val < M) (hc : 4*c.val < M) (hd : 4*d.val < M) :
    a.val + b.val = c.val + d.val := by
  have hval := congrArg ZMod.val he
  rw [ZMod.val_add,ZMod.val_add,Nat.mod_eq_of_lt (by omega : a.val+b.val < M),
    Nat.mod_eq_of_lt (by omega : c.val+d.val < M)] at hval
  exact hval

def liftSteps (h : Fin s → ZMod M) (x : ZMod M) (i : Fin s) : ℤ :=
  (x+h i).val - (x.val:ℤ)

theorem lift_affine (hg : wGood h x) (w : Vertex s) :
    ((affine x h w).val : ℤ) = affine (x.val : ℤ) (liftSteps h x) w := by
  induction w using Finset.induction_on with
  | empty => simp [affine]
  | @insert i w hi ih =>
    have he : affine x h (insert i w) + affine x h ∅ = affine x h {i} + affine x h w := by
      simp only [affine,sum_insert hi,sum_empty,add_zero,sum_singleton]
      abel
    have ht := val_pair he (hg _) (hg _) (hg _) (hg _)
    have h' : ((affine x h (insert i w)).val : ℤ) + x.val =
        ((x+h i).val : ℤ) + (affine x h w).val := by
      simpa only [Nat.cast_add,show affine x h ∅ = x by simp [affine],
        show affine x h {i} = x+h i by simp [affine]] using congrArg (Nat.cast : ℕ → ℤ) ht
    rw [ih] at h'
    simp only [affine,sum_insert hi,liftSteps] at h' ⊢
    linarith

lemma affine_degree (hg : wGood h x) :
    BoolPoly 1 (fun w => ((affine x h w).val : ℝ)) := by
  have hz := Coord.BoolPoly.affine_poly (x.val : ℤ) (liftSteps h x)
  simpa only [← lift_affine hg,Int.cast_natCast] using hz

end Window

theorem wGood_cube (G : Model d) (hg : wGood h x) (p : Vec d × Vec d) :
    G.Cube (fun w : Vertex s => p.1 + ((affine x h w).val:ℝ) • p.2) := by
  apply (G.cube_iff _).mpr
  intro i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have he := ((Window.affine_degree hg).scale (p.2 i)).weak (G.positive i)
  simpa only [mul_comm (p.2 i)] using (Coord.BoolPoly.const (p.1 i)).add he

#print axioms Window.lift_affine
#print axioms wGood_cube
end Cyclic.Orders.Nil
end
