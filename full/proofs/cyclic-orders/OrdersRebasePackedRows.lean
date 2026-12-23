import OrdersRebaseIntegerShift

/-! Two slope columns turn the centered input digits into
the exact integer shift on the original clock. Rounding these
columns gives additive lifts while retaining the old argument. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rebase
open Finset
open NearFour (Vec AffineLift)
open Nil (integral)
open scoped Classical BigOperators
set_option autoImplicit false
variable {b r s : ℕ} {R : Fin r → Vec b} {a x y : Vec r} {c u v : Vec b} {B : ℝ}
open NearFour.Exact (center center_bound center_congruent)
variable {p N : ℕ}
variable {U : ZMod N → Vec r}


def slope (p : ℕ) (u : Vec r) : Fin r → Vec 2 :=
  fun i => ![(p:ℝ)*u i,(p:ℝ)^2*u i]

lemma slope_rows [NeZero p] (u : Vec r) (z : Low p) :
    rows (slope p u) (low z) = shift z • u := by
  funext i
  rw [rows_apply,Placement.row,Fin.sum_univ_two,Pi.smul_apply,zsmul_eq_mul,
    shift,Int.cast_add,Int.cast_mul,Int.cast_natCast,digit_real,digit_real]
  change (p:ℝ)*u i*center (z 0) + (p:ℝ)^2*u i*center (z 1) = _
  ring

def packed (p : ℕ) (U : ZMod N → Vec r) : JointTime N p → Vec (r+3) :=
  raised (slope p (U 1)) 0 0 (U ∘ index) ticks

theorem packed_affine [NeZero p] (hU : AffineLift U) : AffineLift (packed p U) := by
  have hψ : AffineLift (fun t : JointTime N p => U t.1) :=
    fun x y => hU x.1 y.1
  have hz : AffineLift (fun t : JointTime N p => ticks t - 0) := by
    simp only [sub_zero]
    exact ticks_affine
  refine augmented_affine (a:=0) (R:=slope p (U 1)) (F:=U ∘ index) hψ hz ?_
  intro t
  rw [zero_add,ticks,slope_rows]
  exact integer_shift hU _ _

#print axioms slope_rows
#print axioms packed_affine

end Cyclic.Orders.Joint.Rebase
end
