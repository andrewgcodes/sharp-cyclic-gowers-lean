import OrdersRebaseRows

/-! Center the constant after absorbing the integral
clock offsets. The centered coordinates remain bounded
and the remaining class has no constant term. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rebase
open Finset
open NearFour (Vec AffineLift)
open Nil (integral)
open scoped Classical BigOperators
set_option autoImplicit false
variable {b r s : ℕ} {R : Fin r → Vec b} {a x y : Vec r} {c u v : Vec b} {B : ℝ}


def offset (R : Fin r → Vec b) (a : Vec r) (c : Vec b) : Vec r :=
  fun i => (a + whole R c) i - (round ((a + whole R c) i) : ℝ)

def adjusted (R : Fin r → Vec b) (a : Vec r) (c : Vec b) (x : Vec r) (u : Vec b) :=
  x - offset R a c - residual R u

lemma offset_integer (R : Fin r → Vec b) (a : Vec r) (c : Vec b) :
    integral (a + whole R c - offset R a c) := by
  intro i
  exact ⟨round ((a + whole R c) i),sub_sub_cancel _ _⟩

lemma offset_norm (R : Fin r → Vec b) (a : Vec r) (c : Vec b) : ‖offset R a c‖ ≤ 1/2 :=
  (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)).mpr fun i => by
    rw [Real.norm_eq_abs]
    exact abs_sub_round _

lemma adjusted_norm (hb : b ≤ 2) (hx : ‖x‖ ≤ B) (hu : ‖u‖ ≤ 1) :
    ‖adjusted R a c x u‖ ≤ B + 3/2 := by
  unfold adjusted
  refine (norm_sub_le _ _).trans ?_
  have he := (norm_sub_le x (offset R a c)).trans (add_le_add hx (offset_norm R a c))
  exact (add_le_add he ((residual_norm hb R u).trans hu)).trans_eq (by ring)

theorem adjusted_class {p : Vec r} (h : integral (a + p + rows R u - x)) :
    integral (p + whole R (u-c) - adjusted R a c x u) := by
  have ht := h.sub (offset_integer R a c)
  convert ht using 1
  rw [adjusted,residual,LinearMap.sub_apply,map_sub]
  abel

#print axioms offset_integer
#print axioms offset_norm
#print axioms adjusted_norm
#print axioms adjusted_class

end Cyclic.Orders.Joint.Rebase
end
