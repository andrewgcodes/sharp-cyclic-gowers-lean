import OrdersRebaseInterval

/-! Apply the common taper condition to the single
clock on a translated block. The assertion includes the
small moduli and points where the cutoff is zero. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rebase
open Finset
open NearFour (Vec AffineLift)
open Nil (integral)
open scoped Classical BigOperators
set_option autoImplicit false
variable {b r s : ℕ} {R : Fin r → Vec b} {a x y : Vec r} {c u v : Vec b} {B : ℝ}
open Gowers
variable {N : ℕ} [NeZero N]


omit [NeZero N] in
lemma time_lip {x y : ZMod N} (h : |time y-time x| < 1/8) :
    |cutoff y - cutoff x| ≤ |time y-time x| := by
  have he := circleCut_lipschitz.dist_le_mul (time y : AddCircle (1:ℝ)) (time x)
  rw [Real.dist_eq,NNReal.coe_one,one_mul,dist_eq_norm,← AddCircle.coe_sub,
    (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by rw [abs_one]; linarith)] at he
  exact he

def singleTime (x : ZMod N) : Vec 1 := fun _ => time x

lemma single_bound (x : ZMod N) : ‖singleTime x‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  change ‖time x‖ ≤ 1
  rw [Real.norm_eq_abs,abs_of_nonneg (time_range x).1]
  exact (time_range x).2.le

theorem single_literal {x y : ZMod N} {d : Vec 1}
    (hi : integral (singleTime y-singleTime x-d)) (hd : ‖d‖ < 1/8)
    (hp : 0 < cutoff x ∨ 0 < cutoff y) : singleTime y - singleTime x = d := by
  funext j
  obtain ⟨m,hm⟩ := hi j
  exact time_literal (x:=x) (y:=y) (m:=m) hm ((Nil.abs_coord_le d j).trans_lt hd) hp

theorem single_taper (x y : ZMod N) :
    Taper (singleTime x) (singleTime y) (cutoff x) (cutoff y) := by
  refine ⟨time_cut x,time_cut y,?_,fun _ hi hd hp => single_literal hi hd hp⟩
  intro d hi
  have hx := time_cut x
  have hy := time_cut y
  obtain ⟨hx₀,hx₁⟩ := hx
  obtain ⟨hy₀,hy₁⟩ := hy
  by_cases hd : 1/8 ≤ ‖d‖
  · rw [abs_le]
    constructor <;> linarith
  by_cases hp : 0 < cutoff x ∨ 0 < cutoff y
  · have he : time y - time x = d 0 := congrFun (single_literal hi (lt_of_not_ge hd) hp) 0
    have hb : |time y - time x| ≤ ‖d‖ := by rw [he]; exact Nil.abs_coord_le _ _
    exact (time_lip (hb.trans_lt (lt_of_not_ge hd))).trans (by linarith [norm_nonneg d])
  have hh := not_or.mp hp
  rw [le_antisymm (le_of_not_gt hh.1) hx₀,le_antisymm (le_of_not_gt hh.2) hy₀,
    sub_zero,abs_zero]
  positivity

#print axioms time_lip
#print axioms single_bound
#print axioms single_literal
#print axioms single_taper

end Cyclic.Orders.Joint.Rebase
end
