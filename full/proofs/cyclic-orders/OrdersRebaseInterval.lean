import OrdersRebaseForms
import GowersCutoff

/-! On the support of the translated block cutoff the
standard representative stays away from both endpoints.
An admissible displacement below one eighth is then literal. -/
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


def time (x : ZMod N) : ℝ := (x.val:ℝ)/N

lemma time_range (x : ZMod N) : time x ∈ Set.Ico (0:ℝ) 1 :=
  NearFour.grid_scale x

omit [NeZero N] in
lemma time_cut (x : ZMod N) : cutoff x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨circleCut_nonneg _,circleCut_le _⟩

lemma time_interior {x : ZMod N} (hx : 0 < cutoff x) :
    1/8 ≤ time x ∧ time x ≤ 3/8 := by
  have ht : (time x : AddCircle (1:ℝ)) ∈ tsupport circleCut :=
    subset_tsupport circleCut hx.ne'
  have hb := circleCut_support (time_range x) ht
  have hu := circleCut_near ht
  obtain ⟨h₁,h₂⟩ := hb
  rw [dist_eq_norm,← AddCircle.coe_sub,(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
    (by rw [abs_one,abs_le]; constructor <;> linarith),abs_le] at hu
  constructor <;> linarith

theorem time_literal {x y : ZMod N} {d : ℝ} {m : ℤ}
    (hm : time y - time x - d = (m:ℝ)) (hd : |d| < 1/8)
    (hp : 0 < cutoff x ∨ 0 < cutoff y) : time y - time x = d := by
  obtain ⟨hx,hx'⟩ := time_range x
  obtain ⟨hy,hy'⟩ := time_range y
  obtain ⟨hd,hd'⟩ := abs_lt.mp hd
  have hb : (-1:ℝ) < m ∧ (m:ℝ) < 1 := by
    rcases hp with h|h
    · obtain ⟨ha,hb⟩ := time_interior h
      constructor <;> linarith
    obtain ⟨ha,hb⟩ := time_interior h
    constructor <;> linarith
  have ha : (-1:ℤ) < m := by exact_mod_cast hb.1
  have hc : m < 1 := by exact_mod_cast hb.2
  rw [show m = 0 by omega,Int.cast_zero] at hm
  exact sub_eq_zero.mp hm

#print axioms time_range
#print axioms time_cut
#print axioms time_interior
#print axioms time_literal

end Cyclic.Orders.Joint.Rebase
end
