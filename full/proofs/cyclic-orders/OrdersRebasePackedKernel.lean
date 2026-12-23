import OrdersRebasePackedRows

/-! Project first onto the two low clocks. At their zero
input, the first coordinates equal the original lifts literally.
Thus an integral packed tuple forces all three inputs to vanish. -/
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
open Shear (CubicForm QuadraticForm Based HasClock value)
variable {V : ZMod N → Vec s} {w : ZMod N → ℂ}


lemma packed_ticks (U : ZMod N → Vec r) (t : JointTime N p) :
    clockPart r 2 (packed p U t) = low t.2 := by
  rw [packed,raised,clock_augment,sub_zero]
  rfl

lemma packed_base (p : ℕ) (U : ZMod N → Vec r) (x : ZMod N) :
    firstPart r 2 (packed p U (x,0)) = U x := by
  rw [packed,raised,first_augment,Function.comp_apply,index_base,adjusted,ticks,low_zero,
    map_zero,sub_zero]
  have h : offset (slope p (U 1)) 0 0 = 0 := by
    funext i
    simp [offset]
  rw [h,sub_zero]

lemma clock_kernel [NeZero N] (hc : HasClock U) {x : ZMod N} (hi : integral (U x)) :
    x = 0 := by
  obtain ⟨j,hj⟩ := hc
  obtain ⟨a,ha⟩ := hj x
  obtain ⟨b,hb⟩ := hi j
  have h : integral (singleTime x-singleTime (0 : ZMod N)-(0 : Vec 1)) := by
    intro i
    refine ⟨b-a,?_⟩
    change time x - time (0 : ZMod N) - (0:ℝ) = ((b-a:ℤ):ℝ)
    have hzero : time (0 : ZMod N) = 0 := by simp [time]
    rw [hzero,sub_zero,sub_zero,Int.cast_sub,← hb,ha,add_sub_cancel_right]
    rfl
  exact (single_gap h (by simp)).1.symm

theorem packed_kernel [NeZero N] [NeZero p] (hc : HasClock U)
    (t : JointTime N p) (hi : integral (packed p U t)) : t = 0 := by
  obtain ⟨x,z⟩ := t
  have hl : integral (clockPart r 2 (packed p U (x,z))) :=
    fun j => hi (Fin.natAdd r (Fin.castAdd 1 j))
  rw [packed_ticks] at hl
  have he := low_kernel z hl
  subst z
  have hh : integral (firstPart r 2 (packed p U (x,0))) :=
    fun j => hi (Fin.castAdd 3 j)
  rw [packed_base] at hh
  rw [clock_kernel hc hh]
  rfl

#print axioms packed_ticks
#print axioms packed_base
#print axioms clock_kernel
#print axioms packed_kernel

end Cyclic.Orders.Joint.Rebase
end
