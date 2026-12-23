import OrdersRebaseBlock

/-! The shifted clock is based after restoring the
constant offset. This holds modulo integers on the entire
cyclic domain, including where the cutoff vanishes. -/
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
open NearFour (blockIndex)
variable {p : ℕ}


def clocks (t x : ZMod N) := singleTime (x-t)

def bias (t : ZMod N) := -singleTime t

lemma bias_bound (t : ZMod N) : ‖bias t‖ ≤ 1 := by
  rw [bias,norm_neg]
  exact single_bound _

lemma base_clock (t x : ZMod N) : integral (clocks t x - bias t - singleTime x) := by
  intro i
  have h := AffineLift.clock (x-t) t
  rw [sub_add_cancel] at h
  rw [bias,sub_neg_eq_add]
  exact h

lemma clocks_affine (t : ZMod N) : AffineLift (fun x => clocks t x - bias t) := by
  have h₀ : AffineLift (fun x : ZMod N => singleTime x) := fun x y _ => AffineLift.clock x y
  apply congruent_lift h₀
  intro x
  simpa only [zero_sub,neg_sub] using Nil.integral_zero.sub (base_clock t x)

theorem raised_clock (R : Fin r → Vec 1) (a : Vec r) (F : ZMod N → Vec r) (t : ZMod N) :
    Shear.HasClock (raised R a (bias t) F (clocks t)) := by
  refine ⟨Fin.natAdd r (Fin.castAdd 1 (0 : Fin 1)),?_⟩
  intro x
  obtain ⟨m,hm⟩ := base_clock t x 0
  have he : clockPart r 1 (raised R a (bias t) F (clocks t) x) = clocks t x - bias t :=
    clock_augment
  refine ⟨m,?_⟩
  change clockPart r 1 (raised R a (bias t) F (clocks t) x) 0 = singleTime x 0 + m
  rw [he,add_comm]
  exact sub_eq_iff_eq_add.mp hm

#print axioms bias_bound
#print axioms base_clock
#print axioms clocks_affine
#print axioms raised_clock

end Cyclic.Orders.Joint.Rebase
end
