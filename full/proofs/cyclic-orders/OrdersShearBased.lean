import OrdersShearJointMap
import OrdersDescentFlagCharacter

/-! An additive lift on the cyclic domain is congruent
to the multiples of its value at one. One coordinate
carrying the original clock detects every early return. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
open ArrayLift (Layer profile)
open Nil (Vec)
open Gowers
variable {s : ℕ} {B : ℝ} {a b : ℂ} {X Y : Vec r} {U V : Vec s}
open NearFour (AffineLift)
variable {N : ℕ} {u : ZMod N → Vec r} {v : ZMod N → Vec s}


lemma multiple_grid (hu : AffineLift u) (i : ℕ) :
    Nil.integral (i • u 1 - u i) := by
  intro j
  obtain ⟨a,ha⟩ := Flag.Recover.multiple hu j i
  exact ⟨a,by rw [Pi.sub_apply,Pi.smul_apply,nsmul_eq_mul]; exact ha⟩

lemma grid_iff (hu : AffineLift u) (i : ℕ) :
    Nil.integral (i • u 1) ↔ Nil.integral (u i) := by
  have hi := multiple_grid hu i
  constructor
  · intro h
    simpa only [sub_sub_cancel] using h.sub hi
  intro h
  simpa only [zero_sub,sub_neg_eq_add,sub_add_cancel] using hi.sub (Nil.integral_zero.sub h)

lemma full_return [NeZero N] (hu : AffineLift u) : Nil.integral (N • u 1) := by
  rw [grid_iff hu,ZMod.natCast_self]
  exact Flag.Recover.zero hu

def HasClock {N r : ℕ} (u : ZMod N → Vec r) : Prop :=
  ∃ j : Fin r, ∀ x : ZMod N, ∃ m : ℤ, u x j = (x.val:ℝ)/N + m

theorem HasClock.no_return [NeZero N] (h : HasClock u) (hu : AffineLift u)
    {i : ℕ} (hi : 0 < i) (hN : i < N) : ¬Nil.integral (i • u 1) := by
  intro hx
  obtain ⟨j,hj⟩ := h
  obtain ⟨m,hm⟩ := hj i
  obtain ⟨z,hz⟩ := (grid_iff hu i).mp hx j
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt hN] at hm
  have he : ((z-m:ℤ):ℝ) = (i:ℝ)/N := by rw [Int.cast_sub,← hz,hm,add_sub_cancel_right]
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have h₁ : (0:ℝ) < ((z-m:ℤ):ℝ) := he.symm ▸ div_pos (Nat.cast_pos.mpr hi) hp
  have h₂ : ((z-m:ℤ):ℝ) < 1 := he.symm ▸ (div_lt_one hp).mpr (Nat.cast_lt.mpr hN)
  have ha : (0:ℤ) < z-m := by exact_mod_cast h₁
  have hb : z-m < (1:ℤ) := by exact_mod_cast h₂
  omega

#print axioms multiple_grid
#print axioms grid_iff
#print axioms full_return
#print axioms HasClock.no_return

end Cyclic.Orders.Joint.Shear
end
