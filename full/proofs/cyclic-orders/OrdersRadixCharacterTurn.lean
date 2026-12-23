import OrdersRadixPreserveRows
import OrdersGowersExactFourRound

/-! Convert a congruence of real turns to the requested
chord bound. The integer lift of the frequency does not have
to be a standard representative. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {s k p P : ℕ}
variable {B m d : ℕ} {ε : ℝ}
variable {X : Type} [Fintype X]


lemma e_of_integer {x y : ℝ} {z : ℤ} (h : x-y = (z:ℝ)) : e x = e y := by
  rw [sub_eq_iff_eq_add.mp h,add_comm,Gowers.e_int]

theorem Approximates.close {x y : ℝ} (h : Approximates (ε/8) x y) :
    ‖e y - e x‖ ≤ ε := by
  obtain ⟨z,hz⟩ := h
  rw [norm_sub_rev,← Gowers.e_int y z]
  refine (NearFour.phase_lip _ _).trans ?_
  rw [← sub_sub]
  linarith only [hz]

theorem chi_integer [NeZero P] (a : ℤ) (B i : ℕ) :
    chi (a : ZMod P) ((B:ZMod P)^i) = e ((B:ℝ)^i*((a:ℝ)/P)) := by
  let t := (a:ZMod P)*(B:ZMod P)^i
  obtain ⟨b,hb⟩ := NearFour.Exact.center_congruent t
  obtain ⟨c,hc⟩ := NearFour.Exact.Test.turn_of_cast (d:=a*(B:ℤ)^i) (a:=t) (by simp [t])
  rw [NearFour.Exact.chi_center,e_of_integer hb,← e_of_integer hc]
  rw [Int.cast_mul,Int.cast_pow,Int.cast_natCast,← mul_div_assoc,mul_comm (a:ℝ)]

#print axioms e_of_integer
#print axioms Approximates.close
#print axioms chi_integer

end Cyclic.Orders.Joint.Radix
end
