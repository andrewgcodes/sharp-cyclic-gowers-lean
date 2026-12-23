import OrdersRebaseBounds

/-! Extract the displacement of the old tuple using only
the small residual matrix. Once the clock motion is literal,
all remaining carries occur in the old tuple. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rebase
open Finset
open NearFour (Vec AffineLift)
open Nil (integral)
open scoped Classical BigOperators
set_option autoImplicit false
variable {b r s : ℕ} {R : Fin r → Vec b} {a x y : Vec r} {c u v : Vec b} {B : ℝ}
variable {z : Vec (r+(b+1))} {δ : ℝ}


def Admissible (R : Fin r → Vec b) (a : Vec r) (c : Vec b)
    (x y : Vec r) (u v : Vec b) (z : Vec (r+(b+1))) :=
  integral (augment R a c y v - augment R a c x u - z)

lemma Admissible.clock (h : Admissible R a c x y u v z) :
    integral (v-u-clockPart r b z) := by
  have ht : integral (clockPart r b (augment R a c y v - augment R a c x u - z)) :=
    fun j => h (Fin.natAdd r (Fin.castAdd 1 j))
  rw [map_sub,map_sub,clock_augment,clock_augment,show v-c-(u-c) = v-u by abel] at ht
  exact ht

lemma Admissible.last (h : Admissible R a c x y u v z) (hz : ‖z‖ < 1) :
    lastPart r b z = 0 := by
  obtain ⟨m,hm⟩ := h (Fin.natAdd r (Fin.natAdd b (0:Fin 1)))
  change (lastPart r b) (augment R a c y v - augment R a c x u - z) = (m:ℝ) at hm
  rw [map_sub,map_sub,last_augment,last_augment,sub_self,zero_sub] at hm
  have hl : |(m:ℝ)| < 1 := by
    rw [← hm,abs_neg,← Real.norm_eq_abs]
    exact (last_norm z).trans_lt hz
  obtain ⟨hl,hr⟩ := abs_lt.mp hl
  have ha : (-1:ℤ) < m := by exact_mod_cast hl
  have hb : m < (1:ℤ) := by exact_mod_cast hr
  rw [show m = 0 by omega,Int.cast_zero,neg_eq_zero] at hm
  exact hm

theorem Admissible.original (h : Admissible R a c x y u v z)
    (hc : v-u = clockPart r b z) : integral (y-x-undoStep R z) := by
  have ht : integral (firstPart r b (augment R a c y v - augment R a c x u - z)) :=
    fun j => h (Fin.castAdd (b+1) j)
  rw [map_sub,map_sub,first_augment,first_augment] at ht
  rw [undoStep,← hc,map_sub]
  unfold adjusted at ht
  convert ht using 1
  abel

#print axioms Admissible.clock
#print axioms Admissible.last
#print axioms Admissible.original

end Cyclic.Orders.Joint.Rebase
end
