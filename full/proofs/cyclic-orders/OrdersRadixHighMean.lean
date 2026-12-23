import OrdersRadixHighPhase
import OrdersCoordFactors

/-! At fixed low vertices the phase is multiplicative
in the high cube parameters. Its mean is exactly zero or one,
so failure of the grid condition costs no negative term. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {s k p P : ℕ}
variable {I J : Type} [AddCommGroup I] [AddCommGroup J]


variable [NeZero P]

lemma highPhase_add (q : Word k → ZMod P) (u v : Params k (ZMod P)) :
    highPhase q (u+v) = highPhase q u * highPhase q v := by
  simp only [highPhase,Root.slot_add,chi_add,twist_mul,prod_mul_distrib]

theorem highPhase_mean (q : Word k → ZMod P) :
    (𝔼 z, highPhase q z) = if ∀ z, highPhase q z = 1 then (1:ℂ) else 0 := by
  split
  next h => simp only [h,Fintype.expect_const]
  next h =>
    obtain ⟨u,hu⟩ := not_forall.mp h
    have ht := expect_translate u (highPhase q)
    simp only [highPhase_add,← mul_expect] at ht
    exact (mul_eq_zero.mp (show (highPhase q u - 1) * (𝔼 z, highPhase q z) = 0 by
      rw [sub_mul,one_mul,ht,sub_self])).resolve_left (sub_ne_zero.mpr hu)

#print axioms highPhase_add
#print axioms highPhase_mean

end Cyclic.Orders.Joint.Radix
end
