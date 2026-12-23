import OrdersCrossingWindow

/-! The mean square of the multiplier is exactly the reciprocal
length. Only injectivity of the progression indices is needed. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p : ℕ} [NeZero p] (f : ZMod p → ℂ)
variable {T : ℕ}


lemma window_sq (T : ℕ) (q : ZMod p) :
    ((‖window T q‖^2:ℝ):ℂ) =
      𝔼 a : Fin T, 𝔼 b : Fin T, chi ((a.val:ZMod p)-(b.val:ZMod p)) q := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,window,conj_expect,expect_mul]
  refine expect_congr rfl fun a _ => ?_
  rw [mul_expect]
  refine expect_congr rfl fun b _ => ?_
  rw [← chi_sub,chi,chi,mul_comm]

omit [NeZero p] in
lemma index_zero (ht : T ≤ p) (a b : Fin T) :
    (a.val:ZMod p)-(b.val:ZMod p) = 0 ↔ a=b := by
  rw [sub_eq_zero]
  constructor
  · intro h
    have he := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (a.isLt.trans_le ht),ZMod.val_natCast_of_lt (b.isLt.trans_le ht)] at he
    exact Fin.ext he
  exact fun h => by rw [h]

theorem window_energy [NeZero T] (ht : T ≤ p) :
    (𝔼 q : ZMod p, ‖window T q‖^2) = 1/(T:ℝ) := by
  apply Complex.ofReal_inj.mp
  simp only [Complex.ofReal_expect,window_sq,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_natCast]
  rw [expect_comm]
  have he (a : Fin T) :
      (𝔼 q : ZMod p, 𝔼 b : Fin T, chi ((a.val:ZMod p)-(b.val:ZMod p)) q) = 1/(T:ℂ) := by
    rw [expect_comm]
    simp only [chi_expect,index_zero ht]
    rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,sum_ite_eq,if_pos (mem_univ _)]
  simp only [he,Fintype.expect_const]

#print axioms window_sq
#print axioms index_zero
#print axioms window_energy

end Cyclic.Orders.Joint.Crossing
end
