import OrdersCrossingOrthogonal

/-! Large multiplier on a short interval of offsets.
The progression need only have distinct indices modulo the
ambient cyclic order. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p : ℕ} [NeZero p] (f : ZMod p → ℂ)
variable {T : ℕ}


def band (T : ℕ) (q : ZMod p) := 16*T*q.val ≤ p

lemma band_character (ht : T ≤ p) {q : ZMod p} (hq : band T q) (a : Fin T) :
    ‖chi q (a.val:ZMod p) - 1‖ ≤ 1/2 := by
  rw [chi_val,ZMod.val_natCast_of_lt (a.isLt.trans_le ht)]
  refine (Control.Period.phase_step _).trans ?_
  rw [Real.norm_of_nonneg (by positivity),← mul_div_assoc]
  have hp : (0:ℝ) < p := Nat.cast_pos.mpr (NeZero.pos _)
  rw [div_le_iff₀ hp]
  have hn : 16*a.val*q.val ≤ p :=
    (Nat.mul_le_mul_right q.val (Nat.mul_le_mul_left 16 a.isLt.le)).trans hq
  have he : 16*(a.val:ℝ)*q.val ≤ p := by exact_mod_cast hn
  linarith

theorem window_large [NeZero T] (ht : T ≤ p) {q : ZMod p} (hq : band T q) :
    1/2 ≤ ‖window T q‖ := by
  have he : ‖window T q - 1‖ ≤ 1/2 := by
    have hr := (RCLike.norm_expect_le (K:=ℂ)
      (f:=fun a : Fin T => chi q (a.val:ZMod p) - 1)).trans
      (expect_le univ_nonempty fun a _ => band_character ht hq a)
    simpa only [window,expect_sub_distrib,Fintype.expect_const] using hr
  have hl := norm_sub_norm_le (1:ℂ) (window T q)
  rw [norm_one,norm_sub_rev] at hl
  linarith

#print axioms band_character
#print axioms window_large

end Cyclic.Orders.Joint.Crossing
end
