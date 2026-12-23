import OrdersCrossingSample

/-! One progression gives all the required complex scores.
The bound on its length grows linearly with the number of
entries and quadratically with inverse tolerance. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p : ℕ} [Fact (Nat.Prime p)] (f : ZMod p → ℂ)
variable {T : ℕ}
variable {ε α : ℝ}
open Cyclic.Orders.NearFour.Sweep (Seed site variance)
variable {I : Type} [Fintype I]


def accurate (F : I → ZMod p → ℂ) (T : ℕ) (ε : ℝ) (z : Seed p) :=
  ∀ i, ‖probe T z (F i) - 𝔼 x, F i x‖ ≤ ε

theorem common_probe [NeZero T] (ht : T ≤ p) (hε : 0 < ε)
    (hs : 64*(Fintype.card I:ℝ) ≤ T*ε^2)
    {F : I → ZMod p → ℂ} (hf : ∀ i, Bdd (F i)) :
    1/2 ≤ 𝔼 z, if accurate F T ε z then (1:ℝ) else 0 := by
  let D := fun z i => ‖probe T z (F i) - 𝔼 x, F i x‖^2
  have hm : (𝔼 z, ∑ i, D z i) ≤ ε^2/2 := by
    rw [expect_sum_comm]
    refine (sum_le_sum (s:=univ) (fun i _ => probe_mse ht (hf i))).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc,
      div_le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos T)) (by norm_num)]
    linarith
  have hh (z : Seed p) :
      ε^2 ≤ (if accurate F T ε z then (1:ℝ) else 0) * ε^2 + ∑ i, D z i := by
    split
    next =>
      rw [one_mul]
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
    next hn =>
      rw [zero_mul,zero_add]
      obtain ⟨i,hi⟩ := not_forall.mp hn
      exact (pow_le_pow_left₀ hε.le (le_of_not_ge hi) 2).trans
        (single_le_sum (f:=D z) (fun _ _ => sq_nonneg _) (mem_univ i))
  have ha := expect_le_expect (s:=univ) (fun z _ => hh z)
  rw [Fintype.expect_const,expect_add_distrib,← expect_mul] at ha
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hε)
  linarith only [ha,hm]

#print axioms common_probe

end Cyclic.Orders.Joint.Crossing
end
