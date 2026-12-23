import OrdersCrossingOffset

/-! The same random progression and modulation law works for
every chosen frequency. After conditioning on an offset in
the band, at least half the slopes keep the remaining energy small. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p : ℕ} [Fact (Nat.Prime p)] (f : ZMod p → ℂ)
variable {T : ℕ}
variable [NeZero T] {ε α : ℝ}


def isolated (V : ZMod p → ℂ) (j : ZMod p) (α ε : ℝ) :=
  α/2 ≤ ‖hat V j‖ ∧ otherEnergy V j ≤ ε^2

lemma keep_slope (hf : Bdd f) (ht : T ≤ p) (hε : 0 < ε) (hs : 2 ≤ (T:ℝ)*ε^2)
    {j q : ZMod p} (hj : α ≤ ‖hat f j‖) (hq : band T q) :
    1/2 ≤ 𝔼 r, if isolated (isolate f T r (j*r-q)) j α ε then (1:ℝ) else 0 := by
  let V := fun r => isolate f T r (j*r-q)
  have hb (r : ZMod p) : α/2 ≤ ‖hat (V r) j‖ := by
    unfold V
    rw [isolate_hat,sub_sub_cancel,norm_mul,div_eq_mul_one_div]
    exact mul_le_mul hj (window_large ht hq) (by norm_num) (norm_nonneg _)
  have h (r : ZMod p) :
      ε^2 ≤ (if isolated (V r) j α ε then (1:ℝ) else 0) * ε^2 + otherEnergy (V r) j := by
    by_cases he : otherEnergy (V r) j ≤ ε^2
    · rw [if_pos (show isolated (V r) j α ε from ⟨hb r,he⟩),one_mul]
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
    rw [if_neg (show ¬ isolated (V r) j α ε from fun hi => he hi.2),zero_mul,zero_add]
    exact (lt_of_not_ge he).le
  have ha := expect_le_expect (s:=univ) (fun r _ => h r)
  rw [Fintype.expect_const,expect_add_distrib,← expect_mul] at ha
  have hm : (𝔼 r, otherEnergy (V r) j) ≤ ε^2/2 := by
    refine (expected_other f hf ht j q).trans ?_
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos T)) (by norm_num)]
    linarith
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hε)
  change (1:ℝ)/2 * ε^2 ≤ (𝔼 r, if isolated (V r) j α ε then (1:ℝ) else 0) * ε^2
  linarith only [ha,hm]

theorem isolation_mass (hf : Bdd f) (ht : T ≤ p) (hε : 0 < ε) (hs : 2 ≤ (T:ℝ)*ε^2)
    {j : ZMod p} (hj : α ≤ ‖hat f j‖) :
    1/(32*(T:ℝ)) ≤ 𝔼 r, 𝔼 n, if isolated (isolate f T r n) j α ε then (1:ℝ) else 0 := by
  rw [offset_average j (fun r n => if isolated (isolate f T r n) j α ε then (1:ℝ) else 0)]
  have hd := mul_le_mul_of_nonneg_right (band_mass (p:=p) (T:=T)) (by norm_num : (0:ℝ) ≤ 1/2)
  rw [expect_mul] at hd
  refine le_trans (le_of_eq (show (1:ℝ)/(32*T) = 1/(16*T)*(1/2) by ring)) (hd.trans ?_)
  refine expect_le_expect fun q _ => ?_
  by_cases hq : band T q
  · rw [if_pos hq,one_mul]
    exact keep_slope f hf ht hε hs hj hq
  rw [if_neg hq,zero_mul]
  exact expect_nonneg fun _ _ => by split <;> norm_num

#print axioms keep_slope
#print axioms isolation_mass

end Cyclic.Orders.Joint.Crossing
end
