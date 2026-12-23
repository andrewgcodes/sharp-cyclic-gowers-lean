import SharpControlSparseRoot

/-!
# Uniform bounds on coordinate roots

If the nth power lies in a sufficiently small ball, the root has norm at
most 1/n. Induct on weights. The lower part of the root, raised to the
same power, stays small by the short-chain estimate. In the next layer
the difference between the two powers is exactly n times the new entry.
-/
noncomputable section
namespace Cyclic.Sharp.Transfer
open Coord
set_option autoImplicit false
variable {d n : ℕ} {G : Model d} {x y : Vec d}

lemma pow_injective (G : Model d) (hn : 0 < n) (he : G.pow x n = G.pow y n) : x = y := by
  have h (k : ℕ) : G.Agree k x y := by
    induction k with
    | zero => intro _ hi;omega
    | succ k ih =>
      intro i hi
      have hv := pow_diff ih n i (by omega)
      rw [he,sub_self] at hv
      exact sub_eq_zero.mp ((mul_eq_zero.mp hv.symm).resolve_left
        (Nat.cast_ne_zero.mpr hn.ne'))
  exact funext fun i => h 4 i (Nat.lt_succ_of_le (G.degree i))

lemma root_bound_below (G : Model d) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (x : Vec d), ‖G.pow x n‖ ≤ δ →
      (n:ℝ) * ‖below G x k‖ ≤ ε := by
  obtain ⟨C,hC⟩ := G.stepBound_exists
  have hp := hC.pos
  induction k generalizing ε with
  | zero =>
    refine ⟨1,zero_lt_one,fun n x _ => ?_⟩
    have h : below G x 0 = 0 := by ext; simp [below]
    rw [h,norm_zero,mul_zero]
    exact hε.le
  | succ k ih =>
    let r := min 1 (ε/2)
    have hr : 0 < r := lt_min zero_lt_one (half_pos hε)
    obtain ⟨δ,hδ,hu⟩ := ih (div_pos hr hp)
    refine ⟨min δ (ε/2),lt_min hδ (half_pos hε),fun n x hx => ?_⟩
    obtain ⟨hx',he⟩ := le_min_iff.mp hx
    let z := below G x k
    have hs : C*(n*‖z‖) ≤ r := by
      rw [mul_comm]
      exact (le_div_iff₀ hp).mp (hu n x hx')
    have hz : ‖G.pow z n‖ ≤ ε/2 := (hC.short (pow_chain G z n)
      (hs.trans (min_le_left _ _))).trans (hs.trans (min_le_right _ _))
    have hz' : (n:ℝ)*‖z‖ ≤ ε := by
      have h := le_mul_of_one_le_left (by positivity : 0 ≤ (n:ℝ)*‖z‖) hC.one
      exact h.trans (hs.trans ((min_le_right _ _).trans (by linarith)))
    rw [← Real.norm_of_nonneg (Nat.cast_nonneg n),← norm_smul]
    apply (pi_norm_le_iff_of_nonneg hε.le).mpr
    intro i
    rw [Pi.smul_apply,smul_eq_mul]
    by_cases hi : G.w i < k+1
    · rw [below,if_pos hi]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with hv|hv
      · have hag : G.Agree k x z := fun _ h => (if_pos h).symm
        have hd := pow_diff hag n i hv.le
        rw [show z i = 0 from if_neg hv.not_lt,sub_zero] at hd
        rw [← hd]
        exact (norm_sub_le_of_le ((norm_le_pi_norm _ i).trans he)
          ((norm_le_pi_norm _ i).trans hz)).trans_eq (add_halves _)
      have hi' : z i = x i := if_pos hv
      rw [← hi',norm_mul,Real.norm_of_nonneg (Nat.cast_nonneg n)]
      exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm z i) (Nat.cast_nonneg _)).trans hz'
    rw [below,if_neg hi,mul_zero,norm_zero]
    exact hε.le

theorem root_bound (G : Model d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (x : Vec d), ‖G.pow x n‖ ≤ δ → (n:ℝ) * ‖x‖ ≤ 1 := by
  obtain ⟨δ,hδ,h⟩ := root_bound_below G 4 zero_lt_one
  refine ⟨δ,hδ,fun n x hx => ?_⟩
  have he : below G x 4 = x := funext fun i => if_pos (Nat.lt_succ_of_le (G.degree i))
  simpa only [he] using h n x hx

#print axioms pow_injective
#print axioms root_bound
end Cyclic.Sharp.Transfer
