import SharpControlCover

/-!
# Local inverse bounds for filtered maps on the real covers

A bounded string of n successive powers forces the original step to have
size O(1/n). To see this without an exponential chart, truncate the step
just below each weight. The truncation reproduces the entire nonlinear
error in that coordinate, so a single induction through the three weights
suffices. Apply this at the first exit from a fixed small ball.
-/
noncomputable section
namespace Cyclic.Sharp.Transfer
open Coord
set_option autoImplicit false
variable {d e : ℕ} {G : Model d} {J : Model e} {φ : Vec d → Vec e}
  {C r : ℝ} {x : Vec d} {n : ℕ}

lemma pow_left (G : Model d) (x : Vec d) (n : ℕ) :
    G.pow x (n+1) = G.mul x (G.pow x n) := by
  rw [Nat.add_comm,G.pow_add,Model.pow_one]

def below (G : Model d) (x : Vec d) (k : ℕ) : Vec d :=
  fun i => if G.w i < k then x i else 0

lemma below_norm (G : Model d) (x : Vec d) (k : ℕ) : ‖below G x k‖ ≤ ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  by_cases hi : G.w i < k
  · rw [below,if_pos hi]
    exact norm_le_pi_norm x i
  rw [below,if_neg hi,norm_zero]
  exact norm_nonneg _

lemma increment (h : G.StepBound C) (hx : ‖x‖ ≤ 1) {y : Vec d} (hy : ‖y‖ ≤ 1)
    (i : Fin d) : ‖G.mul x y i - y i - x i‖ ≤ C * ‖below G x (G.w i)‖ := by
  let z := below G x (G.w i)
  have he : G.Agree (G.w i) x z := fun _ hk => (if_pos hk).symm
  have hv := G.cross_congr (G.law i) he (y := y) (y' := y) (fun _ _ => rfl)
  have hi : z i = 0 := if_neg (lt_irrefl _)
  have heq : G.mul x y i - y i - x i = (G.mul z y - y) i := by
    change G.mul x y i - (x i + y i) = G.mul z y i - (z i + y i) at hv
    rw [Pi.sub_apply]
    rw [hi] at hv
    linarith
  rw [heq]
  exact (norm_le_pi_norm _ i).trans (h.forward z y ((below_norm _ _ _).trans hx) hy)

lemma power_error (h : G.StepBound C) (hx : ‖x‖ ≤ 1)
    (hb : ∀ j ≤ n, ‖G.pow x j‖ ≤ 1) (i : Fin d) :
    ‖G.pow x n i - n*x i‖ ≤ n*(C * ‖below G x (G.w i)‖) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := ih (fun j hj => hb _ (by omega))
    have h1 := increment h hx (hb n (by omega)) i
    rw [pow_left,Nat.cast_succ,add_mul (n:ℝ) 1 (C * _),one_mul]
    rw [show G.mul x (G.pow x n) i - ((n:ℝ)+1)*x i =
        (G.pow x n i - n*x i) + (G.mul x (G.pow x n) i - G.pow x n i - x i) by ring]
    exact norm_add_le_of_le hn h1

def bound (C : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => bound C k + (1 + C*bound C k)

lemma bound_nonneg (h : 0 ≤ C) (k : ℕ) : 0 ≤ bound C k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [bound]; positivity

lemma power_size (h : G.StepBound C) (hx : ‖x‖ ≤ 1)
    (hb : ∀ j ≤ n, ‖G.pow x j‖ ≤ 1) : (n:ℝ)*‖x‖ ≤ bound C 4 := by
  have hC := h.pos.le
  have aux (k : ℕ) : ∀ i, G.w i < k → (n:ℝ)*‖x i‖ ≤ bound C k := by
    induction k with
    | zero => intro i hi;omega
    | succ k ih =>
      intro i hi
      have hk := bound_nonneg hC k
      rw [bound]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he|he
      · have ht : (n:ℝ) * ‖below G x k‖ ≤ bound C k := by
          rw [← Real.norm_of_nonneg (Nat.cast_nonneg n),← norm_smul]
          apply (pi_norm_le_iff_of_nonneg hk).mpr
          intro j
          rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg n)]
          by_cases hj : G.w j < k
          · rw [below,if_pos hj];exact ih j hj
          rw [below,if_neg hj,norm_zero,mul_zero]
          exact hk
        have hE := power_error h hx hb i
        rw [he,mul_left_comm] at hE
        have h1 := (norm_le_pi_norm (G.pow x n) i).trans (hb n le_rfl)
        have h2 := norm_le_norm_sub_add ((n:ℝ)*x i) (G.pow x n i)
        rw [norm_sub_rev,norm_mul,Real.norm_of_nonneg (Nat.cast_nonneg n)] at h2
        linarith [mul_le_mul_of_nonneg_left ht hC]
      exact (ih _ he).trans (le_add_of_nonneg_right (by positivity))
  rw [← Real.norm_of_nonneg (Nat.cast_nonneg n),← norm_smul]
  apply (pi_norm_le_iff_of_nonneg (bound_nonneg hC 4)).mpr
  intro i
  rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg n)]
  exact aux _ i (Nat.lt_succ_of_le (G.degree _))

lemma exit (h : G.StepBound C) (hr : 0 < r) (hs : r+C*r ≤ 1/2)
    (hx : ‖x‖ ≤ r) (hne : x ≠ 0) :
    ∃ n : ℕ, r ≤ ‖G.pow x n‖ ∧ ‖G.pow x n‖ ≤ 1/2 ∧ (n:ℝ)*‖x‖ ≤ bound C 4 := by
  have hC := h.pos.le
  have hr1 : r ≤ 1 := by linarith [mul_nonneg hC hr.le]
  have h1 := hx.trans hr1
  have he : ∃ n : ℕ, r ≤ ‖G.pow x n‖ := by
    by_contra! hnot
    obtain ⟨n,hn⟩ := exists_nat_gt (bound C 4 / ‖x‖)
    have ha := (div_lt_iff₀ (norm_pos_iff.mpr hne)).mp hn
    exact ha.not_ge (power_size h h1 (fun j _ => (hnot j).le.trans hr1))
  classical
  let n := Nat.find he
  have hn : r ≤ ‖G.pow x n‖ := Nat.find_spec he
  have hp (j : ℕ) (hj : j < n) : ‖G.pow x j‖ ≤ r :=
    (lt_of_not_ge (Nat.find_min he hj)).le
  have hn' : ‖G.pow x n‖ ≤ 1/2 := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 from fun heq => by
      rw [heq,Model.pow_zero,norm_zero] at hn
      exact hr.not_ge hn)
    have hb := hp k (by omega)
    rw [hk,pow_left]
    have ha := h.forward x (G.pow x k) h1 (hb.trans hr1)
    exact (norm_le_norm_sub_add _ (G.pow x k)).trans
      (by linarith [mul_le_mul_of_nonneg_left hx hC])
  refine ⟨n,hn,hn',power_size h h1 ?_⟩
  intro j hj
  rcases hj.eq_or_lt with e|e
  · subst j;linarith
  exact (hp _ e).trans hr1

lemma pow_chain (G : Model d) (x : Vec d) (n : ℕ) :
    G.Chain (fun _ => True) 0 (G.pow x n) (n*‖x‖) := by
  induction n with
  | zero => rw [Nat.cast_zero,zero_mul,Model.pow_zero]; exact .refl _
  | succ n ih =>
    rw [pow_left,Nat.cast_succ,add_mul,one_mul]
    exact ih.step trivial

lemma Filtered.pow (h : Filtered G J φ) (x : Vec d) (n : ℕ) :
    φ (G.pow x n) = J.pow (φ x) n := by
  induction n with
  | zero => exact h.zero
  | succ n ih => rw [Model.pow_succ,h.mul,ih,Model.pow_succ]

#print axioms power_size
#print axioms exit
end Cyclic.Sharp.Transfer
