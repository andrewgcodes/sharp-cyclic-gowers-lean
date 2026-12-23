import OrdersMomentsNearFourScales

/-! A weighted doubling radius turns a single witness into a whole ball
with constant selector mass. All sums include repeated candidates. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Selector
open Finset
open scoped Classical BigOperators
set_option autoImplicit false

variable {I : Type} [Fintype I] {m : ℕ} {η : ℝ}
  {W c : I → ℝ} {D : I → I → ℝ}

lemma doubling (m : ℕ) (f : ℕ → ℝ) (h₀ : 1/2 ≤ f 0) (hq : f (q m) ≤ (2:ℝ)^m) :
    ∃ r < q m, f (r+1) ≤ 2*f r := by
  by_contra! hh
  have hi (r : ℕ) (hr : r ≤ q m) : (2:ℝ)^r * (1/2) ≤ f r := by
    induction r with
    | zero => simpa using h₀
    | succ r ih =>
      rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)).trans (hh r hr).le
  have h := (hi (q m) le_rfl).trans hq
  rw [q,pow_add] at h
  linarith only [h,show (0:ℝ) < 2^m by positivity]

def ball (m : ℕ) (η : ℝ) (D : I → I → ℝ) (i : I) (r : ℕ) :=
  univ.filter (fun j => D j i ≤ (r:ℝ) * ρ m η)

lemma mem_ball {i j : I} {r : ℕ} :
    j ∈ ball m η D i r ↔ D j i ≤ (r:ℝ) * ρ m η := by simp [ball]

lemma ball_small (hη : 0 < η) {i j : I} {r : ℕ} (hr : r < q m)
    (hj : j ∈ ball m η D i r) : D j i ≤ η/100 := by
  exact (mem_ball.mp hj).trans ((mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hr.le) (ρ_pos m hη).le).trans_eq (rho_length _ _))

lemma ball_initial (m : ℕ) (hη : 0 < η) (hW : ∀ j, 0 ≤ W j)
    (i : I) (hd : D i i = 0) (hi : 1/2 ≤ W i) (r : ℕ) :
    1/2 ≤ ∑ j ∈ ball m η D i r, W j := by
  have h : i ∈ ball m η D i r :=
    mem_ball.mpr (hd.le.trans (mul_nonneg (Nat.cast_nonneg _) (ρ_pos m hη).le))
  exact hi.trans (single_le_sum (fun j _ => hW j) h)

lemma ball_cap (hm : Fintype.card I ≤ 2^m) (hw : ∀ i, W i ≤ 1)
    (i : I) (r : ℕ) : ∑ j ∈ ball m η D i r, W j ≤ (2:ℝ)^m := by
  refine (sum_le_sum (fun j _ => hw j)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (card_le_univ _).trans hm

lemma H_ball (hm : Fintype.card I ≤ 2^m) (hη : 0 < η) (hW : ∀ j, 0 ≤ W j)
    (hw : ∀ j, W j ≤ 1) (hd : ∀ i j, 0 ≤ D i j)
    (ht : ∀ i j l, D j i ≤ D l j + D l i)
    (i : I) (r : ℕ) (l : I) (hl : l ∈ ball m η D i r) :
    H m η W D l ≤ 2 + ∑ j ∈ ball m η D i (r+1), W j := by
  let f := fun j => W j * kernel m η (D l j)
  let s := ball m η D i (r+1)
  have hf (j) : f j ≤ W j :=
    mul_le_of_le_one_right (hW j) (kernel_le_one m hη (hd _ _))
  have hsmall : ∑ j ∈ univ \ s, f j ≤ 1 := by
    apply charge_tail hm
    intro j hj
    have he := (mem_sdiff.mp hj).2
    have hlarge : ¬ D j i ≤ ((r+1:ℕ) : ℝ) * ρ m η := fun h => he (mem_ball.mpr h)
    push_cast at hlarge
    have hρ : ρ m η ≤ D l j := by
      linarith only [mem_ball.mp hl,ht i j l,not_le.mp hlarge]
    exact (mul_le_of_le_one_left (kernel_pos _ _ _).le (hw j)).trans (kernel_far m hη hρ)
  have hsplit := sum_sdiff (subset_univ s) (f := f)
  have hnear : ∑ j ∈ s, f j ≤ ∑ j ∈ s, W j := sum_le_sum (fun j _ => hf j)
  change 1 + ∑ j, f j ≤ 2 + ∑ j ∈ s, W j
  linarith only [hsplit,hnear,hsmall]

lemma full_ball_weight (hW : ∀ j, 0 ≤ W j)
    (i : I) (r : ℕ)
    (hi : 1/2 ≤ ∑ j ∈ ball m η D i r, W j)
    (hH : ∀ j ∈ ball m η D i r, H m η W D j ≤ 2 + 2 * ∑ l ∈ ball m η D i r, W l)
    (hc : ∀ j ∈ ball m η D i r, η/3 ≤ c j) :
    1/6 ≤ ∑ j ∈ ball m η D i r, weight m η W c D j := by
  let u := ball m η D i r
  let s := ∑ j ∈ u, W j
  have hs : 1/2 ≤ s := hi
  have hp : 0 < s := by linarith
  have he (j) (hj : j ∈ u) : W j / (6*s) ≤ weight m η W c D j := by
    rw [weight,gate_full m (hc j hj),mul_one]
    refine div_le_div_of_nonneg_left (hW _) (H_pos _ _ hW D j) ?_
    exact (hH j hj).trans (show 2 + 2*s ≤ 6*s by linarith)
  refine le_trans ?_ (sum_le_sum he)
  rw [← sum_div]
  change 1/6 ≤ s / (6*s)
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem ball_weight (hm : Fintype.card I ≤ 2^m) (hη : 0 < η)
    (hW : ∀ j, 0 ≤ W j) (hw : ∀ j, W j ≤ 1)
    (hd : ∀ i j, 0 ≤ D i j) (ht : ∀ i j l, D j i ≤ D l j + D l i)
    (i : I) (hii : D i i = 0) (hi : 1/2 ≤ W i)
    (hc : ∀ j, D j i ≤ η/100 → η/3 ≤ c j) :
    ∃ u : Finset I, (∀ j ∈ u, D j i ≤ η/100) ∧ 1/6 ≤ ∑ j ∈ u, weight m η W c D j := by
  have hn := ball_initial m hη hW i hii hi
  obtain ⟨r,hr,h⟩ := doubling m (fun r => ∑ j ∈ ball m η D i r, W j)
    (hn 0) (ball_cap hm hw _ _)
  refine ⟨_,fun _ hj => ball_small hη hr hj,full_ball_weight hW i r (hn r) ?_ ?_⟩
  · intro j hj
    exact (H_ball hm hη hW hw hd ht i r j hj).trans (add_le_add le_rfl h)
  · exact fun j hj => hc j (ball_small hη hr hj)

#print axioms ball_weight
end Cyclic.Orders.NearFour.Selector
end
