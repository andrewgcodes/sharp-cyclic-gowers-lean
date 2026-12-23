import NetworkPrune

noncomputable section
open Finset
open scoped Classical
namespace Cyclic.Network
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {n d k : ℕ}

def tests (R : Rel H d) (p : H × H) (B : Finset H) : Set (Vec d) :=
  {c | ∃ b ∈ B, batch R p.1 (p.2+b) c}

omit [Fintype H] in
lemma tests_mono (R : Rel H d) (p : H × H) {B B' : Finset H} (h : B ⊆ B') :
    tests R p B ⊆ tests R p B' := by
  rintro c ⟨b,hb,r⟩
  exact ⟨b,h hb,r⟩

def Complete (R : Rel H d) (p : H × H) (B : Finset H) :=
  hull (occ R p.1) ≤ hull (tests R p B)

def weight (R : Rel H d) (p : H × H) (B : Finset H) : ℝ :=
  if Complete R p B then 0 else 2 ^ (d - rk (hull (tests R p B)))

omit [Fintype H] in
lemma weight_nonneg (R : Rel H d) (p : H × H) (B : Finset H) : 0 ≤ weight R p B := by
  unfold weight
  split <;> positivity

omit [Fintype H] in
lemma weight_le (R : Rel H d) (p : H × H) (B : Finset H) : weight R p B ≤ 2 ^ d := by
  unfold weight
  split
  · positivity
  · exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)

omit [Fintype H] in
lemma weight_insert (R : Rel H d) (p : H × H) (B : Finset H) (b : H) :
    weight R p (insert b B) +
      (if escape R p.1 (hull (tests R p B)) (p.2+b) then weight R p B / 2 else 0) ≤
        weight R p B := by
  have hm := hull_mono (tests_mono R p (subset_insert b B))
  by_cases he : escape R p.1 (hull (tests R p B)) (p.2+b)
  · rw [if_pos he]
    obtain ⟨c,hc,hnc⟩ := he
    have h₁ : ¬ Complete R p B := fun h => hnc (h (mem_hull ⟨p.2+b,hc⟩))
    have h₂ : rk (hull (tests R p B)) < rk (hull (tests R p (insert b B))) :=
      rk_lt (lt_of_le_not_ge hm (fun h => hnc (h (mem_hull ⟨b,mem_insert_self _ _,hc⟩))))
    have h₃ := rk_le (hull (tests R p (insert b B)))
    unfold weight
    rw [if_neg h₁]
    split
    · linarith [show 0 ≤ (2 : ℝ) ^ (d - rk (hull (tests R p B))) by positivity]
    · have e := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num)
        (show d - rk (hull (tests R p (insert b B))) + 1 ≤
          d - rk (hull (tests R p B)) by omega)
      rw [pow_succ] at e
      linarith
  · rw [if_neg he,add_zero]
    by_cases h : Complete R p (insert b B)
    · rw [weight, if_pos h]
      exact weight_nonneg _ _ _
    · have h' : ¬ Complete R p B := fun h' => h (le_trans h' hm)
      unfold weight
      rw [if_neg h,if_neg h']
      exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le_sub_left (rk_mono hm) _)

def factor (n : ℕ) : ℝ := 1 + 1 / (600 * (n:ℝ))

lemma factor_pos (n : ℕ) : 0 < factor n := by unfold factor; positivity

lemma weight_avg {R : Rel H d} (hr : Robust n R) (hn : 2 ≤ n)
    (p : H × H) (B : Finset H) :
    (∑ b, factor n * weight R p (insert b B)) ≤ ∑ _ : H, weight R p B := by
  let P := fun b => escape R p.1 (hull (tests R p B)) (p.2 + b)
  have h₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have h₁ := sum_le_sum (s := univ) (fun b _ => weight_insert R p B b)
  rw [sum_add_distrib,← num_mul P,sum_const,card_univ,nsmul_eq_mul] at h₁
  change _ + _ ≤ size H * weight R p B at h₁
  have hg : size H * weight R p B ≤ 300 * (n:ℝ) * num P * weight R p B := by
    by_cases hc : Complete R p B
    · simp [weight,hc]
    · have hm : num (escape R p.1 (hull (tests R p B))) ≤ num P := by
        apply num_inj (fun t => t - p.2)
        · intro t ht
          simpa only [P,add_sub_cancel] using ht
        · exact fun _ _ _ _ e => sub_left_injective e
      exact mul_le_mul_of_nonneg_right ((hr _ _ hc).trans
        (mul_le_mul_of_nonneg_left hm (by positivity))) (weight_nonneg _ _ _)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 600 * (n:ℝ) by positivity)
  have h₃ := mul_nonneg (num_nonneg P) (weight_nonneg R p B)
  rw [← mul_sum,sum_const,card_univ,nsmul_eq_mul]
  change factor n * _ ≤ size H * _
  unfold factor
  field_simp
  linarith

def potential (R : Rel H d) (T : Finset (H × H)) (B : Finset H) : ℝ :=
  ∑ p ∈ T, weight R p B

lemma reduce {R : Rel H d} (hr : Robust n R) (hn : 2 ≤ n)
    (T : Finset (H × H)) (B : Finset H) :
    ∃ b, factor n * potential R T (insert b B) ≤ potential R T B := by
  have h : (∑ b, factor n * potential R T (insert b B)) ≤ ∑ _ : H, potential R T B := by
    simp only [potential,mul_sum]
    rw [sum_comm, sum_comm (s := (univ : Finset H))]
    exact sum_le_sum (fun p _ => weight_avg hr hn p B)
  obtain ⟨b,_,hb⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨b,hb⟩

lemma iterate {R : Rel H d} (hr : Robust n R) (hn : 2 ≤ n)
    (T : Finset (H × H)) (m : ℕ) :
    ∃ B : Finset H, B.card ≤ m ∧ factor n ^ m * potential R T B ≤ T.card * 2^d := by
  induction m with
  | zero =>
    refine ⟨∅,le_rfl,?_⟩
    rw [pow_zero,one_mul]
    exact (sum_le_sum (s := T) (fun p _ => weight_le R p ∅)).trans_eq
      (by rw [sum_const,nsmul_eq_mul])
  | succ m ih =>
    obtain ⟨B,hB,h⟩ := ih
    obtain ⟨b,hb⟩ := reduce hr hn T B
    refine ⟨insert b B,(card_insert_le b B).trans (Nat.succ_le_succ hB),?_⟩
    rw [pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hb (pow_nonneg (factor_pos n).le _)).trans h


def width (n : ℕ) := 600 * n * (40 * n)

lemma width_pos (hn : 2 ≤ n) : 0 < width n := by
  have h : 0 < n := by omega
  unfold width
  positivity

lemma width_le (hn : 2 ≤ n) : width n ≤ n^17 := by
  calc
    _ = 24000 * n^2 := by unfold width; ring
    _ ≤ n^15 * n^2 := by
      gcongr
      exact (show 24000 ≤ 2^15 by decide).trans (Nat.pow_le_pow_left hn _)
    _ = n^17 := by ring

lemma factor_width (hn : 2 ≤ n) : (2 : ℝ)^(40*n) ≤ factor n ^ width n := by
  have h₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ 1 / (600 * (n:ℝ)) by
    exact le_trans (by norm_num : (-2:ℝ) ≤ 0) (by positivity)) (600 * n)
  unfold width
  rw [pow_mul (factor n)]
  apply pow_le_pow_left₀ (by norm_num)
  apply le_trans _ h
  push_cast
  field_simp
  norm_num

lemma initial_lt (hn : 2 ≤ n) (hd : d ≤ n) {t : ℕ} (ht : t ≤ 2^(n+10) * width n) :
    (t : ℝ) * 2^d < factor n ^ width n := by
  refine lt_of_lt_of_le ?_ (factor_width hn)
  have hw : width n ≤ 2^(n*17) :=
    (width_le hn).trans (by rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _)
  have hl : t * 2^d < 2^(40*n) := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (ht.trans (Nat.mul_le_mul_left _ hw)))
    rw [← pow_add,← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  exact_mod_cast hl

/-- A common short set of parent offsets spans every target's coefficients.
Each target is a pair (vertex, offset origin). -/
theorem select {R : Rel H d} (hr : Robust n R) (hn : 2 ≤ n) (hd : d ≤ n)
    (T : Finset (H × H)) (ht : T.card ≤ 2^(n+10) * width n) :
    ∃ B : Finset H, B.card ≤ width n ∧ ∀ p ∈ T, Complete R p B := by
  obtain ⟨B,hB,h⟩ := iterate hr hn T (width n)
  refine ⟨B,hB,?_⟩
  intro p hp
  by_contra hc
  have hw : 1 ≤ weight R p B := by
    rw [weight,if_neg hc]
    exact one_le_pow₀ (by norm_num)
  have hp' : 1 ≤ potential R T B :=
    hw.trans (single_le_sum (fun p _ => weight_nonneg R p B) hp)
  have hh := (le_mul_of_one_le_right (pow_nonneg (factor_pos n).le _) hp').trans h
  exact (initial_lt hn hd ht).not_ge hh

#print axioms select

end Cyclic.Network
end
