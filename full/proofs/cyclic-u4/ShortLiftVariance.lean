import ShortLiftDivisors

/-! The divisor test: pairwise independence of the affine samples
s + d v and a second-moment estimate, with unnormalized counts. -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic.Short.Lift
open Cube Counting
set_option autoImplicit false

variable {H : Type} [AddCommGroup H] [Fintype H] {p e D : ℕ}

def affine (d : ℕ) (x : H × H) := x.1 + d • x.2

omit [Fintype H] in
theorem affine_eq (hp : Nat.Prime p) (hann : ∀ x : H, p^e • x = 0)
    {a b : ℕ} (hlt : a < b) (hb : b < p) {x y : H × H}
    (ha' : affine a x = affine a y) (hb' : affine b x = affine b y) : x = y := by
  have h (z : H × H) : affine b z - affine a z = (b-a) • z.2 := by
    rw [affine,affine,sub_nsmul _ hlt.le]
    abel
  have h₂ : x.2 = y.2 := by
    apply small_injective hp hann (Nat.sub_pos_of_lt hlt) ((Nat.sub_le _ _).trans_lt hb)
    exact (h x).symm.trans ((congrArg₂ (· - ·) hb' ha').trans (h y))
  rw [affine,affine,h₂] at ha'
  exact Prod.ext (add_right_cancel ha') h₂

theorem affine_cross (hp : Nat.Prime p) (hann : ∀ x : H, p^e • x = 0)
    {a b : ℕ} (ha : a < p) (hb : b < p) (hne : a ≠ b)
    (f : H → ℝ) (hf : ∑ x, f x = 0) :
    ∑ x : H × H, f (affine a x) * f (affine b x) = 0 := by
  let g := fun x : H × H => (affine a x,affine b x)
  have hg : Function.Injective g := by
    intro x y h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · exact affine_eq hp hann hlt hb h₁ h₂
    · exact affine_eq hp hann hlt ha h₂ h₁
  rw [Fintype.sum_bijective g (Finite.injective_iff_bijective.mp hg) _
    (fun z => f z.1 * f z.2) (fun _ => rfl), Fintype.sum_prod_type]
  simp only [← mul_sum,hf,mul_zero,sum_const_zero]

theorem affine_square (a : ℕ) (f : H → ℝ) :
    ∑ x : H × H, f (affine a x)^2 = size H * ∑ y, f y^2 := by
  rw [Fintype.sum_prod_type,sum_comm]
  have h (v : H) : ∑ x, f (affine a (x,v))^2 = ∑ x, f x^2 :=
    Equiv.sum_comp (Equiv.addRight (a • v)) (fun x => f x^2)
  simp only [h,sum_const,nsmul_eq_mul,card_univ,size]

theorem affine_variance (hp : Nat.Prime p) (hann : ∀ x : H, p^e • x = 0)
    (T : Finset ℕ) (ht : ∀ i ∈ T, i < p) (f : H → ℝ) (hf : ∑ x, f x = 0) :
    ∑ x : H × H, (∑ i ∈ T, f (affine i x))^2 = T.card * (size H * ∑ x, f x^2) := by
  have h (x : H × H) : (∑ i ∈ T, f (affine i x))^2 =
      ∑ i ∈ T, ∑ j ∈ T, f (affine i x) * f (affine j x) := by rw [sq,sum_mul_sum]
  simp_rw [h]
  rw [sum_comm]
  have hd (i : ℕ) (hi : i ∈ T) :
      (∑ x : H × H, ∑ j ∈ T, f (affine i x) * f (affine j x)) =
        size H * ∑ x, f x^2 := by
    rw [sum_comm,sum_eq_single_of_mem i hi]
    · simpa only [sq] using affine_square i f
    · exact fun j hj hji => affine_cross hp hann (ht i hi) (ht j hj) hji.symm f hf
  rw [sum_congr rfl hd, sum_const, nsmul_eq_mul]

def hit (S : H → Prop) (T : Finset ℕ) (v : H) : Prop :=
  ∃ d ∈ T, ∃ a b, S a ∧ S b ∧ d • v = a-b

theorem hit_many (hp : Nat.Prime p) (hann : ∀ x : H, p^e • x = 0)
    (T : Finset ℕ) (ht : ∀ i ∈ T, i < p) (S : H → Prop) {R : ℝ}
    (hsize : size H ≤ R * num S) (hR : 0 < R) (hT : 2*R^2 < T.card) :
    1/2 < pr (hit S T) := by
  let f := fun x => (if S x then size H else 0) - num S
  have hN := size_pos H
  have hs : 0 < num S := pos_of_mul_pos_right (hN.trans_le hsize) hR.le
  have ht' : 0 < (T.card : ℝ) := lt_trans (by positivity) hT
  have hf : ∑ x, f x = 0 := by
    simp only [f,sum_sub_distrib,← num_mul,sum_const,card_univ,nsmul_eq_mul,size]
    ring
  have hf2 : ∑ x, f x^2 ≤ size H^2 * num S := by
    have h (x) : f x ^ 2 =
        (if S x then size H ^ 2 - 2 * size H * num S else 0) + num S ^ 2 := by
      unfold f
      split <;> ring
    simp only [h,sum_add_distrib,← num_mul,sum_const,card_univ,nsmul_eq_mul]
    change _ + size H * _ ≤ _
    linarith only [mul_nonneg hN.le (sq_nonneg (num S))]
  let miss := fun v => ¬ hit S T v
  have hbound : num S * num miss * ((T.card : ℝ) * num S)^2 ≤
      ∑ z : H × H, (∑ i ∈ T, f (affine i z))^2 := by
    rw [← num_prod, num_mul]
    apply sum_le_sum
    intro z _
    split
    next h =>
      have hm (i) (hi : i ∈ T) : f (affine i z) = -num S := by
        have hmiss : ¬ S (affine i z) := by
          intro ha
          exact h.2 ⟨i,hi,_,_,ha,h.1,by rw [affine, add_sub_cancel_left]⟩
        simp [f,hmiss]
      rw [sum_congr rfl hm,sum_const,nsmul_eq_mul,mul_neg,neg_sq]
    next => exact sq_nonneg _
  rw [affine_variance hp hann T ht f hf] at hbound
  have h' := hbound.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hf2 hN.le) ht'.le)
  have hu : num miss * (T.card : ℝ) * num S^2 ≤ size H^3 := by
    apply le_of_mul_le_mul_left _ (mul_pos ht' hs)
    linarith only [h']
  have hstrict : 2 * size H^2 < T.card * num S^2 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN.le hsize 2)
      (by norm_num : (0:ℝ) ≤ 2)) ?_
    rw [mul_pow,← mul_assoc]
    exact mul_lt_mul_of_pos_right hT (by positivity)
  have hh : num miss < 1/2 * size H := by
    apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℝ) ≤ (T.card : ℝ) * num S^2)
    rw [← mul_assoc (num miss)]
    apply hu.trans_lt
    linarith only [mul_lt_mul_of_pos_left hstrict hN]
  have hpr : pr miss < 1/2 := by
    rw [pr_num,div_lt_iff₀ hN]
    exact hh
  rw [show pr miss = 1-pr (hit S T) from pr_not _] at hpr
  linarith only [hpr]

theorem difference_rep (hp : Nat.Prime p) (hann : ∀ x : H, p^e • x = 0)
    (hD : D < p) (S : H → Prop) {R : ℝ} (hsize : size H ≤ R * num S)
    (hR : 0 < R) (hT : 2*R^2 < D.divisors.card) (t : H) :
    ∃ u v, u-v = t ∧ hit S D.divisors u ∧ hit S D.divisors v := by
  have ht (i) (hi : i ∈ D.divisors) : i < p :=
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hi).2)
      (Nat.mem_divisors.mp hi).1).trans_lt hD
  have h := hit_many hp hann _ ht S hsize hR hT
  have h' := pr_replace (P := hit S D.divisors) (Q := fun x => hit S D.divisors (x-t))
    le_rfl (le_refl _)
  rw [pr_not (fun x => hit S D.divisors (x-t)), pr_shift_sub] at h'
  obtain ⟨u,hu,hv⟩ := pr_exists (lt_of_lt_of_le (by linarith only [h]) h')
  exact ⟨u,u-t,by abel,hu,hv⟩

#print axioms affine_variance
#print axioms hit_many
#print axioms difference_rep

end Cyclic.Short.Lift
end
