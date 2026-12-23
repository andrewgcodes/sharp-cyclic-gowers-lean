import OrdersShortAgreementRates
import ShortLiftVariance

noncomputable section
namespace Cyclic.Orders.Agreement
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H X : Type} [AddCommGroup H] [AddCommGroup X] {e k L n m : ℕ}

namespace Propagate
open Cube Counting Short.Lift
variable [Fintype X] {p a : ℕ}

def common (D : X → Prop) (a : X) (x : X) := D x ∧ D (x+a)
def overlap (D : X → Prop) (L : ℕ) (a : X) := eps (L+L+1) ≤ pr (common D a)

lemma density_half (L : ℕ) : eps (L+L+1) + eps (L+L+1) = eps L * eps L := by
  rw [eps,eps,pow_succ,pow_add]
  field_simp
  ring

lemma overlap_many {D : X → Prop} (hd : eps L ≤ pr D) :
    eps (L+L+1) ≤ pr (overlap D L) := by
  let t := eps (L+L+1)
  have h : pr D * eps L ≤ pr (fun z : X × X => common D z.2 z.1) := by
    refine pr_partial D (fun x y => common D y x) ?_
    intro i hi
    simpa only [common,hi,true_and,pr_add] using
      (show eps L ≤ pr (fun y => D (i+y)) by rw [pr_add];exact hd)
  rw [pr_pair_rev (fun x y => common D y x)] at h
  have hm : (Law.unif X).avg (fun a => pr (common D a)) ≤ pr (overlap D L) + t := by
    unfold pr Law.probability
    conv_rhs => rhs; rw [← (Law.unif X).avg_const t]
    rw [← Law.avg_add]
    apply Law.avg_mono
    intro i _
    split
    · exact (pr_range _).2.trans (le_add_of_nonneg_right (eps_pos _).le)
    · next hn => rw [zero_add]; exact le_of_not_ge hn
  have hp := (mul_le_mul_of_nonneg_right hd (eps_pos L).le).trans (h.trans hm)
  rw [← density_half] at hp
  exact le_of_add_le_add_right hp

/-- Two independent free variables suffice. For a random pair, one
of the divisor samples hits E outside a very small exceptional set. -/
lemma few_misses (hp : p.Prime) (hann : ∀ x : X, p^a • x = 0)
    (T : Finset ℕ) (ht : ∀ i ∈ T, i < p) (E : X → Prop) (he : eps L ≤ pr E)
    (hT : T.card = 2^(L+(L+L+1))) :
    pr (fun z : X × X => ¬∃ j ∈ T, E (affine j z)) ≤ eps (L+L+1) := by
  let f := fun x => (if E x then size X else 0) - num E
  have hN := size_pos X
  have hs' := (le_pr _ _).mp he
  have hs : 0 < num E := lt_of_lt_of_le (mul_pos (eps_pos _) hN) hs'
  have ht' : 0 < (T.card:ℝ) := by rw [hT]; positivity
  have hf : ∑ x, f x = 0 := by
    simp only [f,sum_sub_distrib,← num_mul,sum_const,card_univ,nsmul_eq_mul,size]
    ring
  have hf2 : ∑ x, f x^2 ≤ size X^2 * num E := by
    have h (x) : f x ^ 2 =
        (if E x then size X ^ 2 - 2 * size X * num E else 0) + num E ^ 2 := by
      unfold f
      split <;> ring
    simp only [h,sum_add_distrib,← num_mul,sum_const,card_univ,nsmul_eq_mul]
    change _ + size X * _ ≤ _
    linarith only [mul_nonneg hN.le (sq_nonneg (num E))]
  let miss := fun z : X × X => ¬∃ j ∈ T, E (affine j z)
  have hbound : num miss * ((T.card:ℝ)*num E)^2 ≤
      ∑ z : X × X, (∑ i ∈ T, f (affine i z))^2 := by
    rw [num_mul]
    apply sum_le_sum
    intro z _
    split
    next h =>
      have hm (i) (hi : i ∈ T) : f (affine i z) = -num E := by
        simp [f,show ¬ E (affine i z) from fun hi' => h ⟨i,hi,hi'⟩]
      rw [sum_congr rfl hm,sum_const,nsmul_eq_mul,mul_neg,neg_sq]
    next => exact sq_nonneg _
  rw [affine_variance hp hann T ht f hf] at hbound
  have h' := hbound.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hf2 hN.le) ht'.le)
  have hsmall : num miss * ((T.card:ℝ) * num E) ≤ size X^3 := by
    apply le_of_mul_le_mul_left _ (mul_pos ht' hs)
    linarith only [h']
  apply (pr_le _ _).mpr
  rw [size_prod]
  apply le_of_mul_le_mul_right _ (mul_pos ht' hs)
  apply hsmall.trans
  calc
    _ = eps (L+L+1)*(size X*size X)*((T.card:ℝ)*(eps L*size X)) := by
      rw [hT,Nat.cast_pow,Nat.cast_ofNat,pow_add _ L,eps,eps]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs' ht'.le)
      (mul_nonneg (eps_pos _).le (mul_nonneg hN.le hN.le))

def depth (L : ℕ) := (L+(L+L+1))^2

def path (E : X → Prop) (x : X) (L : ℕ) (z : X × X) : Prop :=
  ∃ D ≤ 2^(depth L), ∃ j ∈ D.divisors,
    E (x-D • z.2) ∧ E z.1 ∧ E (z.1+j • z.2)

theorem path_many (hp : p.Prime) (hann : ∀ x : X, p^a • x = 0)
    (hP : 2^(depth L) < p) {E : X → Prop} (he : eps L ≤ pr E) (x : X) :
    eps (L+L+1) ≤ pr (path E x L) := by
  obtain ⟨D,hD,hb,hc,_⟩ := many_divisors (L+(L+L+1))
  have hdp : D < p := hb.trans_lt hP
  have ht (j) (hj : j ∈ D.divisors) : j < p := (Nat.le_of_dvd hD (Nat.dvd_of_mem_divisors hj)).trans_lt hdp
  have hm := few_misses hp hann _ ht E he hc
  let e := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (small_injective hp hann hD hdp))
  have hpair : pr E * eps L ≤ pr (fun z : X × X => E z.1 ∧ E (x-D • z.2)) := by
    apply pr_partial E (fun y v => E y ∧ E (x-D • v))
    intro y hy
    simp only [hy,true_and]
    change eps L ≤ pr (fun v => (fun w => E (x-w)) (e v))
    rw [pr_equiv e (fun w => E (x-w)),pr_sub];exact he
  have h := pr_replace ((mul_le_mul_of_nonneg_right he (eps_pos _).le).trans hpair) hm
  rw [← density_half,add_sub_cancel_right] at h
  refine h.trans (pr_mono ?_)
  rintro z ⟨⟨h₁,h₂⟩,i,hi,h₃⟩
  exact ⟨D,hb,i,hi,h₂,h₁,h₃⟩

#print axioms path_many
end Propagate

end Cyclic.Orders.Agreement
end
