import OrdersMomentsRecover

/-! Boolean upper moments and their integral Möbius inverse. -/
noncomputable section
namespace Cyclic.Orders.Moments
open Finset Cube
open scoped Classical BigOperators
set_option autoImplicit false

variable {k : ℕ} {A H J : Type} [AddCommGroup A] [AddCommGroup H]

def moment (s : Word k) (a : Word k → A) := ∑ t : Word k with s ⊆ t, a t

def weights (p : Word k → A) (t : Word k) :=
  ∑ u : Word k, if t ⊆ u then sign t • sign u • p u else 0

lemma moment_upper (s : Word k) (a : Word k → A) :
    moment s a = ∑ t ∈ sᶜ.powerset, a (s ∪ t) := by
  symm
  refine sum_bij (fun t _ => s ∪ t) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun _ _ => mem_filter.mpr ⟨mem_univ _,subset_union_left⟩
  · intro t ht u hu h
    ext j
    by_cases hj : j ∈ s
    · have hn (v : Word k) (hv : v ∈ sᶜ.powerset) : j ∉ v :=
        fun e => mem_compl.mp (mem_powerset.mp hv e) hj
      simp [hn t ht,hn u hu]
    · simpa [hj] using (show j ∈ s ∪ t ↔ j ∈ s ∪ u by rw [h])
  · intro u hu
    refine ⟨u \ s,mem_powerset.mpr ?_,union_sdiff_of_subset (mem_filter.mp hu).2⟩
    exact fun _ h => mem_compl.mpr (mem_sdiff.mp h).2

lemma sign_union {u v : Word k} (h : Disjoint u v) :
    sign (u ∪ v) = sign u * sign v := by
  rw [sign,card_union_of_disjoint h,pow_add]; rfl

lemma moment_face (u : Word k) (f : H → A) (c : Params k H) :
    moment u (fun t => sign t • f (slot t c)) = face u f c := by
  rw [moment_upper,face,diff,signed,Finset.smul_sum]
  apply sum_congr rfl
  intro t ht
  have hd : Disjoint u t := Finset.disjoint_left.mpr fun _ hu hj =>
    mem_compl.mp (mem_powerset.mp ht hj) hu
  rw [sign_union hd,smul_smul]
  simp only [sign,upper,slot_eq,sum_union hd,add_assoc]

lemma interval_cancel (s u : Word k) (a : A) :
    (∑ t ∈ sᶜ.powerset, if s ∪ t ⊆ u then sign (s ∪ t) • sign u • a else 0) =
      if s = u then a else 0 := by
  by_cases he : s = u
  · subst u
    rw [if_pos rfl,sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
    · simp [sign_sign]
    · intro t ht hne
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hne
      exact if_neg fun h => mem_compl.mp (mem_powerset.mp ht hi) (h (mem_union_right _ hi))
  rw [if_neg he]
  by_cases hs : s ⊆ u
  · obtain ⟨i,hi,hn⟩ := not_subset.mp (show ¬u ⊆ s from fun h => he (Subset.antisymm hs h))
    have hc := mem_compl.mpr hn
    let p := fun t => if s ∪ t ⊆ u then sign s • sign u • a else 0
    have hsum : (∑ t ∈ sᶜ.powerset, if s ∪ t ⊆ u then sign (s ∪ t) • sign u • a else 0) =
        signed sᶜ p := by
      apply sum_congr rfl
      intro t ht
      have hd : Disjoint s t := Finset.disjoint_left.mpr fun _ hu hj =>
        mem_compl.mp (mem_powerset.mp ht hj) hu
      rw [sign_union hd,mul_comm,mul_smul]
      by_cases hu : s ∪ t ⊆ u <;> simp only [p,hu,if_true,if_false,smul_zero,sign]
    rw [hsum,← insert_erase hc,signed_insert (notMem_erase _ _)]
    apply sub_eq_zero.mpr
    apply signed_congr
    intro t _
    simp [p,union_subset_iff,insert_subset_iff,hi]
  · apply sum_eq_zero
    intro t _
    exact if_neg fun h => hs (union_subset_iff.mp h).1

theorem moment_weights (s : Word k) (p : Word k → A) :
    moment s (weights p) = p s := by
  rw [moment_upper]
  unfold weights
  rw [sum_comm]
  simp only [interval_cancel]
  simp

lemma moment_cast (s : Word k) (p : Word k → J → ℤ) :
    moment s (fun t => castRow (p t)) = castRow (moment s p) := by
  ext j
  simp [moment,castRow,Finset.sum_apply]

lemma weights_bound {p : Word k → J → ℤ} {B : ℝ} (h : ∀ u j, |(p u j : ℝ)| ≤ B)
    (t : Word k) (j : J) : |(weights p t j : ℝ)| ≤ volume k * B := by
  rw [weights,Finset.sum_apply,Int.cast_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  have he (u : Word k) : |(((if t ⊆ u then sign t • sign u • p u else (0 : J → ℤ)) j) : ℝ)| ≤ B := by
    split
    · rw [abs_sign,abs_sign]
      exact h u j
    · simpa using (abs_nonneg _).trans (h u j)
  refine (sum_le_sum (s := univ) fun u _ => he u).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,← size_word]; rfl

#print axioms moment_weights
end Cyclic.Orders.Moments
end
