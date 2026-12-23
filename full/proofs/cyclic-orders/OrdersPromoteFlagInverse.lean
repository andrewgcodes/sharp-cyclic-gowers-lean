import OrdersPromoteFlagDefs

/-! A finite telescoping estimate for reciprocal squares. -/
noncomputable section
namespace Cyclic.Orders.Flag.Fraction
open Finset
open scoped Classical
set_option autoImplicit false

def invWeight (k : ℕ) : ℝ := 1/((k:ℝ)+1)

lemma inv_step (k : ℕ) :
    (invWeight k)^2 + 2 * invWeight (k+1) ≤ 2 * invWeight k := by
  unfold invWeight
  push_cast
  field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

lemma inv_sum {H : ℕ} (s : Finset ℕ) (h : ∀ k ∈ s, H ≤ k) :
    ∑ k ∈ s, (invWeight k)^2 ≤ 2 * invWeight H := by
  induction s using Finset.strongInductionOn generalizing H with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with hs|hs
    · rw [hs,sum_empty];unfold invWeight;positivity
    let k := s.min' hs
    have hk : k ∈ s := min'_mem _ _
    have hl : ∀ i ∈ s.erase k, k+1 ≤ i := by
      intro i hi
      have hmin : k ≤ i := min'_le _ _ (mem_erase.mp hi).2
      exact Nat.lt_of_le_of_ne hmin (mem_erase.mp hi).1.symm
    have hu := ih (s.erase k) (erase_ssubset hk) hl
    rw [← add_sum_erase s _ hk]
    refine ((add_le_add le_rfl hu).trans (inv_step k)).trans ?_
    unfold invWeight
    have := h k hk
    gcongr

lemma inv_signed {H : ℕ} {ι : Type} (s : Finset ι) (f : ι → ℤ)
    (hf : Function.Injective f) (h : ∀ i ∈ s, H ≤ (f i).natAbs) :
    ∑ i ∈ s, (invWeight (f i).natAbs)^2 ≤ 4 * invWeight H := by
  let g := fun i => (f i).natAbs
  have one (T : Finset ι) (ht : T ⊆ s) (hi : Set.InjOn g T) :
      ∑ i ∈ T, (invWeight (f i).natAbs)^2 ≤ 2 * invWeight H := by
    have he : ∀ k ∈ T.image g, H ≤ k := by
      intro k hk
      obtain ⟨i,hI,rfl⟩ := mem_image.mp hk
      exact h i (ht hI)
    have hh := inv_sum (T.image g) he
    rw [sum_image hi] at hh
    exact hh
  rw [← sum_filter_add_sum_filter_not s (fun i => 0 ≤ f i),
    show 4 * invWeight H = 2 * invWeight H + 2 * invWeight H by ring]
  apply add_le_add (one _ (filter_subset _ _) ?_) (one _ (filter_subset _ _) ?_)
  · intro i hi j hj he
    apply hf
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    unfold g at he
    omega
  intro i hi j hj he
  apply hf
  have := (mem_filter.mp hi).2
  have := (mem_filter.mp hj).2
  unfold g at he
  omega

#print axioms inv_signed
end Cyclic.Orders.Flag.Fraction
end
