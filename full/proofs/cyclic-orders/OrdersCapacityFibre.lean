import OrdersCapacitySupply

/-! Keep a common value of the nuisance coordinates before
subtracting letters. There is no need for a common event across
the choices of nonzero direction. -/
noncomputable section
namespace Cyclic.Orders.Joint.Capacity
open Finset Module
open NearFour.ShortGrid (Coeff)
open Menu (cost eval)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I E : Type} [Fintype I] [AddCommGroup E] {d p B H : ℕ}
variable {J T : Type} {m : J → ℕ} {x : I → E} {j : J}
  {L : ∀ j, E →+ (Fin (m j) → ℚ)}

theorem fibre [NeZero p] {v : Coeff (m j)}
    (S : Finset I) (hS : p ≤ B*S.card)
    (label : I → T) (R : ℕ) (hr : (S.image label).card ≤ R)
    (q : I → ℚ) (hq : Set.InjOn q S)
    (hf : ∀ i ∈ S, L j (x i) = q i • liftRow v)
    (ho : ∀ i ∈ S, ∀ i' ∈ S, label i = label i' → ∀ k, k ≠ j → L k (x i) = L k (x i')) :
    Available x L j p (B*R) v := by
  have h : S.Nonempty := card_pos.mp (Nat.pos_of_ne_zero
    (fun he => by rw [he,mul_zero] at hS;exact (Nat.pos_of_ne_zero (NeZero.ne p)).not_ge hS))
  obtain ⟨t,_,ht⟩ := exists_max_image (S.image label)
    (fun z => (S.filter fun i => label i = z).card) (h.image _)
  let F := S.filter fun i => label i = t
  have hc : S.card ≤ R*F.card := by
    have he : S.card = ∑ z ∈ S.image label, (S.filter fun i => label i = z).card := by
      erw [sum_card_fiberwise_eq_card_filter S (S.image label) label,
        filter_true_of_mem (fun i hi => mem_image_of_mem _ hi)]
    apply le_trans he.le
    exact (sum_le_sum ht).trans (by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ hr)
  have hm : p ≤ B*R*(F.image q).card := by
    rw [card_image_of_injOn (hq.mono (filter_subset _ _)),mul_assoc]
    exact hS.trans (Nat.mul_le_mul_left _ hc)
  choose f h₁ h₂ using fun i : ↥(F.image q) => mem_image.mp i.property
  refine subtract _ hm f ?_ ?_
  · intro i
    exact (hf _ (mem_filter.mp (h₁ i)).1).trans (by rw [h₂])
  intro i i'
  exact ho _ (mem_filter.mp (h₁ i)).1 _ (mem_filter.mp (h₁ i')).1
    ((mem_filter.mp (h₁ i)).2.trans (mem_filter.mp (h₁ i')).2.symm)

#print axioms fibre
end Cyclic.Orders.Joint.Capacity
end
