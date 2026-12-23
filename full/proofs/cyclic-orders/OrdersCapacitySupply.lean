import OrdersCapacityDifference

/-! Package the per-direction witnesses as one supply.
A zero hidden direction requires no recurrence. -/
noncomputable section
namespace Cyclic.Orders.Joint.Capacity
open Finset Module
open NearFour.ShortGrid (Coeff)
open Menu (cost eval)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I E : Type} [Fintype I] [AddCommGroup E] {d p B H : ℕ}
variable {J : Type} {m : J → ℕ} {x : I → E} {j : J}
  {L : ∀ j, E →+ (Fin (m j) → ℚ)}

theorem available_zero (x : I → E) (L : ∀ j, E →+ (Fin (m j) → ℚ))
    (j : J) (p B : ℕ) (hB : 1 ≤ B) : Available x L j p B 0 := by
  let S := (range p).image (Nat.cast : ℕ → ℚ)
  have hc : S.card = p := by
    unfold S
    rw [card_image_of_injective _ Nat.cast_injective,card_range]
  refine ⟨S,by rw [hc];exact Nat.le_mul_of_pos_left _ hB,?_⟩
  intro q _
  refine ⟨0,by simp [cost],?_,?_⟩
  · intro k _
    simp [eval]
  have h₀ : liftRow (0 : Coeff (m j)) = 0 := by ext; simp [liftRow]
  simp [eval,h₀]

theorem supply (hB : 1 ≤ B) (y : I → Coeff (m j))
    (hs : ∀ i, y i ≠ 0 → Available x L j p B (y i)) :
    Nonempty (Supply x y (L j) (pure L j) p B 2) := by
  have h (i) : Available x L j p B (y i) := by
    by_cases hi : y i = 0
    · rw [hi]
      exact available_zero _ _ _ _ _ hB
    exact hs i hi
  unfold Available at h
  choose S hS hh using h
  choose w hw hp hl using fun i (a : S i) => hh i a.val a.property
  exact ⟨⟨S,w,hS,hw,hp,hl⟩⟩

#print axioms supply
end Cyclic.Orders.Joint.Capacity
end
