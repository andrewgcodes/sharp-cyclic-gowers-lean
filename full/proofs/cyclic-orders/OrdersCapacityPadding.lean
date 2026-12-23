import OrdersCapacityPure

/-! Use independent directions only from the alphabet itself.
The argument includes rank zero, when the empty word is a
valid, unique padding input. -/
noncomputable section
namespace Cyclic.Orders.Joint.Capacity
open Finset Module
open NearFour.ShortGrid (Coeff)
open Menu (cost eval)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I E : Type} [Fintype I] [AddCommGroup E] {d p B H : ℕ}
variable {J : Type} [Fintype J] {m : J → ℕ}

theorem padding {x : I → E} {y : ∀ j, I → Coeff (m j)}
    {L : ∀ j, E →+ (Fin (m j) → ℚ)}
    (A : ∀ j, Supply x (y j) (L j) (pure L j) p B H) :
    ∃ S : Finset (I → ℤ),
      (∀ w ∈ S, cost w ≤ Fintype.card J*((∑ j, m j)*H)) ∧
      Set.InjOn (eval x) (S : Set (I → ℤ)) ∧
      p^(∑ j, dimension (y j)) ≤ B^(∑ j, dimension (y j)) * S.card := by
  choose b hb using fun j => independent (y j)
  have hi := total_injective A b hb
  have hm : Function.Injective (assemble A b) := fun _ _ h => hi (congrArg (eval x) h)
  refine ⟨univ.image (assemble A b),?_,?_,?_⟩
  · intro w hw
    obtain ⟨z,_,rfl⟩ := mem_image.mp hw
    apply cost_sum
    intro j
    exact ((A j).short_sum (b j) (z j)).trans (Nat.mul_le_mul_right _
      ((dimension_le _).trans (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j))))
  · intro u hu w hw he
    obtain ⟨a,_,rfl⟩ := mem_image.mp hu
    obtain ⟨c,_,rfl⟩ := mem_image.mp hw
    exact congrArg (assemble A b) (hi he)
  rw [card_image_of_injective _ hm,card_univ]
  exact drawing_size A b

#print axioms padding
end Cyclic.Orders.Joint.Capacity
end
