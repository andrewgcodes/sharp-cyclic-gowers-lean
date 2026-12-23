import OrdersCapacityRatio

/-! Collapse a large fibre of all other readouts by subtracting
one reference letter. Every resulting label has length at most
two, regardless of the fibre size. -/
noncomputable section
namespace Cyclic.Orders.Joint.Capacity
open Finset Module
open NearFour.ShortGrid (Coeff)
open Menu (cost eval)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I E : Type} [Fintype I] [AddCommGroup E] {d p B H : ℕ}

def edge (i j : I) : I → ℤ := Pi.single i 1 - Pi.single j 1

lemma edge_cost (i j : I) : cost (edge i j) ≤ 2 := by
  have h (i : I) : cost (Pi.single i 1) = 1 := by simp [cost,Pi.single_apply,apply_ite Int.natAbs]
  have hh : cost (edge i j) ≤ cost (Pi.single i 1)+cost (Pi.single j 1) := by
    rw [cost,cost,cost,← sum_add_distrib]
    exact sum_le_sum fun a _ => Int.natAbs_sub_le _ _
  simpa only [h] using hh

lemma edge_read (x : I → E) (i j : I) : eval x (edge i j) = x i - x j := by
  simp [eval,edge,Pi.single_apply,sub_smul,sum_sub_distrib,ite_smul]

variable {J : Type} {m : J → ℕ} {x : I → E} {j : J}
  {L : ∀ j, E →+ (Fin (m j) → ℚ)}

def Available (x : I → E) (L : ∀ j, E →+ (Fin (m j) → ℚ))
    (j : J) (p B : ℕ) (v : Coeff (m j)) :=
  ∃ S : Finset ℚ, p ≤ B*S.card ∧ ∀ t ∈ S, ∃ w : I → ℤ, cost w ≤ 2 ∧
    pure L j (eval x w) ∧ L j (eval x w) = t • liftRow v

theorem subtract [NeZero p] {v : Coeff (m j)}
    (S : Finset ℚ) (hs : p ≤ B * S.card)
    (f : S → I) (hf : ∀ i, L j (x (f i)) = i.val • liftRow v)
    (ho : ∀ i i' k, k ≠ j → L k (x (f i)) = L k (x (f i'))) :
    Available x L j p B v := by
  have hh : S.Nonempty := card_pos.mp (Nat.pos_of_ne_zero
    (fun h => by rw [h,mul_zero] at hs;exact (Nat.pos_of_ne_zero (NeZero.ne p)).not_ge hs))
  let a : S := ⟨hh.choose,hh.choose_spec⟩
  let t := fun q => q-a.val
  refine ⟨S.image t,?_,?_⟩
  · rw [card_image_of_injective _ (show Function.Injective t from fun _ _ he =>
      sub_left_inj.mp he)]
    exact hs
  intro q hq
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hq
  let i : S := ⟨r,hr⟩
  refine ⟨edge (f i) (f a),edge_cost ..,?_,?_⟩
  · intro k hk
    rw [edge_read,map_sub,ho i a k hk,sub_self]
  rw [edge_read,map_sub,hf,hf,← sub_smul]

#print axioms subtract
end Cyclic.Orders.Joint.Capacity
end
