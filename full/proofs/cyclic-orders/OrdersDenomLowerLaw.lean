import OrdersDenomLowerOrder
import CoordResolutionGroup

/-! A coefficient at β receives a contribution from a larger monomial α
with exactly as many time factors as the difference in their degrees.
This supplies the rational cross bounds in every order. -/

noncomputable section
namespace Cyclic.Orders.Nil.Lower
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {m r : ℕ}

lemma weight_time (j : Fin (m*r)) : weight m r (key (.time j : Slot m r)) = 1 :=
  weight_key _

lemma weight_coeff (α : Label m r) :
    weight m r (key (.coeff α)) = m+1-(support α).card := weight_key _

lemma times {β α : Label m r} {n : ℕ} {f : Vec (dim m r) → Vec (dim m r) → ℝ}
    (hf : Cross (weight m r) n f) (S : Finset (Fin m)) (hS : S ⊆ support α \ support β) :
    Cross (weight m r) (n+S.card) (fun x y =>
      f x y * ∏ i ∈ S, factor (time m r y) i (β i) (α i)) := by
  induction S using Finset.induction_on with
  | empty => simpa using hf
  | @insert i S hi ih =>
    obtain ⟨j,hj⟩ := factor_deleted (hS (mem_insert_self _ _))
    have h := (ih (fun k hk => hS (mem_insert_of_mem hk))).right
      (key (.time (idx i j) : Slot m r))
    rw [weight_time,show 1+(n+S.card)=n+(S.card+1) by omega] at h
    rw [card_insert_of_notMem hi]
    convert h using 1
    funext x y
    rw [prod_insert hi,hj,mul_left_comm]
    rfl

lemma contribution (β α : Label m r) (hne : α ≠ β) :
    Cross (weight m r) (weight m r (key (.coeff β))) (fun x y =>
      x (key (.coeff α)) * entry (time m r y) β α) := by
  by_cases h : Subface β α
  · have hne' : (support α \ support β).Nonempty := sdiff_nonempty.mpr (h.strict hne).2
    obtain ⟨i,hi⟩ := hne'
    obtain ⟨j,hj⟩ := factor_deleted hi
    let S := support α \ support β
    have hbase := Cyclic.Coord.Cross.pair (w := weight m r)
      (key (.coeff α)) (key (.time (idx i j) : Slot m r))
    have ht := times (β := β) (α := α) hbase (S.erase i) (erase_subset _ _)
    have he : weight m r (key (.coeff α)) + weight m r (key (.time (idx i j) : Slot m r)) +
        (S.erase i).card = weight m r (key (.coeff β)) := by
      have hd : S.card + (support β).card = (support α).card := card_sdiff_add_card_eq_card h.subset
      have := support_le α
      have := support_le β
      have := card_pos.mpr (show S.Nonempty from ⟨i,hi⟩)
      rw [card_erase_of_mem (show i ∈ S from hi),weight_time,weight_coeff,weight_coeff]
      omega
    rw [he] at ht
    convert ht using 1
    funext x y
    rw [entry_prod h,← mul_prod_erase S _ hi,hj,← mul_assoc]
    rfl
  simp only [entry_off h,mul_zero]
  exact .zero

def join (x y : Vec (dim m r)) := pack (op (read m r x) (read m r y))

theorem join_coeff (x y : Vec (dim m r)) (β : Label m r) :
    join x y (key (.coeff β)) - (x (key (.coeff β)) + y (key (.coeff β))) =
      ∑ α ∈ univ.erase β, x (key (.coeff α)) * entry (time m r y) β α := by
  rw [join,pack_key]
  change ((∑ α, x (key (.coeff α)) * entry (time m r y) β α) + y (key (.coeff β))) - _ = _
  rw [← add_sum_erase _ _ (mem_univ β),entry_same,mul_one]
  abel

theorem law (i : Fin (dim m r)) :
    Cross (weight m r) (weight m r i) (fun x y => join x y i - (x i + y i)) := by
  revert i
  refine keys ?_
  intro s
  cases s with
  | time j =>
    have he (x y : Vec (dim m r)) : join x y (key (.time j : Slot m r)) =
        x (key (.time j : Slot m r)) + y (key (.time j : Slot m r)) := by
      rw [join,pack_key]; rfl
    simp only [he,sub_self]
    exact .zero
  | coeff β =>
    simp_rw [join_coeff]
    suffices ∀ S : Finset (Label m r), β ∉ S →
        Cross (weight m r) (weight m r (key (.coeff β))) (fun x y =>
          ∑ α ∈ S, x (key (.coeff α)) * entry (time m r y) β α) from
      this _ (notMem_erase _ _)
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp only [sum_empty]; exact .zero
    | @insert α S hi ih =>
      intro he
      rw [mem_insert,not_or] at he
      simp only [sum_insert hi]
      exact (contribution β α (Ne.symm he.1)).add (ih he.2)

#print axioms contribution
#print axioms law
end Cyclic.Orders.Nil.Lower
end
