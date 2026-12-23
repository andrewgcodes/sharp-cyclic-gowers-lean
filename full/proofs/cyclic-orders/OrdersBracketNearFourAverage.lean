import OrdersBracketNearFourDiameter

/-! Pick a dense single class, then count translates of any finite
list of displacements. Repetitions on the list are allowed. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset
open Sharp (eps)
open scoped Classical
set_option autoImplicit false
variable {p r n A B : ℕ}

namespace ShortGrid

variable {G I : Type} [AddCommGroup G] [Fintype G] {E : Finset G}

lemma pr_card (h : eps n ≤ Cube.pr (· ∈ E)) :
    Fintype.card G ≤ 2^n * E.card := by
  have hE : Counting.num (fun x => x ∈ E) = E.card := by
    unfold Counting.num
    congr 2
    ext
    simp
  rw [eps,Cube.pr_num,Counting.size,hE,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm] at h
  exact_mod_cast h

lemma single_tag (h : Fintype.card G ≤ A * E.card) (tag : G → I)
    (ht : (Cube.values tag).card ≤ B) :
    ∃ S : Finset G, S ⊆ E ∧ Fintype.card G ≤ (A*B) * S.card ∧
      ∀ x ∈ S, ∀ y ∈ S, tag x = tag y := by
  let S := fun i => E.filter (fun x => tag x = i)
  have hm (x : G) : tag x ∈ Cube.values tag := mem_image_of_mem tag (mem_univ _)
  obtain ⟨i,_,hi⟩ := exists_max_image (Cube.values tag) (fun i => (S i).card)
    ⟨tag 0,hm _⟩
  have ha : E.card = ∑ j ∈ Cube.values tag, (S j).card := by
    unfold S
    erw [sum_card_fiberwise_eq_card_filter E (Cube.values tag) tag,filter_true_of_mem (fun x _ => hm x)]
  refine ⟨S i,filter_subset _ _,?_,fun _ hx _ hy =>
    (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm⟩
  apply h.trans
  rw [ha,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  exact (sum_le_sum hi).trans (by
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ ht)

theorem dense_translate {ι : Type} [Fintype ι]
    (h : Fintype.card G ≤ B * E.card) (f : ι → G) :
    ∃ x : G, ∃ S : Finset ι, Fintype.card ι ≤ B * S.card ∧ ∀ i ∈ S, x + f i ∈ E := by
  let S := fun x => univ.filter fun i => x + f i ∈ E
  have he (i : ι) : (∑ x : G, if x + f i ∈ E then 1 else 0) = E.card := by
    erw [Fintype.sum_equiv (Equiv.addRight (f i)) (fun x => if x+f i ∈ E then 1 else (0:ℕ)) (fun x => if x ∈ E then 1 else 0)
      (fun _ => rfl),← card_filter]
    congr 1
    ext
    simp
  have hsum : (∑ x : G, (S x).card) = Fintype.card ι * E.card := by
    simp only [S,card_filter]
    rw [sum_comm]
    simp only [he,sum_const,card_univ,smul_eq_mul]
  have hs : (∑ _x : G, Fintype.card ι) ≤ ∑ x : G, B * (S x).card := by
    rw [sum_const,card_univ,smul_eq_mul,← mul_sum,hsum,Nat.mul_left_comm B,
      Nat.mul_comm (Fintype.card G)]
    exact Nat.mul_le_mul_left _ h
  obtain ⟨x,_,hx⟩ := exists_le_of_sum_le univ_nonempty hs
  exact ⟨x,S x,hx,fun _ hi => (mem_filter.mp hi).2⟩

theorem two_hits (h : Fintype.card G ≤ B * E.card) (f : Fin (B+1) → G) :
    ∃ (x : G) (i j : Fin (B+1)), i < j ∧ x + f i ∈ E ∧ x + f j ∈ E := by
  obtain ⟨x,S,hS,hx⟩ := dense_translate h f
  rw [Fintype.card_fin] at hS
  have hs : 1 < S.card := by
    by_contra! hk
    have := Nat.mul_le_mul_left B hk
    omega
  obtain ⟨i,hi,j,hj,hne⟩ := one_lt_card.mp hs
  rcases lt_or_gt_of_ne hne with he|he
  · exact ⟨x,i,j,he,hx _ hi,hx _ hj⟩
  exact ⟨x,j,i,he,hx _ hj,hx _ hi⟩

#print axioms single_tag
#print axioms two_hits
end ShortGrid
end Cyclic.Orders.NearFour
end
