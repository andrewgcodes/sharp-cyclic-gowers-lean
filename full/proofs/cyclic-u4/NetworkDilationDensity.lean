import NetworkDilationCarry

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Network.Dilation
open Counting
open Cube (values defects len pr)
set_option autoImplicit false

variable {H G V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup G] [AddCommGroup V]
variable {d k r n m T p e : ℕ} {B : ℚ}

variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
variable {L : ℕ}

theorem dense_rows (P : X → Y → Prop) (hL : 0 < L)
    (h : size X * size Y ≤ (L:ℝ) * num (fun p : X × Y => P p.1 p.2)) :
    ∃ S : Finset X, Fintype.card X ≤ (2*L)*S.card ∧
      ∀ x ∈ S, size Y ≤ (2*(L:ℝ)) * num (P x) := by
  let good := fun x => size Y ≤ 2*(L:ℝ)*num (P x)
  have hy := size_pos Y
  have hl : 0 < (L:ℝ) := Nat.cast_pos.mpr hL
  have hs : ∑ x, num (P x) ≤ size X * (size Y / (2*L)) + num good * size Y := by
    apply sum_upper
    · intro x hx
      apply (le_div_iff₀ (by positivity)).mpr
      rw [mul_comm]
      exact le_of_not_ge hx
    · intro x _
      exact (num_le _).trans (le_add_of_nonneg_left (by positivity))
  rw [num_pairs P] at h
  have hh := h.trans (mul_le_mul_of_nonneg_left hs hl.le)
  have h₁ : size X ≤ 2*(L:ℝ)*num good := by
    field_simp at hh
    linarith
  refine ⟨univ.filter good,?_,fun _ he => (mem_filter.mp he).2⟩
  unfold size num at h₁
  exact_mod_cast h₁

lemma dense_diff (P : H × H → Prop)
    (h : size (H × H) ≤ (L:ℝ) * num P) :
    ∃ S : Finset H, Fintype.card H ≤ L*S.card ∧
      ∀ a ∈ S, ∃ x y, P (x,y) ∧ x-y = a := by
  let s := univ.filter P
  let f := fun t : H × H => t.1 - t.2
  let S := s.image f
  have hi : s.card ≤ (S ×ˢ (univ : Finset H)).card := by
    apply card_le_card_of_injOn (fun t => (f t,t.2))
    · exact fun t ht => mem_product.mpr ⟨mem_image_of_mem f ht,mem_univ _⟩
    · rintro ⟨x,y⟩ _ ⟨u,v⟩ _ e
      obtain ⟨e,rfl⟩ := Prod.mk.inj e
      exact Prod.ext (sub_left_injective e) rfl
  rw [card_product,card_univ] at hi
  have h' : Fintype.card H * Fintype.card H ≤ L * s.card := by
    rw [size_prod] at h
    unfold size num at h
    exact_mod_cast h
  refine ⟨S,?_,?_⟩
  · have he := h'.trans (Nat.mul_le_mul_left L hi)
    rw [← mul_assoc] at he
    exact Nat.le_of_mul_le_mul_right he Fintype.card_pos
  · intro a ha
    obtain ⟨⟨x,y⟩,ht,rfl⟩ := mem_image.mp ha
    exact ⟨x,y,(mem_filter.mp ht).2,rfl⟩

def rect (S : Finset (H × H)) (x y : H × H) :=
  ((x.1,y.1) ∈ S ∧ (x.2,y.1) ∈ S) ∧ ((x.1,y.2) ∈ S ∧ (x.2,y.2) ∈ S)

theorem rectangles (S : Finset (H × H)) (h : Fintype.card (H × H) ≤ L*S.card) :
    size (H × H) * size (H × H) ≤ ((L^4:ℕ):ℝ) *
      num (fun t : (H×H)×H×H => rect S t.1 t.2) := by
  let Q := fun y x => (x,y) ∈ S
  let R := fun x : H × H => fun y => Q y x.1 ∧ Q y x.2
  have h₁ : size H * size H ≤ (L:ℝ) * num (fun z : H × H => Q z.1 z.2) := by
    have he : num (fun z : H × H => Q z.1 z.2) = S.card := by
      have hswap : (univ.filter fun z : H × H => Q z.1 z.2) = S.image Prod.swap := by
        ext ⟨x,y⟩
        simp [Q,Prod.swap]
      have hs : (S.image Prod.swap).card = S.card := card_image_of_injective _ Prod.swap_injective
      rw [num,← hs,← hswap]
      congr 3
    rw [he,← size_prod]
    unfold size
    exact_mod_cast h
  have h₂ : (num (fun z : H × H => Q z.1 z.2))^2 ≤
      size H * num (fun z : (H × H) × H => R z.1 z.2) := by
    apply (collisions Q).trans
    apply mul_le_mul_of_nonneg_left _ (size_nonneg H)
    exact num_inj Prod.swap (fun _ h => h) (fun _ _ _ _ e => Prod.swap_injective e)
  have h₃ := collisions R
  have hN := size_pos H
  have h₄ : size H ^ 3 ≤ (L:ℝ)^2 * num (fun z : (H × H) × H => R z.1 z.2) := by
    have he := (pow_le_pow_left₀ (by positivity) h₁ 2)
    rw [mul_pow (L:ℝ)] at he
    have ht := he.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
    apply le_of_mul_le_mul_left _ hN
    linarith
  have h₅ := pow_le_pow_left₀ (by positivity) h₄ 2
  rw [mul_pow ((L:ℝ)^2),← pow_mul (L:ℝ)] at h₅
  have he := h₅.trans (mul_le_mul_of_nonneg_left h₃ (by positivity))
  rw [size_prod,show 2*2 = (4:ℕ) by decide] at he
  change _ ≤ _ * num (fun z : (H×H)×H×H => R z.1 z.2.1 ∧ R z.1 z.2.2)
  rw [size_prod,Nat.cast_pow]
  apply le_of_mul_le_mul_left _ (mul_pos hN hN)
  linarith

omit [AddCommGroup V] in
theorem color (R : H → H → V) (hr : ∀ x, cnt (R x) ≤ L) :
    ∃ S : Finset (H×H), Fintype.card (H×H) ≤ (L*L)*S.card ∧
      (∀ x y y', (x,y) ∈ S → (x,y') ∈ S → R x y = R x y') ∧
      (∀ y x x', (x,y) ∈ S → (x',y) ∈ S → R y x = R y x') := by
  have he (x : H) : Nonempty (↥(values (R x)) ↪ Fin L) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe,Fintype.card_fin]; exact hr x)
  let g x := Classical.choice (he x)
  let f x y := g x ⟨R x y,Cube.value_mem (R x) y⟩
  let c := fun z : H × H => (f z.1 z.2,f z.2 z.1)
  have hc : cnt c ≤ L*L := (card_le_univ _).trans_eq (by rw [Fintype.card_prod,Fintype.card_fin])
  obtain ⟨S,_,hs,_,ht⟩ := large_atom _ hc
  refine ⟨S,hs,?_,?_⟩
  · intro x y y' h h'
    exact congrArg Subtype.val ((g x).injective (congrArg Prod.fst ((ht _ h).trans (ht _ h').symm)))
  · intro y x x' h h'
    exact congrArg Subtype.val ((g y).injective (congrArg Prod.snd ((ht _ h).trans (ht _ h').symm)))

#print axioms dense_rows
#print axioms rectangles
#print axioms color

end Cyclic.Network.Dilation
end
