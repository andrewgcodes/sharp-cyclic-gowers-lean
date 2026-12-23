import OrdersTestSeparate

/-! Binary perturbations already exceed the growth budget.
No frequency rescaling is needed. -/
noncomputable section
namespace Cyclic.Orders.Joint.Test
open Finset
open Sharp (Grid Z phase)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {m n M J : ℕ} {I X W : Type} [Fintype X] [Fintype W]
variable {δ : ℝ} {z : W → Z m} {a : Fin n → Z m}

omit [Fintype W] in
theorem inject (hz : Function.Injective z) (hδ : 0 ≤ δ)
    (χ : Fin n → Signal m)
    (hb : ∀ i t, (χ i).length (z t) ≤ δ)
    (hp : ∀ i j, j < i → (χ i).length (a j) ≤ δ)
    (hd : ∀ i, (2+n)*δ < (χ i).length (a i)) :
    Function.Injective (encoded z a) := by
  intro x y e
  have he : x.2 = y.2 := by
    by_contra h
    obtain ⟨i,hi,hl⟩ := last_difference _ _ h
    exact (hd i).not_ge (witness (χ i) hδ x y i e hi hl (hb _ _) (hb _ _) (hp i))
  unfold encoded at e
  rw [he,add_left_inj] at e
  exact Prod.ext (hz e) he

theorem obstruction [Nonempty W] (hz : Function.Injective z) (hδ : 0 ≤ δ)
    (χ : Fin n → Signal m) (S : Finset W) (hs : Fintype.card W ≤ 2*S.card)
    (hb : ∀ i t, t ∈ S → (χ i).length (z t) ≤ δ)
    (hp : ∀ i j, j < i → (χ i).length (a j) ≤ δ)
    (hd : ∀ i, (2+n)*δ < (χ i).length (a i))
    (hg : (univ.image (encoded z a)).card ≤ 2^J * Fintype.card W) :
    n ≤ J+1 := by
  let z' := fun t : S => z t
  have hi := inject (show Function.Injective z' from
    fun _ _ h => Subtype.ext (hz h)) hδ χ (fun i t => hb i _ t.property) hp hd
  have hu : univ.image (encoded z' a) ⊆ univ.image (encoded z a) := by
    intro v hv
    obtain ⟨p,_,rfl⟩ := mem_image.mp hv
    exact mem_image_of_mem _ (mem_univ (p.1.val,p.2))
  have hh := (card_le_card hu).trans (hg.trans (Nat.mul_le_mul_left _ hs))
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_coe,Fintype.card_bool,Fintype.card_fin,mul_comm S.card,← mul_assoc,
    ← pow_succ] at hh
  have hs' := Fintype.card_pos (α:=W)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_mul_le_mul_right hh (by omega))

#print axioms obstruction
end Cyclic.Orders.Joint.Test
end
