import OrdersInRangeAddition

/-! Test the specified endpoint pair together with four measured grid steps. -/
noncomputable section
namespace Cyclic.Orders.Joint.Catalogue
open Finset
open Cube (pr)
open Response (Pairs)
open Rectify (Admissible)
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p B J : ℕ} {V : Type} [AddCommGroup V]
variable {I X G E C : Type} [Fintype I] [Nonempty I] [Fintype C] [Nonempty C]
    [AddCommGroup X] [AddCommGroup G] [NormedAddCommGroup E]
    {π : E →+ G} {R δ τ : ℝ} {a : ℕ}
    {D : I → Prop} {P : I → ZMod p → Prop} {Z : ZMod p → V}
    {F : I → ZMod p → G} {W : X →+ V} {S : X → Prop}

namespace Table
variable (T : Table B C δ D P Z F S W)

omit [Nonempty C] in
theorem transfer_matched (h : Tested π B a R τ D P Z F W)
    {t u : ZMod p} {k l : X} (he : Z t-Z u = W (a • k+l))
    {x y : X} (h₁ : S (k+x)) (h₂ : S x) (h₃ : S (l+y)) (h₄ : S y) :
    pr (fun i => (D i ∧ P i t ∧ P i u) ∧ ¬ Gradient.Join π ((B+1)^5) R
      (T.val i) a k l (F i t-F i u) x y) ≤ loss₅ C δ τ := by
  let q := fun z : C × C × C × C => Frame.word (steps t u (T.choices (k+x) z.1)
    (T.choices x z.2.1) (T.choices (l+y) z.2.2.1) (T.choices y z.2.2.2)) (coeff₅ a)
  have hq := matched_words h q (fun _ => Frame.small _ _ (steps_bound h.1))
  have hu := (Cube.union_bound _ _).trans (add_le_add (T.loss _ h₁)
    ((Cube.union_bound _ _).trans (add_le_add (T.loss _ h₂)
      ((Cube.union_bound _ _).trans (add_le_add (T.loss _ h₃)
        ((Cube.union_bound _ _).trans (add_le_add (T.loss _ h₄) hq)))))))
  apply le_trans _ (hu.trans_eq (show δ + (δ + (δ + (δ + Counting.size (C × C × C × C)*τ))) =
    loss₅ C δ τ by unfold loss₅;ring))
  apply Cube.pr_mono
  rintro i ⟨⟨hi,ht,hu'⟩,hv⟩
  by_cases e₁ : T.good (k+x) i
  swap
  · exact .inl ⟨hi,e₁⟩
  by_cases e₂ : T.good x i
  swap
  · exact .inr (.inl ⟨hi,e₂⟩)
  by_cases e₃ : T.good (l+y) i
  swap
  · exact .inr (.inr (.inl ⟨hi,e₃⟩))
  by_cases e₄ : T.good y i
  swap
  · exact .inr (.inr (.inr (.inl ⟨hi,e₄⟩)))
  refine .inr (.inr (.inr (.inr ⟨(T.pick i (k+x),T.pick i x,T.pick i (l+y),T.pick i y),
    ?_⟩)))
  refine ⟨?_,hi,?_,?_,?_⟩
  · exact steps_matched he (Edge.allowed (T.step _ h₁ i hi e₁)) (Edge.allowed (T.step _ h₂ i hi e₂))
      (Edge.allowed (T.step _ h₃ i hi e₃)) (Edge.allowed (T.step _ h₄ i hi e₄))
  · exact Frame.available _ _ (steps_live ht hu' (T.active _ h₁ i hi e₁)
      (T.active _ h₂ i hi e₂) (T.active _ h₃ i hi e₃) (T.active _ h₄ i hi e₄))
  · exact steps_zero W he (T.step _ h₁ i hi e₁) (T.step _ h₂ i hi e₂)
      (T.step _ h₃ i hi e₃) (T.step _ h₄ i hi e₄)
  intro hk
  let r := steps t u (T.choices (k+x) (T.pick i (k+x))) (T.choices x (T.pick i x))
    (T.choices (l+y) (T.pick i (l+y))) (T.choices y (T.pick i y))
  refine hv ⟨Frame.scale r,(Frame.bounds r).1,(Frame.bounds r).2,?_⟩
  have H := steps_value a t u (T.read _ h₁ i hi e₁) (T.read _ h₂ i hi e₂)
    (T.read _ h₃ i hi e₃) (T.read _ h₄ i hi e₄)
  change Close π R ((Frame.word r (coeff₅ a)).value (F i)) at hk
  unfold r at hk
  rw [H] at hk
  exact hk

#print axioms transfer_matched
end Table
end Cyclic.Orders.Joint.Catalogue
end
