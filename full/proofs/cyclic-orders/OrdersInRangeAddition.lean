import OrdersInRangeWord

/-! Each of the triangle edges comes from a measured grid step. -/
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
theorem addition_matched (h : Tested π B a R τ D P Z F W)
    {x y : X} (hx : S x) (hy : S y) (hs : S (x+y)) :
    pr (fun i => D i ∧ ¬ Gradient.Pass π ((B+1)^5) R (T.val i) x y) ≤ loss₃ C δ τ := by
  let q := fun z : C × C × C => Frame.word (triangle (T.choices x z.1)
    (T.choices y z.2.1) (T.choices (x+y) z.2.2)) coeff₃
  have hq := matched_words h q (fun _ => Frame.small _ _ (triangle_bound h.1))
  have hu := (Cube.union_bound _ _).trans (add_le_add (T.loss _ hx)
    ((Cube.union_bound _ _).trans (add_le_add (T.loss _ hy)
      ((Cube.union_bound _ _).trans (add_le_add (T.loss _ hs) hq)))))
  apply le_trans _ (hu.trans_eq (show δ + (δ + (δ + Counting.size (C × C × C)*τ)) =
    loss₃ C δ τ by unfold loss₃;ring))
  apply Cube.pr_mono
  rintro i ⟨hi,hv⟩
  by_cases h₁ : T.good x i
  swap
  · exact .inl ⟨hi,h₁⟩
  by_cases h₂ : T.good y i
  swap
  · exact .inr (.inl ⟨hi,h₂⟩)
  by_cases h₃ : T.good (x+y) i
  swap
  · exact .inr (.inr (.inl ⟨hi,h₃⟩))
  refine .inr (.inr (.inr ⟨(T.pick i x,T.pick i y,T.pick i (x+y)),?_⟩))
  refine ⟨?_,hi,?_,?_,?_⟩
  · exact triangle_matched (Edge.allowed (T.step _ hx i hi h₁)) (Edge.allowed (T.step _ hy i hi h₂))
      (Edge.allowed (T.step _ hs i hi h₃))
  · exact Frame.available _ _ (triangle_live (T.active _ hx i hi h₁)
      (T.active _ hy i hi h₂) (T.active _ hs i hi h₃))
  · exact triangle_zero (T.step _ hx i hi h₁) (T.step _ hy i hi h₂)
      (by rw [← map_add];exact T.step _ hs i hi h₃)
  intro hk
  let r := triangle (T.choices x (T.pick i x)) (T.choices y (T.pick i y))
    (T.choices (x+y) (T.pick i (x+y)))
  refine hv ⟨Frame.scale r,(Frame.bounds r).1,(Frame.bounds r).2,?_⟩
  change Close π R ((Frame.word r coeff₃).value (F i)) at hk
  unfold r at hk
  rw [triangle_value (T.read _ hx i hi h₁) (T.read _ hy i hi h₂)
    (T.read _ hs i hi h₃)] at hk
  exact hk

#print axioms addition_matched
end Table
end Cyclic.Orders.Joint.Catalogue
end
