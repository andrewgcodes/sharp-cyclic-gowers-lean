import OrdersComparisonRead

/-! A violation in a good triple must correspond to a member
of the finite list of defects with small detection probability. -/
noncomputable section
namespace Cyclic.Orders.Joint.Comparison
open Finset
open Cube (pr)
open Rectify (Admissible Long Within)
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I C X V G E W : Type} [Fintype I] [Nonempty I] [Fintype C] [Nonempty C]
  [AddCommGroup X] [AddCommGroup G] [AddCommGroup V]
  [NormedAddCommGroup E] [NormedAddCommGroup W] {π : E →+ V} {β : W →+ G}
  {S : X → Prop} {D : I → Prop} {R L δ τ : ℝ} {M N : ℕ}
  {v : I → G →+ V} {A : I → X →+ V}

lemma fail_mass {S : AddSubgroup G} (h : Detects π β M N R L τ D v S) (ht : 0 ≤ τ) (g : G) (hg : g ∈ S) :
    pr (fun i => (D i ∧ Admissible π M R (v i g)) ∧ ¬ Admissible β N L g) ≤ τ := by
  by_cases he : τ ≤ pr (fun i => D i ∧ Admissible π M R (v i g))
  · apply le_trans _ ht
    simp only [h g hg he,not_true_eq_false,and_false]
    simp [pr,Law.probability]
  exact (Cube.pr_mono fun i hi => hi.1).trans (lt_of_not_ge he).le

namespace Reading
variable (T : Reading π M R δ C D S v A)

omit [Nonempty C] in
theorem addition (h : Detects π β (Gradient.three M) N (Gradient.triple M R) L τ D v T.group)
    (ht : 0 ≤ τ) {x y : X} (hx : S x) (hy : S y) (hs : S (x+y)) :
    pr (fun i => D i ∧ ¬ Gradient.Pass β N L (T.val i) x y) ≤ Catalogue.loss₃ C δ τ := by
  let q := fun z : C × C × C => T.list x z.1 + T.list y z.2.1 - T.list (x+y) z.2.2
  let P := fun z i => (D i ∧ Admissible π (Gradient.three M) (Gradient.triple M R) (v i (q z))) ∧
    ¬ Admissible β N L (q z)
  have hq := Cube.pr_union_bound (P:=P) (fun z => fail_mass h ht (q z) (T.group.sub_mem
    (T.group.add_mem (T.member _ _) (T.member _ _)) (T.member _ _)))
  have hu := (Cube.union_bound _ _).trans (add_le_add (T.bound _ hx)
    ((Cube.union_bound _ _).trans (add_le_add (T.bound _ hy)
      ((Cube.union_bound _ _).trans (add_le_add (T.bound _ hs) hq)))))
  apply le_trans _ (hu.trans_eq (show δ + (δ + (δ + Counting.size (C × C × C)*τ)) =
    Catalogue.loss₃ C δ τ by unfold Catalogue.loss₃;ring))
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
  exact .inr (.inr (.inr ⟨(T.pick i x,T.pick i y,T.pick i (x+y)),
    ⟨hi,T.pass hx hy hs i hi h₁ h₂ h₃⟩,hv⟩))

#print axioms addition
end Reading
end Cyclic.Orders.Joint.Comparison
end
