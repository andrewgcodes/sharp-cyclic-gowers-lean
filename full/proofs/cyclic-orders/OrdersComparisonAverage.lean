import OrdersComparisonMatch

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
variable {U : Type} [Fintype U] [Nonempty U]

namespace Reading
variable (T : Reading π M R δ C D S v A)
variable {Y : Type} [Fintype Y] [Nonempty Y]

omit [Nonempty C] in
theorem marginal (h : Detects π β (Gradient.three M) N (Gradient.triple M R) L τ D v T.group) (ht : 0 ≤ τ) (u : U → X) (w : Y → X)
    (hu : ∀ i, S (u i)) (hv : ∀ j, S (w j)) (huv : ∀ i j, S (u i+w j))
    (r : ℝ) (hr : 0 < r) :
    pr (fun i => D i ∧ ¬ pr (fun z : U × Y =>
      ¬ Gradient.Pass β N L (T.val i) (u z.1) (w z.2)) ≤ 1/r) ≤
      r * Catalogue.loss₃ C δ τ :=
  Catalogue.exclude D (fun i (z : U × Y) =>
    ¬ Gradient.Pass β N L (T.val i) (u z.1) (w z.2))
    (fun z => T.addition h ht (hu z.1) (hv z.2) (huv _ _)) r hr

omit [Nonempty C] in
theorem joint (h : Detects π β (Gradient.three M) N (Gradient.triple M R) L τ D v T.group) (ht : 0 ≤ τ) (u : U → X) (w : Y → X)
    (hu : ∀ i, S (u i)) (hv : ∀ j, S (w j))
    (hvv : ∀ i j, S (w i+w j)) (huv : ∀ i j, S (u i+w j)) :
    pr (fun i => D i ∧ ¬ Gradient.Tests β N L (T.val i) w u) ≤
      2100 * Catalogue.loss₃ C δ τ := by
  have h₁ := T.marginal h ht w w hv hv hvv 100 (by norm_num)
  have h₂ := T.marginal h ht u w hu hv huv 2000 (by norm_num)
  refine le_trans (Cube.pr_mono ?_) ((Cube.union_bound _ _).trans
    ((add_le_add h₁ h₂).trans_eq (by ring)))
  rintro i ⟨hi,he⟩
  by_contra hh
  exact he ⟨Classical.byContradiction fun h' => hh (.inl ⟨hi,h'⟩),Classical.byContradiction fun h' => hh (.inr ⟨hi,h'⟩)⟩

#print axioms joint
end Reading
end Cyclic.Orders.Joint.Comparison
end
