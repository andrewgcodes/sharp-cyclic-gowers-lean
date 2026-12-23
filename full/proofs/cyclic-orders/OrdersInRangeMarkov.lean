import OrdersInRangeTransfer

/-! Average the matched triangle failures over the two direction laws. -/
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

variable {U : Type} [Fintype U] [Nonempty U]

namespace Table
variable (T : Table B C δ D P Z F S W)
variable {Y : Type} [Fintype Y] [Nonempty Y]

omit [Nonempty C] in
theorem marginal_matched (h : Tested π B a R τ D P Z F W) (u : U → X) (v : Y → X)
    (hu : ∀ i, S (u i)) (hv : ∀ j, S (v j)) (huv : ∀ i j, S (u i+v j))
    (r : ℝ) (hr : 0 < r) :
    pr (fun i => D i ∧ ¬ pr (fun z : U × Y =>
      ¬ Gradient.Pass π ((B+1)^5) R (T.val i) (u z.1) (v z.2)) ≤ 1/r) ≤
      r * loss₃ C δ τ :=
  exclude D (fun i (z : U × Y) =>
    ¬ Gradient.Pass π ((B+1)^5) R (T.val i) (u z.1) (v z.2))
    (fun z => T.addition_matched h (hu z.1) (hv z.2) (huv _ _)) r hr

omit [Nonempty C] in
theorem joint_matched (h : Tested π B a R τ D P Z F W) (u : U → X) (v : Y → X)
    (hu : ∀ i, S (u i)) (hv : ∀ j, S (v j))
    (hvv : ∀ i j, S (v i+v j)) (huv : ∀ i j, S (u i+v j)) :
    pr (fun i => D i ∧ ¬ Gradient.Tests π ((B+1)^5) R (T.val i) v u) ≤
      2100 * loss₃ C δ τ := by
  have h₁ := T.marginal_matched h v v hv hv hvv 100 (by norm_num)
  have h₂ := T.marginal_matched h u v hu hv huv 2000 (by norm_num)
  refine le_trans (Cube.pr_mono ?_) ((Cube.union_bound _ _).trans
    ((add_le_add h₁ h₂).trans_eq (by ring)))
  rintro i ⟨hi,he⟩
  by_contra hh
  exact he ⟨Classical.byContradiction fun h' => hh (.inl ⟨hi,h'⟩),Classical.byContradiction fun h' => hh (.inr ⟨hi,h'⟩)⟩

#print axioms joint_matched
end Table
end Cyclic.Orders.Joint.Catalogue
end
