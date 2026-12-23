import OrdersCatalogueTransfer

/-! Interchange the row and direction averages. Test failures
are bounded separately at each fixed pair of actual endpoints. -/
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

theorem exclude (D : I → Prop) (e : I → U → Prop)
    (h : ∀ z, pr (fun i => D i ∧ e i z) ≤ δ)
    (r : ℝ) (hr : 0 < r) :
    pr (fun i => D i ∧ ¬ pr (e i) ≤ 1/r) ≤ r*δ := by
  let A := fun i => D i ∧ ¬ pr (e i) ≤ 1/r
  have hh : pr A * (1/r) ≤ pr (fun z : I × U => D z.1 ∧ e z.1 z.2) := by
    apply Cube.pr_partial A (fun i u => D i ∧ e i u)
    intro i hi
    exact (lt_of_not_ge hi.2).le.trans (Cube.pr_mono (fun _ he => ⟨hi.1,he⟩))
  rw [Cube.pr_pair_rev (fun i u => D i ∧ e i u)] at hh
  have hn := hh.trans (Law.avg_of_le _ (fun j _ => h j))
  rwa [← div_eq_mul_one_div,div_le_iff₀ hr,mul_comm δ] at hn

namespace Table
variable (T : Table B C δ D P Z F S W)
variable {Y : Type} [Fintype Y] [Nonempty Y]

omit [Nonempty C] in
theorem marginal (h : Lawful π B a R τ D P Z F) (u : U → X) (v : Y → X)
    (hu : ∀ i, S (u i)) (hv : ∀ j, S (v j)) (huv : ∀ i j, S (u i+v j))
    (r : ℝ) (hr : 0 < r) :
    pr (fun i => D i ∧ ¬ pr (fun z : U × Y =>
      ¬ Gradient.Pass π ((B+1)^5) R (T.val i) (u z.1) (v z.2)) ≤ 1/r) ≤
      r * loss₃ C δ τ :=
  exclude D (fun i (z : U × Y) =>
    ¬ Gradient.Pass π ((B+1)^5) R (T.val i) (u z.1) (v z.2))
    (fun z => T.addition h (hu z.1) (hv z.2) (huv _ _)) r hr

omit [Nonempty C] in
theorem joint (h : Lawful π B a R τ D P Z F) (u : U → X) (v : Y → X)
    (hu : ∀ i, S (u i)) (hv : ∀ j, S (v j))
    (hvv : ∀ i j, S (v i+v j)) (huv : ∀ i j, S (u i+v j)) :
    pr (fun i => D i ∧ ¬ Gradient.Tests π ((B+1)^5) R (T.val i) v u) ≤
      2100 * loss₃ C δ τ := by
  have h₁ := T.marginal h v v hv hv hvv 100 (by norm_num)
  have h₂ := T.marginal h u v hu hv huv 2000 (by norm_num)
  refine le_trans (Cube.pr_mono ?_) ((Cube.union_bound _ _).trans
    ((add_le_add h₁ h₂).trans_eq (by ring)))
  rintro i ⟨hi,he⟩
  by_contra hh
  exact he ⟨Classical.byContradiction fun h' => hh (.inl ⟨hi,h'⟩),Classical.byContradiction fun h' => hh (.inr ⟨hi,h'⟩)⟩

#print axioms joint
end Table
end Cyclic.Orders.Joint.Catalogue
end
