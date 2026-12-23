import OrdersChartGlobal

/-! Restrict the per-word law to a smaller support and cut
low-degree rows without a loss depending on the row type. -/
noncomputable section
namespace Cyclic.Orders.Joint.Catalogue
open Finset
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p : ℕ} {I X : Type} [Fintype I] [Nonempty I] [Fintype X] [Nonempty X]
    {V E G : Type} [AddCommGroup V] [NormedAddCommGroup E] [AddCommGroup G]
    {π : E →+ G} {R τ α : ℝ} {B a : ℕ}
    {P Q : I → ZMod p → Prop} {F : I → ZMod p → G}
    {Z : ZMod p → V} {D : I → Prop}

theorem Lawful.restrict (h : Lawful π B a R τ D P Z F)
    (he : ∀ i x, Q i x → P i x) : Lawful π B a R τ D Q Z F := by
  refine ⟨h.1,fun q hs => le_trans (Cube.pr_mono ?_) (h.2 q hs)⟩
  exact fun i hi => ⟨hi.1,fun j => he _ _ (hi.2.1 j),hi.2.2⟩

theorem prune (P : I → X → Prop) (δ : ℝ) (hd : 0 ≤ δ) :
    pr (fun z : X × I => P z.2 z.1) - δ ≤
    pr (fun z : X × I => δ ≤ pr (P z.2) ∧ P z.2 z.1) := by
  rw [Cube.pr_pair_rev (fun x i => P i x),Cube.pr_pair_rev
    (fun x i => δ ≤ pr (P i) ∧ P i x)]
  apply sub_le_iff_le_add.mpr
  conv_rhs => rhs; rw [← (Law.unif I).avg_const δ]
  rw [← Law.avg_add]
  apply Law.avg_mono
  intro i _
  by_cases h : δ ≤ pr (P i)
  · apply le_add_of_le_of_nonneg _ hd
    exact Cube.pr_mono fun x hx => ⟨h,hx⟩
  exact (lt_of_not_ge h).le.trans (le_add_of_nonneg_left (Cube.pr_range _).1)

#print axioms prune
end Cyclic.Orders.Joint.Catalogue
end
