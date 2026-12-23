import OrdersTestChain

/-! Uniform approximation using binary perturbations of the
padding and one last character on the completed witness list. -/
noncomputable section
namespace Cyclic.Orders.Joint.Test
open Finset
open Sharp (Grid Z phase)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {m n M J : ℕ} {I X W : Type} [Fintype X] [Fintype W]
open Cube (pr)
variable [Nonempty W] [NeZero n]
    {δ : ℝ} (A : I → Z m) (f : I → ℂ) (z : W → I)

theorem uniform (o : I) (hf : ∀ i, ‖f i‖ = 1) (hz : Function.Injective (A ∘ z))
    (hδ : 0 ≤ δ) (hn : J+1 < n)
    (h : ∀ a : Fin n → I, ∃ v : Signal m, (∀ j, v.err (A (a j)) (f (a j)) ≤ δ) ∧
      Accurate A f z v n δ)
    (hg : ∀ a : Fin n → I,
      (univ.image (encoded (A ∘ z) (A ∘ a))).card ≤ 2^J*Fintype.card W) :
    ∃ v : Signal m, ∀ i, v.err (A i) (f i) ≤ (2+n)*(2*δ)+δ := by
  by_contra! h'
  obtain ⟨a,v,hv⟩ := chain A f z o h h' n le_rfl
  let b := fun i : Fin n => a i.val
  obtain ⟨u,hu,hu'⟩ := h b
  obtain ⟨S,hS,hp⟩ := kept
    (fun (i : Fin n) w => δ < (v i.val).err (A (z w)) (f (z w)))
    (fun w => δ < u.err (A (z w)) (f (z w)))
    (fun i => (hv i.val i.isLt).1) hu'
  refine hn.not_ge (obstruction hz (by positivity : 0 ≤ 2*δ)
    (fun i => (v i.val).ratio u) S hS ?_ ?_ ?_ (hg b))
  · intro i w hw
    have hk := hp i w hw
    exact Signal.close _ _ _ (hf _) (le_of_not_gt hk.1) (le_of_not_gt hk.2)
  · intro i j hj
    exact Signal.close _ _ _ (hf _) ((hv i.val i.isLt).2.1 j hj) (hu j)
  intro i
  exact Signal.far _ _ _ (hf _) (hv i.val i.isLt).2.2 (hu i)

#print axioms uniform
end Cyclic.Orders.Joint.Test
end
