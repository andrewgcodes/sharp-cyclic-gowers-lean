import OrdersPromoteNearFourGrid

/-! A common translation of the spectral samples cancels when
testing the selected pairs. No bound on the translation is needed. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Metric
open Module Finset
open Sharp (eps)
open scoped Classical
set_option autoImplicit false

theorem grid_control_centered :
    ∀ {n d J : ℕ}, 2 ≤ n → ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] (b : OrthonormalBasis (Fin d) ℝ E) (σ : ℝ), 0 < σ →
      ∀ (θ : Grid n d → E), (∀ a, ‖θ a - σ • synth b a‖ ≤ σ / (8*((d:ℝ)+1))) →
      ∀ (S : Grid n d → Prop), eps J ≤ Cube.pr S → ∀ u : E,
        ∃ W : Submodule ℝ E, finrank ℝ W * n ≤ J ∧
          ∀ (x : E) (R : ℝ), 0 ≤ R → (∀ a, S a → |inner ℝ (θ a - u) x| ≤ R) →
            ∃ w ∈ W, ‖x-w‖ ≤ 8*((d:ℝ)+1)*R/σ := by
  intro n d J _ E _ _ _ b σ hσ θ ht S hS u
  obtain ⟨T,hT,⟨P⟩⟩ := Grid.probes hS
  refine ⟨(Grid.rows P θ).ker,by rw [Grid.rank b P hσ ht];exact hT,?_⟩
  intro x R hR hx
  obtain ⟨v,hv⟩ := Grid.onto b P hσ ht (Grid.rows P θ x)
  change Grid.rows P θ (Grid.synthOn b T v) = Grid.rows P θ x at hv
  refine ⟨x - Grid.synthOn b T v,?_,?_⟩
  · rw [LinearMap.mem_ker,map_sub,hv,sub_self]
  rw [sub_sub_cancel]
  have h (i : T) : |Grid.rows P θ (Grid.synthOn b T v) i| ≤ 2*R := by
    rw [hv,Grid.rows_apply,← sub_sub_sub_cancel_right (θ (P.a i)) (θ (P.b i)) u,
      inner_sub_left,two_mul]
    exact (abs_sub _ _).trans (add_le_add (hx _ (P.left i)) (hx _ (P.right i)))
  exact (Grid.estimate b P hσ ht v (by positivity) h).trans_eq (by ring)

#check grid_control_centered
#print axioms grid_control_centered
end Cyclic.Orders.NearFour.Metric
end
