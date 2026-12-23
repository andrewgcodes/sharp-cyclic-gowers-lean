import OrdersControlTwistRow


/-! Rank extraction in the original group variables, with no reference
to any auxiliary choice of phase or matrix in the hypothesis. -/
noncomputable section
namespace Cyclic.Orders.Nil
open Sharp (Torus Z Ext haar eps)
open Sharp.Vertical Module MeasureTheory
open scoped ComplexConjugate
set_option autoImplicit false

theorem slice_rank_lifted (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n d r m : ℕ} {G : Model d} {U N : Submodule ℚ (VecQ d)},
      2 ≤ n → ∀ (A : Frame G N r) (χ : Z r) (u : Columns G U m), G.CommInto U U N →
      ∀ F : G.Readout, (∀ z, ‖F z‖ ≤ 1) → ∀ q : Vec d,
      eps n ≤ (∫ a, ‖Toral.avg (haar m) k (fun x =>
        A.mode F χ (G.project (G.mul q (G.mul (G.exp (extendQ u.φ (Ext.rep a)))
          (G.exp (extendQ u.φ (Ext.rep x)))))) *
        conj (A.mode F χ (G.project (G.mul q (G.exp (extendQ u.φ (Ext.rep x)))))))‖ ∂haar m) →
      ∃ U' ≤ U, finrank ℚ (VecQ d ⧸ U') ≤ finrank ℚ (VecQ d ⧸ U) + C*n^C ∧
        G.CommInto U' U (A.ker χ) := by
  obtain ⟨C,hc,h⟩ := slice_rank k hk
  refine ⟨C,hc,?_⟩
  intro n d r m G U N hn A χ u hU F hF q he
  refine h hn A χ u hU F (A.action.mode_bound F hF χ) q ?_
  have hh (a : Torus m) := funext (A.row_torus χ u hU F q a)
  simp only [hh]
  exact he

#print axioms slice_rank_lifted
end Cyclic.Orders.Nil
