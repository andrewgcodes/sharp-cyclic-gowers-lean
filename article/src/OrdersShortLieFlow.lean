import OrdersShortLieDerivative

/-! Transport the derivative at the identity to each time on the
adjoint one-parameter group by a fixed continuous linear map. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open Filter Topology
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

lemma adj_product_apply (g h y : Vec d) : G.adj (G.mul g h) y = G.adj g (G.adj h y) := by
  simp only [adj_apply,G.exp_log,G.inv_prod,G.assoc]

theorem adj_deriv_at (x y : Vec d) (t : ℝ) :
    HasDerivAt (fun u : ℝ => G.adj (G.exp (u • x)) y)
      (G.adj (G.exp (t • x)) (extendC G.bracketQ x y)) t := by
  let A := G.adj (G.exp (t • x))
  have hd := (A.continuous_of_finiteDimensional.tendsto _).comp (G.adj_deriv x y).tendsto_slope_zero
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  refine hd.congr' (Eventually.of_forall fun u => ?_)
  simp only [Function.comp_apply,A,map_smul,map_sub,zero_add,zero_smul,G.exp_zero,G.adj_at_zero,
    G.exp_line,G.adj_product_apply]

#print axioms adj_deriv_at
end Cyclic.Orders.Nil.Model
end
