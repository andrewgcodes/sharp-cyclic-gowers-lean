import OrdersShortLieDerivative

/-! Jacobi follows by differentiating preservation of the bracket
under conjugation. The rational equality follows from the injectivity
of the real coordinate extension. -/
noncomputable section
namespace Cyclic.Orders.Nil
open Filter Topology Sharp.Vertical
open scoped Classical
set_option autoImplicit false
variable {d : ℕ}

namespace LieCalc

lemma bilinear_deriv (B : RBracket d) {u v : ℝ → Vec d} {x y : Vec d}
    (hu : HasDerivAt u x 0) (hv : HasDerivAt v y 0) :
    HasDerivAt (fun t => B (u t) (v t)) (B x (v 0) + B (u 0) y) 0 := by
  let A : Vec d →ₗ[ℝ] Vec d →L[ℝ] Vec d :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp B
  let C : Vec d →L[ℝ] Vec d →L[ℝ] Vec d := LinearMap.toContinuousLinearMap A
  rw [add_comm]
  exact ContinuousLinearMap.hasDerivAt_of_bilinear (B := C) (fun _ => hu) (fun _ => hv)

end LieCalc

namespace Model
variable (G : Model d)

lemma adj_preserves_logMul (g x y : Vec d) :
    G.adj g (G.logMul x y) = G.logMul (G.adj g x) (G.adj g y) := by
  rw [G.adj_apply,G.exp_logMul,G.adj_apply,G.adj_apply]
  simp only [logMul,G.exp_log,G.assoc,G.inv_mul_cancel]

theorem adj_bracket (g x y : Vec d) :
    G.adj g (extendC G.bracketQ x y) = extendC G.bracketQ (G.adj g x) (G.adj g y) :=
  map_extendC _ (G.adj_preserves_logMul g) x y

theorem bracket_jacobi (x y z : Vec d) :
    extendC G.bracketQ x (extendC G.bracketQ y z) =
      extendC G.bracketQ (extendC G.bracketQ x y) z +
        extendC G.bracketQ y (extendC G.bracketQ x z) := by
  have hl := G.adj_deriv x (extendC G.bracketQ y z)
  have hr := LieCalc.bilinear_deriv (extendC G.bracketQ) (G.adj_deriv x y) (G.adj_deriv x z)
  simp only [G.adj_bracket] at hl
  simp only [zero_smul,G.exp_zero,G.adj_at_zero] at hr
  exact hl.unique hr

theorem bracketQ_jacobi (x y z : VecQ d) :
    G.bracketQ x (G.bracketQ y z) =
      G.bracketQ (G.bracketQ x y) z + G.bracketQ y (G.bracketQ x z) := by
  apply BCH.rat_injective
  simp only [realQ_add,← extendC_apply]
  exact G.bracket_jacobi _ _ _

#print axioms adj_bracket
#print axioms bracket_jacobi
#print axioms bracketQ_jacobi
end Model
end Cyclic.Orders.Nil
end
