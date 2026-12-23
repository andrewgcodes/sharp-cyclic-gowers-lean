import OrdersDescentModeDefs

/-! Paired functions and the difference from their central averages. -/
noncomputable section
namespace Cyclic.Orders.Nil.Central
open MeasureTheory UnitAddTorus
open Cyclic.Sharp (Torus haar)
open scoped Classical ComplexConjugate
set_option autoImplicit false
variable {d t : ℕ} {G : Model d} (A : Central G t)

def edgePair (F : G.Readout) (n₀ n₁ : Torus t) (v : Vec d) (x : G.Space) :=
  F (A.act n₀ x) * conj (F (A.act n₁ (G.leftAction v x)))

def edgeProjected (F : G.Readout) (n₀ n₁ : Torus t) (v : Vec d) (x : G.Space) :=
  ∫ z, A.edgePair F n₀ n₁ v (A.act z x) ∂haar t

def edgeResidual (F : G.Readout) (n₀ n₁ : Torus t) (v : Vec d) (x : G.Space) :=
  A.edgePair F n₀ n₁ v x - A.edgeProjected F n₀ n₁ v x

lemma pair_cont (F : G.Readout) (n₀ n₁ : Torus t) (v : Vec d) :
    Continuous (A.edgePair F n₀ n₁ v) :=
  (F.continuous.comp (A.continuous_act continuous_const continuous_id)).mul
    (Complex.continuous_conj.comp (F.continuous.comp (A.continuous_act continuous_const
      (G.continuous_leftAction v))))

lemma projected_cont (F : G.Readout) (n₀ n₁ : Torus t) (v : Vec d) :
    Continuous (A.edgeProjected F n₀ n₁ v) := by
  have h : Continuous (Function.uncurry
      (fun x z => A.edgePair F n₀ n₁ v (A.act z x))) :=
    (A.pair_cont F n₀ n₁ v).comp (A.continuous_act continuous_snd continuous_fst)
  simpa only [Measure.restrict_univ,edgeProjected] using!
    continuous_parametric_integral_of_continuous (μ := haar t) h isCompact_univ

theorem residual_cont (F : G.Readout) (n₀ n₁ : Torus t) (v : Vec d) :
    Continuous (A.edgeResidual F n₀ n₁ v) :=
  (A.pair_cont F n₀ n₁ v).sub (A.projected_cont F n₀ n₁ v)

lemma pair_unit (F : G.Readout) (hF : ∀ x, ‖F x‖ ≤ 1) (n₀ n₁ : Torus t)
    (v : Vec d) (x : G.Space) : ‖A.edgePair F n₀ n₁ v x‖ ≤ 1 := by
  rw [edgePair,norm_mul,Complex.norm_conj]
  exact mul_le_one₀ (hF _) (norm_nonneg _) (hF _)

lemma projected_unit (F : G.Readout) (hF : ∀ x, ‖F x‖ ≤ 1) (n₀ n₁ : Torus t)
    (v : Vec d) (x : G.Space) : ‖A.edgeProjected F n₀ n₁ v x‖ ≤ 1 := by
  simpa only [edgeProjected,probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ := haar t)
      (f := fun z => A.edgePair F n₀ n₁ v (A.act z x))
      (Filter.Eventually.of_forall fun _ => A.pair_unit F hF _ _ _ _)

theorem residual_bound (F : G.Readout) (hF : ∀ x, ‖F x‖ ≤ 1) (n₀ n₁ : Torus t)
    (v : Vec d) (x : G.Space) : ‖A.edgeResidual F n₀ n₁ v x‖ ≤ 2 :=
  (norm_sub_le _ _).trans ((add_le_add (A.pair_unit F hF n₀ n₁ v x)
    (A.projected_unit F hF n₀ n₁ v x)).trans_eq (by norm_num))

#print axioms residual_cont
#print axioms residual_bound
end Cyclic.Orders.Nil.Central
end
