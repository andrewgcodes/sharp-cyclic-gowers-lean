import OrdersDescentCentral
import OrdersDescentNoiseFourier

/-! Integrating the Fourier inversion formula over the original cube
law is absolutely convergent. Each surviving summand is an unshifted
cube mean of one continuous central mode. -/
noncomputable section
namespace Cyclic.Orders.Nil.Central
open MeasureTheory UnitAddTorus Finset
open Cyclic.Sharp (Torus Z haar)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {a d t : ℕ} {G : Model d} (A : Central G t)
attribute [local instance] Noise.vertexBorel Noise.edgeBorel

theorem cubeBorel (G : Model d) (a : ℕ) : BorelSpace (Vertex a → G.Space) :=
  Pi.borelSpace (X := fun _ : Vertex a => G.Space)

attribute [local instance] cubeBorel

def atCube (F : G.Readout) (q : Vertex a → G.Space) (w : Vertex a) (z : Torus t) :=
  F (A.act z (q w))

lemma atCube_cont (F : G.Readout) (q : Vertex a → G.Space) (w : Vertex a) :
    Continuous (A.atCube F q w) :=
  F.continuous.comp (A.continuous_act continuous_id continuous_const)

lemma term_integrable (a : ℕ) (F : G.Readout) (χ : Z t) :
    Integrable (fun q => Noise.term (A.atCube F q) χ) (G.haarCubes a) := by
  have h : Continuous fun q : Vertex a → G.Space =>
      Noise.weight (fun w => A.mode F χ (q w)) :=
    Noise.weight_cont (f := fun q : Vertex a → G.Space => fun w => A.mode F χ (q w))
      (fun w => (A.mode F χ).continuous.comp (continuous_apply w))
  exact h.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem term_absolute (a : ℕ) (F : G.Readout) (hF : ∀ x, ‖F x‖ ≤ 1) (ha : 1 ≤ a) :
    Summable (fun χ => ∫ q, ‖Noise.term (A.atCube F q) χ‖ ∂G.haarCubes a) := by
  apply summable_of_sum_le (c := 1) (fun _ => integral_nonneg fun _ => norm_nonneg _)
  intro S
  have hi (χ : Z t) := (A.term_integrable a F χ).norm
  rw [← integral_finsetSum S (fun χ _ => hi χ)]
  exact (integral_mono (integrable_finsetSum S (fun χ _ => hi χ)) (integrable_const 1)
    (fun q => Noise.absolute _ (A.atCube_cont F q) (fun _ _ => hF _) ha S)).trans_eq (by simp)

theorem edge_sum (a : ℕ) (F : G.Readout) (hF : ∀ x, ‖F x‖ ≤ 1) (ha : 1 ≤ a) :
    HasSum (fun χ => G.meanCube a (A.mode F χ)) (A.edgeMean a F) := by
  let L (z : EdgeNoise a t) (q : Vertex a → G.Space) :=
    Noise.weight (fun w => A.atCube F q w (mask z w))
  have hc : Continuous (Function.uncurry L) :=
    Noise.weight_cont (f := fun p : EdgeNoise a t × (Vertex a → G.Space) =>
      fun w => F (A.act (mask p.1 w) (p.2 w))) (fun w => F.continuous.comp
        (A.continuous_act ((mask_continuous w).comp continuous_fst)
          ((continuous_apply w).comp continuous_snd)))
  have hi : Integrable (Function.uncurry L) ((edgeHaar a t).prod (G.haarCubes a)) :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (q : Vertex a → G.Space) :
      ∫ z, L z q ∂edgeHaar a t = ∑' χ, Noise.term (A.atCube F q) χ :=
    (Noise.formula _ (A.atCube_cont F q) (fun _ _ => hF _) ha).tsum_eq.symm
  change HasSum (fun χ => ∫ q, Noise.term (A.atCube F q) χ ∂G.haarCubes a)
    (∫ z, ∫ q, L z q ∂G.haarCubes a ∂edgeHaar a t)
  rw [integral_integral_swap hi]
  simp only [he]
  exact hasSum_integral_of_summable_integral_norm (A.term_integrable a F)
    (A.term_absolute a F hF ha)

#print axioms edge_sum
end Cyclic.Orders.Nil.Central
end
