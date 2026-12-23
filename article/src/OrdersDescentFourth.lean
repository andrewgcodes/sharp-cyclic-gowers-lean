import OrdersDescentEdgeSum
import OrdersNetworkStar

/-! Two disjoint pairs of vertices suffice for the fourth moment bound.
Independence is only needed within each pair. -/
noncomputable section
namespace Cyclic.Orders.Nil.Central
open MeasureTheory Finset
open Cyclic.Sharp (Torus Z haar)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {a d t : ℕ} {G : Model d}
attribute [local instance] cubeBorel

def mass (G : Model d) (F : G.Readout) := ∫ x, ‖F x‖^2 ∂G.haar

lemma mass_nn (F : G.Readout) : 0 ≤ mass G F := integral_nonneg fun _ => sq_nonneg _

def pair (F : G.Readout) (u v : Vertex a) (q : Vertex a → G.Space) :=
  ‖F (q u)‖^2 * ‖F (q v)‖^2

lemma pair_integrable (F : G.Readout) (u v : Vertex a) :
    Integrable (pair F u v) (G.haarCubes a) := by
  have hc : Continuous (pair F u v) :=
    ((F.continuous.comp (continuous_apply u)).norm.pow 2).mul
      ((F.continuous.comp (continuous_apply v)).norm.pow 2)
  exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)

lemma pair_integral (F : G.Readout) (u v : Vertex a) (h : u ≠ v) :
    (∫ q, pair F u v q ∂G.haarCubes a) = mass G F ^ 2 := by
  let f := fun x => ‖F x‖^2
  have hf : Continuous f := F.continuous.norm.pow 2
  let p := fun z : G.Space × G.Space => f z.1 * f z.2
  have hp : Continuous p := (hf.comp continuous_fst).mul (hf.comp continuous_snd)
  have hm := G.pair_marginal u v h
  calc
    _ = ∫ z, p z ∂G.haar.prod G.haar := by
      rw [← hm.map_eq, integral_map hm.measurable.aemeasurable hp.aestronglyMeasurable]
      rfl
    _ = _ := by rw [sq]; exact integral_prod_mul f f

lemma four_le (F : G.Readout) (hF : ∀ x, ‖F x‖ ≤ 1) (e : Fin 4 ↪ Vertex a)
    (q : Vertex a → G.Space) :
    ‖G.productAt (fun _ => F) q‖ ≤ (pair F (e 0) (e 1) q + pair F (e 2) (e 3) q) / 2 := by
  have he := Noise.subset (fun w => F (q w)) (fun _ => hF _) {e 0, e 1, e 2, e 3}
  rw [prod_insert (by simp [e.injective.eq_iff]), prod_insert (by simp [e.injective.eq_iff]),
    prod_insert (by simp [e.injective.eq_iff]), prod_singleton] at he
  apply he.trans
  unfold pair
  linarith only [sq_nonneg
    (‖F (q (e 0))‖ * ‖F (q (e 1))‖ - ‖F (q (e 2))‖ * ‖F (q (e 3))‖)]

theorem mean_le (ha : 2 ≤ a) (F : G.Readout) (hF : ∀ x, ‖F x‖ ≤ 1) :
    ‖G.meanCube a F‖ ≤ mass G F ^ 2 := by
  obtain ⟨e⟩ : Nonempty (Fin 4 ↪ Vertex a) := Function.Embedding.nonempty_of_card_le (by
    simp only [Coord.Vertex, Fintype.card_finset, Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) ha)
  apply (norm_integral_le_integral_norm _).trans
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (((pair_integrable F (e 0) (e 1)).add (pair_integrable F (e 2) (e 3))).div_const 2)
    (Filter.Eventually.of_forall (four_le F hF e))).trans ?_
  rw [integral_div, integral_add' (pair_integrable F _ _) (pair_integrable F _ _),
    pair_integral F _ _ (e.injective.ne (by decide : (0:Fin 4) ≠ 1)),
    pair_integral F _ _ (e.injective.ne (by decide : (2:Fin 4) ≠ 3))]
  exact le_of_eq (by ring)

variable (A : Central G t)
theorem mass_sum (F : G.Readout) (hF : ∀ x, ‖F x‖ ≤ 1) (S : Finset (Z t)) :
    ∑ χ ∈ S, mass G (A.mode F χ) ≤ 1 := by
  have hi (χ : Z t) : Integrable (fun x => ‖A.mode F χ x‖^2) G.haar :=
    ((A.mode F χ).continuous.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  unfold mass
  rw [← integral_finsetSum _ (fun χ _ => hi χ)]
  refine (integral_mono (integrable_finsetSum S (fun χ _ => hi χ)) (integrable_const 1)
    (fun x => ?_)).trans_eq (by simp)
  exact Noise.bound_squares (fun _ : Vertex 0 => fun z => F (A.act z x))
    (fun _ => F.continuous.comp (A.continuous_act continuous_id continuous_const))
    (fun _ _ => hF _) ∅ S

#print axioms mean_le
#print axioms mass_sum
end Cyclic.Orders.Nil.Central
end
