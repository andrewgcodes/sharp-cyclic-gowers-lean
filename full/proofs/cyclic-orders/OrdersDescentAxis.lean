import OrdersDescentMode
import OrdersDescentEdgeDefs
import OrdersDescentDifference
import OrdersDescentHybrid
import Mathlib.MeasureTheory.Integral.Pi

/-! Cutting all the edges in a single direction. The argument works
with arbitrary fixed shifts already present at the other vertices. -/
noncomputable section
namespace Cyclic.Orders.Nil.Central
open MeasureTheory Finset Model
open Cyclic.Sharp (Torus haar)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {k d t : ℕ} {G : Model d} (A : Central G t) (F : G.Readout)
attribute [local instance] Noise.vertexBorel cubeBorel

def translated (n : Vertex k → Torus t) : ℂ :=
  G.mixed k (fun w x => F (A.act (n w) x))

theorem translated_cont (k : ℕ) :
    Continuous (A.translated F (k := k)) := by
  have hc : Continuous (Function.uncurry fun (n : Vertex k → Torus t) q =>
      G.productAt (fun w x => F (A.act (n w) x)) q) :=
    Noise.weight_cont (f := fun p : (Vertex k → Torus t) × (Vertex k → G.Space) =>
      fun w => F (A.act (p.1 w) (p.2 w))) (fun w => F.continuous.comp
        (A.continuous_act ((continuous_apply w).comp continuous_fst)
          ((continuous_apply w).comp continuous_snd)))
  simpa only [Measure.restrict_univ,translated,mixed] using!
    continuous_parametric_integral_of_continuous (μ := G.haarCubes k) hc isCompact_univ

def testFace (n z : Vertex k → Torus t) (q : Vertex k → G.Space) : ℂ :=
  G.productAt (fun w x => F (A.act (n w + z w) x)) q

lemma test_cont (n : Vertex k → Torus t) :
    Continuous (Function.uncurry (A.testFace F n)) :=
  Noise.weight_cont (f := fun p : (Vertex k → Torus t) × (Vertex k → G.Space) =>
    fun w => F (A.act (n w + p.1 w) (p.2 w))) (fun w => F.continuous.comp
      (A.continuous_act (continuous_const.add ((continuous_apply w).comp continuous_fst))
        ((continuous_apply w).comp continuous_snd)))

lemma face_eval (n b z : Vertex k → Torus t) (c : Vertex k → Vec d)
    (q : Vertex k → G.Space) :
    A.testFace F n z q * conj (A.testFace F b z (fun w => G.leftAction (c w) (q w))) =
      ∏ w, Gowers.twist w.card (A.edgePair F (n w) (b w) (c w) (A.act (z w) (q w))) := by
  simp only [testFace,productAt,map_prod,← prod_mul_distrib]
  refine prod_congr rfl fun w _ => ?_
  rw [edgePair, ← A.commute (z w), ← A.add, ← A.add, Gowers.twist_mul,Gowers.twist_conj]

lemma face_zero (n b : Vertex k → Torus t) (c : Vertex k → Vec d) :
    (∫ q, A.testFace F n 0 q * conj (A.testFace F b 0
        (fun w => G.leftAction (c w) (q w))) ∂G.haarCubes k) =
      G.mixed k (fun w => A.edgePair F (n w) (b w) (c w)) := by
  simp only [A.face_eval, Pi.zero_apply, A.zero, mixed, productAt]

lemma face_project (n b : Vertex k → Torus t) (c : Vertex k → Vec d) :
    (∫ z, ∫ q, A.testFace F n z q * conj (A.testFace F b z
        (fun w => G.leftAction (c w) (q w))) ∂G.haarCubes k ∂vertexHaar k t) =
      G.mixed k (fun w => A.edgeProjected F (n w) (b w) (c w)) := by
  let act := fun (q : Vertex k → G.Space) w => G.leftAction (c w) (q w)
  have hc : Continuous act := continuous_pi fun w =>
    (G.continuous_leftAction _).comp (continuous_apply _)
  have h := (A.test_cont F n).mul (Complex.continuous_conj.comp
    ((A.test_cont F b).comp (continuous_fst.prodMk (hc.comp continuous_snd))))
  have hi : Integrable (Function.uncurry fun z q =>
      A.testFace F n z q * conj (A.testFace F b z (act q)))
      ((vertexHaar k t).prod (G.haarCubes k)) :=
    h.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_integral_swap hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  let g (w : Vertex k) (z : Torus t) :=
    Gowers.twist w.card (A.edgePair F (n w) (b w) (c w) (A.act z (q w)))
  have he : (∫ z, ∏ w, g w (z w) ∂vertexHaar k t) =
      ∏ w, ∫ u, g w u ∂haar t :=
    integral_fintype_prod_eq_prod (E := fun _ : Vertex k => Torus t) (μ := fun _ => haar t) g
  simp only [act, A.face_eval]
  refine he.trans (prod_congr rfl fun w _ => ?_)
  by_cases hw : w.card % 2 = 0 <;>
    simp only [g,edgeProjected,Gowers.twist,hw,if_true,if_false,integral_conj]

def along (i : Fin (k+1)) (n : Vertex (k+1) → Torus t) (z : Vertex k → Torus t)
    (v : Vertex (k+1)) := n v + z (eraseAt i v)

lemma cut_test (i : Fin (k+1)) (n : Vertex (k+1) → Torus t) (z : Vertex k → Torus t) :
    A.translated F (along i n z) =
      ∫ p, A.testFace F (side₀ i n) z p.1 *
        conj (A.testFace F (side₁ i n) z p.2) ∂G.faceLaw i := by
  have hm (b) : Measurable (A.testFace F b z) :=
    ((A.test_cont F b).comp (continuous_const.prodMk continuous_id)).measurable
  rw [translated,G.mixed_split i,G.cut_integral i (hm _) (hm _)]
  simp only [testFace, side₀, side₁, Function.comp_def, along,eraseAt_lower,eraseAt_upper]

theorem one_axis (hF : ∀ x, ‖F x‖ ≤ 1) {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ n₀ n₁ v, ‖G.meanCube k (A.edgeResidual F n₀ n₁ v)‖ ≤ ε^(2^k))
    (i : Fin (k+1)) (n : Vertex (k+1) → Torus t) :
    ‖A.translated F n - ∫ z, A.translated F (along i n z) ∂vertexHaar k t‖ ≤
      (2:ℝ)^k * ε := by
  have hz : along i n 0 = n := funext fun v => add_zero (n v)
  have h0 := A.cut_test F i n 0
  rw [hz] at h0
  simp only [h0,A.cut_test F i n]
  refine (G.faces i).fixed_difference (vertexHaar k t) 0
    (A.test_cont F (side₀ i n)) (A.test_cont F (side₁ i n)) (fun l => ?_)
  let c := G.displacement i l
  let u := side₀ i n
  let v := side₁ i n
  unfold move
  rw [A.face_zero,A.face_project]
  exact G.mixed_replace k _ _ (fun _ => A.pair_cont F _ _ _)
    (fun _ => A.projected_cont F _ _ _) (fun _ => A.pair_unit F hF _ _ _)
    (fun _ => A.projected_unit F hF _ _ _) he (fun w => h (u w) (v w) (c w))

#print axioms face_project
#print axioms one_axis
end Cyclic.Orders.Nil.Central
end
