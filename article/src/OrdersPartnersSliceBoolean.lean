import OrdersGowersSliceDefs
import OrdersDenomFrameDefs
import CoordLift

noncomputable section
namespace Cyclic.Orders.Nil.Slice
open Finset MeasureTheory Filter Topology Sharp.Vertical
open Sharp (Torus Ext Z)
open scoped Classical BigOperators ComplexConjugate ENNReal
set_option autoImplicit false

variable {d a k m r : ℕ} {G : Model d} {N U : Submodule ℚ (VecQ d)}

lemma affine_degree (x : Vec m) (h : Fin a → Vec m) (L : Vec m →ₗ[ℝ] ℝ) :
    BoolPoly 1 (fun w => L (affine x h w)) := by
  have hs : BoolPoly 1 (fun w => ∑ j : Fin a, L (h j) * mono {j} w) :=
    (Coord.BoolPoly.grading a).sum (f := fun j w => L (h j) * mono {j} w)
      (fun j _ => Coord.BoolPoly.term _ (by simp) _)
  have he (w : Vertex a) : ∑ j : Fin a, L (h j) * mono {j} w = ∑ j ∈ w, L (h j) := by
    simp only [mono,singleton_subset_iff,mul_ite,mul_one,mul_zero]
    rw [sum_ite_mem,univ_inter]
  simp only [he] at hs
  simp only [affine,map_add,map_sum]
  exact (Coord.BoolPoly.const _).add hs

theorem affine_cube (G : Model d) (L : Vec m →ₗ[ℝ] Vec d)
    (x : Vec m) (h : Fin a → Vec m) :
    G.Cube (fun w => G.exp (L (affine x h w))) := by
  rw [G.cube_iff]
  refine PolynomialOps.model_exp (Coord.BoolPoly.grading a) (G := G)
    (p := fun w => L (affine x h w)) ?_
  intro j
  exact (affine_degree x h ((LinearMap.proj j).comp L)).weak (G.positive j)

/-- Only weight one contributes to a bilinear form vanishing on
the second layer in its second variable. -/
lemma degree_two (L : Vec m →ₗ[ℝ] Vec d →ₗ[ℝ] ℝ)
    (hL : ∀ x y, G.level 2 y → L x y = 0) {q : Vertex a → Vec d} (hq : G.Cube q)
    (x : Vec m) (h : Fin a → Vec m) :
    BoolPoly 2 (fun w => L (affine x h w) (G.log (q w))) := by
  have he (z : Vec m) (y : Vec d) :
      L z y = ∑ i, y i * L z (axis i 1) := by
    conv_lhs => rw [← unit_expansion y]
    simp only [map_sum,map_smul,smul_eq_mul]
  simp only [fun w => he (affine x h w) (G.log (q w))]
  refine (Coord.BoolPoly.grading a).sum
    (f := fun i w => G.log (q w) i * L (affine x h w) (axis i 1)) ?_
  intro i _
  by_cases hi : 2 ≤ G.w i
  · have hz := G.level_mono hi (G.axis_level i 1)
    simp only [hL _ _ hz,mul_zero]
    exact Coord.BoolPoly.const 0
  have hp : BoolPoly (G.w i) (fun w => G.log (q w) i) :=
    PolynomialOps.model_log (Coord.BoolPoly.grading a) (G := G) (p := q) hq.boolPoly i
  exact (hp.weak (by omega : G.w i ≤ 1)).mul (affine_degree x h (L.flip (axis i 1)))

lemma phase_twist (n : ℕ) (z : ℝ) :
    Gowers.twist n (Gowers.e z) = Gowers.e ((-1:ℝ)^n * z) := by
  induction n with
  | zero => simp [Gowers.twist]
  | succ n ih =>
    rw [Gowers.twist_succ,ih,← Gowers.e_neg,pow_succ]
    congr 1
    ring

lemma phase_cancel {b : Vertex a → ℝ} (ha : 2 < a) (hb : BoolPoly 2 b) :
    (∏ w, Gowers.twist w.card (Gowers.e (b w))) = 1 := by
  have he : ∑ w, (-1:ℝ)^w.card * b w = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero a (by norm_num : (-1:ℝ) ≠ 0))
    rw [mul_zero,mul_sum]
    simpa only [pow_add,mul_assoc] using hb.alternating ha
  simp only [phase_twist]
  simp only [Gowers.e,← Complex.exp_sum,← mul_sum,← Complex.ofReal_sum,he,
    Complex.ofReal_zero,mul_zero,Complex.exp_zero]

#print axioms affine_cube
#print axioms degree_two
#print axioms phase_cancel

end Cyclic.Orders.Nil.Slice
end
