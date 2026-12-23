import SharpShortThickWrap
import SharpShortCharacters
import SharpDescentCube

/-! On the auxiliary vertical torus, every label assignment contributes
zero or one after integration. All affine assignments contribute one. -/
noncomputable section
namespace Cyclic.Sharp.Thick
open Coord Finset MeasureTheory UnitAddTorus
open scoped Classical ComplexConjugate
set_option autoImplicit false

variable {m : ℕ}

def mode (l : Vtx → Z m) (x : CubeArgs 3 m) :=
  ∏ v, Gowers.twist v.card (mFourier (l v) (Gowers.vertex x.1 x.2 v))

lemma mode_add (l : Vtx → Z m) (x y : CubeArgs 3 m) : mode l (x+y) = mode l x * mode l y := by
  have he (v : Vtx) : Gowers.vertex (x+y).1 (x+y).2 v =
      Gowers.vertex x.1 x.2 v + Gowers.vertex y.1 y.2 v := by
    simp only [Gowers.vertex,Prod.fst_add,Prod.snd_add,Pi.add_apply,sum_add_distrib]
    abel
  simp only [mode,he,torus_char_add,Gowers.twist_mul,prod_mul_distrib]

lemma mode_integrable (l : Vtx → Z m) : Integrable (mode l) (cubeMeasure 3 m) := by
  have h : Continuous (mode l) := by
    unfold mode
    apply continuous_finsetProd
    intro w _
    have hv := (mFourier (l w)).continuous.comp (vertex_continuous (d := m) w)
    unfold Gowers.twist
    split
    · exact hv
    · exact Complex.continuous_conj.comp hv
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma mode_integral (l : Vtx → Z m) :
    (∫ x, mode l x ∂cubeMeasure 3 m) = 1 ∨ (∫ x, mode l x ∂cubeMeasure 3 m) = 0 := by
  let : BorelSpace (CubeArgs 3 m) := Prod.borelSpace
  let : MeasurableAdd (CubeArgs 3 m) := ⟨fun _ => (continuous_const.add continuous_id).measurable,
    fun _ => (continuous_id.add continuous_const).measurable⟩
  by_cases h : ∀ x, mode l x = 1
  · exact Or.inl (by simp [h])
  · push Not at h
    obtain ⟨x,hx⟩ := h
    exact Or.inr (haar_char_zero _ _ (mode_add _) hx)

lemma affine_degree {l : Vtx → Z m} (hl : Gowers.Affine l) (i : Fin m) :
    BoolPoly 1 (fun w => (l w i : ℝ)) := by
  have h : Gowers.Affine (fun w => (l w i : ℝ)) := by
    intro w j hj
    have he := congrFun (hl w j hj) i
    simp only [Pi.add_apply] at he
    dsimp only
    exact_mod_cast he
  exact h.recover ▸ Lower.real_vertex _ _

lemma affine_mode {l : Vtx → Z m} (hl : Gowers.Affine l) (x : CubeArgs 3 m) :
    mode l x = 1 := by
  let g := fun w : Vtx => ∑ i, (l w i : ℝ) * Lower.lift x.1 x.2 i w
  have hg : BoolPoly 2 g := (BoolPoly.grading 3).sum
    (f := fun i w => (l w i : ℝ) * Lower.lift x.1 x.2 i w)
    (fun i _ => (affine_degree hl i).mul (Lower.real_vertex _ _))
  have hh (w : Vtx) : mFourier (l w) (Gowers.vertex x.1 x.2 w) = Gowers.e (g w) :=
    Lower.fourier_lift _ _ (fun i => Lower.lift x.1 x.2 i w) (fun i => Lower.coe_lift _ _ i w)
  have he (w : Vtx) : (-1:ℝ)^(4+w.card) * g w = -((-1:ℝ)^(3+w.card) * g w) := by
    rw [show 4+w.card = (3+w.card)+1 by omega,pow_succ]
    ring
  simp only [mode,hh,Lower.twist_e,← Lower.e_sum,he,sum_neg_distrib,
    hg.alternating (by decide : 2 < 3)]
  simp [Gowers.e]

#print axioms mode_integral
#print axioms affine_mode
end Cyclic.Sharp.Thick
end
