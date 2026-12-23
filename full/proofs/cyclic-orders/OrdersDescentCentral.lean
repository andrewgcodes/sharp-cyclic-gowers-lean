import OrdersDescentModeDefs
import SharpCoordModeShift
import SharpDescentBasis

/-! The continuous central Fourier modes are unit bounded eigenfunctions.
Taking a mode commutes with the left action and is self-adjoint. -/
noncomputable section
namespace Cyclic.Orders.Nil.Central
open MeasureTheory UnitAddTorus Finset
open Cyclic.Sharp (Torus Z haar coeff_integral)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {d t : ℕ} {G : Model d} (A : Central G t)

theorem mode_bound (F : G.Readout) (hF : ∀ x, ‖F x‖ ≤ 1) (χ : Z t) (x : G.Space) :
    ‖A.mode F χ x‖ ≤ 1 :=
  Sharp.Vertical.coeff_bound (g := fun z => F (A.act z x)) (fun _ => hF _) _

theorem mode_act (F : G.Readout) (χ : Z t) (z : Torus t) (x : G.Space) :
    A.mode F χ (A.act z x) = mFourier χ z * A.mode F χ x := by
  rw [mode_apply,mode_apply,← Sharp.Vertical.coeff_translate]
  simp only [← A.add, add_comm z]

theorem mode_left (F : G.Readout) (χ : Z t) (g : Vec d) (x : G.Space) :
    A.mode F χ (G.leftAction g x) = A.mode (F.comp ⟨_,G.continuous_leftAction g⟩) χ x := by
  simp only [mode_apply, A.commute, ContinuousMap.comp_apply, ContinuousMap.coe_mk]

theorem mode_invariant (F : G.Readout) {W : Submodule ℚ (VecQ d)}
    (hF : G.invariantBy W F) (χ : Z t) : G.invariantBy W (A.mode F χ) := by
  intro g hg x
  simp only [mode_apply, A.commute, hF g hg]

theorem integral_act (z : Torus t) (P : G.Space → ℂ) (hP : Continuous P) :
    (∫ x, P (A.act z x) ∂G.haar) = ∫ x, P x ∂G.haar := by
  exact (integral_map (A.preserving z).measurable.aemeasurable
    hP.aestronglyMeasurable).symm.trans (by rw [(A.preserving z).map_eq])

theorem mode_pairing (F B : G.Readout) (χ : Z t) :
    G.pairing (A.mode F χ) B = G.pairing F (A.mode B χ) := by
  let L (x : G.Space) (z : Torus t) :=
    mFourier (-χ) z * F (A.act z x) * conj (B x)
  let R (x : G.Space) (z : Torus t) :=
    F x * conj (mFourier (-χ) z * B (A.act z x))
  have hF : Continuous (fun p : G.Space × Torus t => F (A.act p.2 p.1)) :=
    F.continuous.comp (A.continuous_act continuous_snd continuous_fst)
  have hB : Continuous (fun p : G.Space × Torus t => B (A.act p.2 p.1)) :=
    B.continuous.comp (A.continuous_act continuous_snd continuous_fst)
  have hL : Continuous (Function.uncurry L) :=
    (((mFourier (-χ)).continuous.comp continuous_snd).mul hF).mul
      (Complex.continuous_conj.comp (B.continuous.comp continuous_fst))
  have hR : Continuous (Function.uncurry R) :=
    (F.continuous.comp continuous_fst).mul
      (Complex.continuous_conj.comp (((mFourier (-χ)).continuous.comp continuous_snd).mul hB))
  have hiL : Integrable (Function.uncurry L) (G.haar.prod (haar t)) :=
    hL.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hiR : Integrable (Function.uncurry R) (G.haar.prod (haar t)) :=
    hR.integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (z : Torus t) : (∫ x, L x z ∂G.haar) = ∫ x, R x (-z) ∂G.haar := by
    have hr : Continuous (fun x => R x (-z)) := hR.comp (continuous_id.prodMk continuous_const)
    rw [← A.integral_act z _ hr]
    apply integral_congr_ae
    filter_upwards with x
    have hm : mFourier (-χ) (-z) = mFourier χ z := by
      rw [Sharp.Readout.character_dot, Sharp.Readout.character_dot]
      simp only [Pi.neg_apply, neg_smul, smul_neg, neg_neg]
    simp only [L,R,hm,← A.add,neg_add_cancel,A.zero]
    simp only [mFourier_neg,map_mul]
    ring
  calc
    _ = ∫ x, ∫ z, L x z ∂haar t ∂G.haar := by
      simp only [Model.pairing,mode_apply,coeff_integral,L,integral_mul_const]
    _ = ∫ x, ∫ z, R x z ∂haar t ∂G.haar := by
      rw [integral_integral_swap hiL, integral_integral_swap hiR]
      simp only [he]
      let : Measure.IsNegInvariant (haar t) := Measure.IsAddHaarMeasure.isNegInvariant_of_regular _
      exact integral_neg_eq_self (fun z => ∫ x, R x z ∂G.haar) _
    _ = _ := by
      simp only [Model.pairing,mode_apply,coeff_integral,R,integral_const_mul,integral_conj]

#print axioms mode_act
#print axioms mode_pairing
end Cyclic.Orders.Nil.Central
end
