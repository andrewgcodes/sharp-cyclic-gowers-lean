import OrdersTorusDefs
import OrdersDenomMixedMean
import Mathlib.MeasureTheory.Integral.Average

/-! On a translated finite grid each corner of the derivative test
is a function of the corresponding graph vertex. The base translation
is shared by the whole finite input. -/

noncomputable section
namespace Cyclic.Orders.Toral
open MeasureTheory Sharp UnitAddTorus Finset
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {X H : Type} [AddCommGroup X] [AddCommGroup H] {J n t : ℕ}

namespace GridTest

variable (i : Torus t →+ X) (b : H →+ X) (u : Args J X)
  (E : Args J H → Prop) (γ : Args J H → Z t) (D : X → X → ℂ)

def test (x : X) (v : Torus t) (w : Word J) (y : H) : ℂ :=
  conj (Gowers.twist w.card (D (i v) (x + Gowers.dot w u + b y)))

theorem test_bound (hb : ∀ v x, ‖D v x‖ ≤ 1) (x : X) (v : Torus t) (w : Word J) (y : H) :
    ‖test i b u D x v w y‖ ≤ 1 := by
  rw [test,Complex.norm_conj,Gowers.norm_twist]
  exact hb _ _

lemma chunk_vertex (a : Args J H) (x : X) (y : H) (w : Word J) :
    Gowers.vertex (chunk b u a) (x+b y) w = x + Gowers.dot w u + b (y+Gowers.dot w a) := by
  simp only [Gowers.vertex,Gowers.dot,chunk,sum_add_distrib,map_add,map_sum]
  abel

theorem test_prod {F : Args J X → X → ℂ}
    (ht : ∀ a v x, Gowers.delta v (F a) x = derivs (D v) a x)
    (x : X) (v : Torus t) (a : Args J H) (y : H) :
    (∏ w, test i b u D x v w (y+Gowers.dot w a)) =
      conj (Gowers.delta (i v) (F (chunk b u a)) (x+b y)) := by
  simp only [test,ht,derivs,Gowers.cube,chunk_vertex,map_prod]

variable [Fintype H]

def value (x : X) (v : Torus t) :=
  Gowers.form (mixedR J E γ (fun _ => 1) v) (test i b u D x v)

theorem value_bound (hb : ∀ v x, ‖D v x‖ ≤ 1) (x : X) (v : Torus t) :
    ‖value i b u E γ D x v‖ ≤ 1 :=
  Mixed.score_bound J E γ (fun _ => 1) (test i b u D x) (by simp)
    (test_bound i b u D hb x) v

variable [MeasurableSpace X] [MeasurableAdd₂ X]

omit [Fintype H] [MeasurableAdd₂ X] in
theorem test_meas (hi : Measurable i) (hm : Measurable (Function.uncurry D))
    (x : X) (w : Word J) (y : H) : Measurable fun v => test i b u D x v w y := by
  have hd : Measurable fun v => D (i v) (x + Gowers.dot w u + b y) :=
    hm.comp (hi.prodMk measurable_const)
  unfold test Gowers.twist
  split
  exacts [Complex.continuous_conj.measurable.comp hd,
    Complex.continuous_conj.measurable.comp (Complex.continuous_conj.measurable.comp hd)]

theorem value_meas (hi : Measurable i) (hm : Measurable (Function.uncurry D)) :
    Measurable (Function.uncurry (value i b u E γ D)) := by
  have hr (a : Args J H) :
      Measurable (fun p : X × Torus t => mixedR J E γ (fun _ => 1) p.2 a) := by
    unfold mixedR
    split
    · exact measurable_const.mul (Complex.continuous_conj.measurable.comp
        ((mFourier (γ a)).continuous.measurable.comp measurable_snd))
    · exact measurable_const
  have ht (w : Word J) (y : H) :
      Measurable (fun p : X × Torus t => test i b u D p.1 p.2 w y) := by
    have hd : Measurable (fun p : X × Torus t => D (i p.2) (p.1 + Gowers.dot w u + b y)) :=
      hm.comp ((hi.comp measurable_snd).prodMk
        ((measurable_fst.add measurable_const).add measurable_const))
    unfold test Gowers.twist
    split
    exacts [Complex.continuous_conj.measurable.comp hd,
      Complex.continuous_conj.measurable.comp (Complex.continuous_conj.measurable.comp hd)]
  change Measurable (fun p : X × Torus t => value i b u E γ D p.1 p.2)
  simp only [value,Gowers.form,Fintype.expect_eq_sum_div_card]
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro a _
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro y _
  exact (hr a).mul (Finset.measurable_prod _ (fun w _ => ht w _))

theorem pick (m : Measure X) [IsProbabilityMeasure m] (hi : Measurable i)
    (hm : Measurable (Function.uncurry D)) (hb : ∀ v x, ‖D v x‖ ≤ 1) {δ : ℝ}
    (h : δ ≤ ‖∫ v, ∫ x, value i b u E γ D x v ∂m ∂haar t‖) :
    ∃ x, δ ≤ ∫ v, ‖value i b u E γ D x v‖ ∂haar t := by
  have hj : Integrable (Function.uncurry (value i b u E γ D)) (m.prod (haar t)) :=
    Integrable.of_bound (value_meas i b u E γ D hi hm).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z => value_bound i b u E γ D hb z.1 z.2)
  rw [← integral_integral_swap hj] at h
  obtain ⟨x,hx⟩ := exists_integral_le hj.integral_prod_left.norm
  exact ⟨x,((h.trans (norm_integral_le_integral_norm _)).trans hx).trans
    (norm_integral_le_integral_norm _)⟩

#print axioms test_prod
#print axioms pick
end GridTest
end Cyclic.Orders.Toral
end
