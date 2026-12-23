import OrdersDenomTorusGrid

/-! Average over the Haar base while sampling only the step tuple.
Each finite base-point shift has exactly the same integral. -/

noncomputable section
namespace Cyclic.Orders.Toral
open MeasureTheory Sharp UnitAddTorus Finset
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {X H : Type} [AddCommGroup X] [AddCommGroup H] {J n t : ℕ}

namespace GridTest

theorem integral_expect {A Y : Type} [Fintype A] [MeasurableSpace Y] {μ : Measure Y}
    (f : A → Y → ℂ) (hf : ∀ a, Integrable (f a) μ) :
    (∫ x, 𝔼 a, f a x ∂μ) = 𝔼 a, ∫ x, f a x ∂μ := by
  simp only [Fintype.expect_eq_sum_div_card]
  rw [integral_div,integral_finsetSum _ (fun a _ => hf a)]

variable [MeasurableSpace X] [MeasurableAdd₂ X]
variable (m : Measure X) [IsProbabilityMeasure m]
variable (i : Torus t →+ X) (b : H →+ X) (u : Args J X)
  (E : Args J H → Prop) (γ : Args J H → Z t) (D : X → X → ℂ)
variable (F : Args J X → X → ℂ)

def term (a : Args J H) (v : Torus t) (x : X) : ℂ :=
  mixedR J E γ (fun _ => 1) v a * conj (Gowers.delta (i v) (F (chunk b u a)) x)

theorem term_meas (hi : Measurable i) (hF : Family F) (a : Args J H) :
    Measurable (Function.uncurry (term i b u E γ F a)) := by
  have hf : Measurable (F (chunk b u a)) := hF.meas.of_uncurry_left
  have hr : Measurable (fun p : Torus t × X => mixedR J E γ (fun _ => 1) p.1 a) := by
    unfold mixedR
    split
    · exact measurable_const.mul (Complex.continuous_conj.measurable.comp
        ((mFourier (γ a)).continuous.measurable.comp measurable_fst))
    · exact measurable_const
  exact hr.mul (Complex.continuous_conj.measurable.comp
    ((hf.comp measurable_snd).mul (Complex.continuous_conj.measurable.comp
      (hf.comp (measurable_snd.add (hi.comp measurable_fst))))))

omit [MeasurableSpace X] [MeasurableAdd₂ X] in
theorem term_bound (hb : ∀ a x, ‖F a x‖ ≤ 1) (a : Args J H) (v : Torus t) (x : X) :
    ‖term i b u E γ F a v x‖ ≤ 1 := by
  rw [term,norm_mul,Complex.norm_conj,Gowers.delta,norm_mul,Complex.norm_conj]
  exact mul_le_one₀ (Mixed.mixedR_unit J E γ _ (by simp) v a) (by positivity)
    (mul_le_one₀ (hb _ _) (norm_nonneg _) (hb _ _))

theorem term_integrable (hi : Measurable i) (hF : Family F) (a : Args J H) :
    Integrable (Function.uncurry (term i b u E γ F a)) ((haar t).prod m) :=
  Integrable.of_bound (term_meas i b u E γ F hi hF a).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p => term_bound i b u E γ F hF.unit a p.1 p.2)

variable [Fintype H] [m.IsAddLeftInvariant]

theorem base_mean (hi : Measurable i) (hF : Family F)
    (ht : ∀ a v x, Gowers.delta v (F a) x = derivs (D v) a x)
    (v : Torus t) :
    (∫ x, value i b u E γ D x v ∂m) = 𝔼 a, ∫ x, term i b u E γ F a v x ∂m := by
  let p := fun (a : Args J H) (y : H) (x : X) => term i b u E γ F a v (b y + x)
  have he (x) : value i b u E γ D x v = 𝔼 a, 𝔼 y, p a y x := by
    unfold value Gowers.form
    refine expect_congr rfl fun a _ => expect_congr rfl fun y _ => ?_
    rw [test_prod i b u D ht,add_comm x (b y)]
    rfl
  have hp (a y) : Integrable (p a y) m := by
    have h : Integrable (term i b u E γ F a v) m :=
      Integrable.of_bound (term_meas i b u E γ F hi hF a).of_uncurry_left.aestronglyMeasurable 1
        (Filter.Eventually.of_forall (term_bound i b u E γ F hF.unit a v))
    exact h.comp_add_left (b y)
  have hq (a) : Integrable (fun x => 𝔼 y, p a y x) m := by
    simp only [Fintype.expect_eq_sum_div_card]
    exact (integrable_finsetSum _ (fun y _ => hp a y)).div_const _
  simp_rw [he]
  rw [integral_expect _ hq]
  refine expect_congr rfl fun a _ => ?_
  rw [integral_expect (p a) (hp a)]
  simp only [p,integral_add_left_eq_self,Fintype.expect_const]

theorem total_mean (hi : Measurable i) (hF : Family F)
    (ht : ∀ a v x, Gowers.delta v (F a) x = derivs (D v) a x)
    (hc : ∀ a, (power m i (F (chunk b u a)) (γ a) : ℂ) =
      ∫ v, conj (mFourier (γ a) v) *
        (∫ x, conj (Gowers.delta (i v) (F (chunk b u a)) x) ∂m) ∂haar t) :
    (∫ v, ∫ x, value i b u E γ D x v ∂m ∂haar t) =
      𝔼 a, if E a then (power m i (F (chunk b u a)) (γ a):ℂ) else 0 := by
  simp_rw [base_mean m i b u E γ D F hi hF ht]
  rw [integral_expect (fun a v => ∫ x, term i b u E γ F a v x ∂m)
    (fun a => (term_integrable m i b u E γ F hi hF a).integral_prod_left)]
  refine expect_congr rfl fun a _ => ?_
  by_cases h : E a
  · simp only [term,mixedR,h,if_true,one_mul,integral_const_mul,hc]
  · simp [term,mixedR,h]

#print axioms total_mean
end GridTest
end Cyclic.Orders.Toral
end
