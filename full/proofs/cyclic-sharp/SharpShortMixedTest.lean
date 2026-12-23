import SharpShortTranslate

/-! The mixed square integral in translated coordinates. Each slot
absorbs its own translate, leaving the twisted character unchanged. -/

noncomputable section
namespace Cyclic.Sharp.Mesh
open MeasureTheory UnitAddTorus Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {d t : ℕ} {E : TorusPair d → Prop} {γ : TorusPair d → Z t}
    {ψ : TorusPair d → ℂ} {F : Torus t → Gowers.Slots 2 → Torus d → ℂ}

def test (E : TorusPair d → Prop) (γ : TorusPair d → Z t) (ψ : TorusPair d → ℂ)
    (F : Torus t → Gowers.Slots 2 → Torus d → ℂ) (z : Torus t) (u : CubeArgs 2 d) :=
  mixedTest E γ ψ F z u.1 u.2

lemma character_measurable (t : ℕ) : Measurable (fun x : Z t × Torus t => mFourier x.1 x.2) :=
  measurable_from_prod_countable_right (fun m => (mFourier m).continuous.measurable)

lemma meas_pair_eval {X A B : Type} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace B]
    (g : A → B → ℂ) (f : X → A) (h : X → B)
    (hg : Measurable (fun m : A × B => g m.1 m.2)) (hf : Measurable f) (hh : Measurable h) :
    Measurable (fun x => g (f x) (h x)) := hg.comp (hf.prodMk hh)

lemma frequency_measurable {X : Type} [MeasurableSpace X] (a : X → TorusPair d) (z : X → Torus t)
    (ha : Measurable a) (hz : Measurable z) (hγ : Measurable γ) :
    Measurable (fun x => mFourier (γ (a x)) (z x)) :=
  meas_pair_eval (fun y : Z t => fun x : Torus t => mFourier y x) (γ ∘ a) z (character_measurable t) (hγ.comp ha) hz

lemma amplitude_measurable {X : Type} [MeasurableSpace X] (a : X → TorusPair d) (z : X → Torus t)
    (ha : Measurable a) (hz : Measurable z) (hγ : Measurable γ) (hψ : Measurable ψ) :
    Measurable (fun x => ψ (a x) * conj (mFourier (γ (a x)) (z x))) :=
  (hψ.comp ha).mul (Complex.continuous_conj.measurable.comp (frequency_measurable a z ha hz hγ))

lemma mixedR_aux {X : Type} [MeasurableSpace X] (a : X → TorusPair d) (z : X → Torus t)
    (ha : Measurable a) (hz : Measurable z)
    (hE : MeasurableSet {a | E a}) (hγ : Measurable γ)
    (hψ : Measurable ψ) : Measurable (fun x => mixedR E γ ψ (z x) (a x)) := by
  have h : MeasurableSet {x | E (a x)} := ha hE
  exact Measurable.ite (p := fun x => E (a x)) h (amplitude_measurable a z ha hz hγ hψ) measurable_const

lemma mixedR_measurable (hE : MeasurableSet {a | E a}) (hγ : Measurable γ)
    (hψ : Measurable ψ) :
    Measurable (fun x : Torus t × CubeArgs 2 d => mixedR E γ ψ x.1 x.2.1) :=
  mixedR_aux (fun x : Torus t × CubeArgs 2 d => x.2.1) Prod.fst measurable_snd.fst
    measurable_fst hE hγ hψ

lemma test_measurable (hE : MeasurableSet {a | E a}) (hγ : Measurable γ)
    (hψ : Measurable ψ) (hF : ∀ w, Measurable fun zx : Torus t × Torus d => F zx.1 w zx.2) :
    Measurable (Function.uncurry (test E γ ψ F)) := by
  unfold Function.uncurry test mixedTest
  apply (mixedR_measurable hE hγ hψ).mul
  apply Finset.measurable_prod
  intro w _
  exact (hF w).comp (measurable_fst.prodMk
    ((vertex_continuous (d := d) w).measurable.comp measurable_snd))

lemma test_bound (E : TorusPair d → Prop) (γ : TorusPair d → Z t)
    (hψ : ∀ a, ‖ψ a‖ ≤ 1) (hF : ∀ z w x, ‖F z w x‖ ≤ 1)
    (z : Torus t) (u : CubeArgs 2 d) : ‖test E γ ψ F z u‖ ≤ 1 := by
  rw [test,mixedTest,norm_mul,norm_prod]
  refine mul_le_one₀ ?_ (prod_nonneg (fun _ _ => norm_nonneg _))
    (prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hF _ _ _))
  unfold mixedR
  split
  · rw [norm_mul,Complex.norm_conj]
    exact mul_le_one₀ (hψ _) (norm_nonneg _)
      (((mFourier _).norm_coe_le_norm _).trans_eq mFourier_norm)
  · simp

lemma test_integral (h : Measurable (Function.uncurry (test E γ ψ F)))
    (hb : ∀ z u, ‖test E γ ψ F z u‖ ≤ 1) (z : Torus t) :
    (∫ u, test E γ ψ F z u ∂cubeMeasure 2 d) =
      ∫ a, ∫ x, mixedTest E γ ψ F z a x ∂haar d ∂steps 2 d := by
  have hm : Measurable (test E γ ψ F z) := h.comp (measurable_const.prodMk measurable_id)
  have hi : Integrable (test E γ ψ F z) (cubeMeasure 2 d) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall (hb z))
  exact integral_prod _ hi

variable {p : ℕ} [NeZero p]

def translateSlots (p : ℕ) [NeZero p] (u : CubeArgs 2 d)
    (F : Torus t → Gowers.Slots 2 → Torus d → ℂ)
    (z : Torus t) (w : Gowers.Slots 2) (x : Grid p d) :=
  F z w (u.2 + Gowers.dot w u.1 + embed p d x)

lemma shift_slot (u : CubeArgs 2 d) (a : GridPair p d) (x : Grid p d) (w : Gowers.Slots 2) :
    u.2 + embed p d x + Gowers.dot w (shifted p u a) =
      u.2 + Gowers.dot w u.1 + embed p d (x + Gowers.dot w a) := by
  simp only [Gowers.dot,shifted,sum_add_distrib,map_add,map_sum]
  abel

lemma test_grid (p : ℕ) [NeZero p] (u : CubeArgs 2 d)
    (E : TorusPair d → Prop) (γ : TorusPair d → Z t) (ψ : TorusPair d → ℂ)
    (F : Torus t → Gowers.Slots 2 → Torus d → ℂ) (z : Torus t) :
    avg p (test E γ ψ F z) u = Gowers.form
      (mixedR (E ∘ shifted p u) (γ ∘ shifted p u) (ψ ∘ shifted p u) z)
      (translateSlots p u F z) := by
  rw [avg,Gowers.expect_prod,Gowers.form]
  apply expect_congr rfl
  intro a _
  apply expect_congr rfl
  intro x _
  change mixedR E γ ψ z (shifted p u a) *
    (∏ w, F z w (u.2+embed p d x+Gowers.dot w (shifted p u a))) = _
  simp_rw [shift_slot]
  rfl

#print axioms test_measurable
#print axioms test_grid
end Cyclic.Sharp.Mesh
end
