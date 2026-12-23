import OrdersPartnersConditionalMean

noncomputable section
namespace Cyclic.Orders.Nil
open MeasureTheory Filter Topology
open scoped Classical BigOperators ComplexConjugate ENNReal
set_option autoImplicit false

variable {d : ℕ} {G : Model d} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
variable {μ : Measure X} {π : X → G.Space} {F : X → ℂ} {B B' : G.Readout}

lemma Model.pairing_unique (h : ∀ A : G.Readout, G.pairing A B = G.pairing A B') :
    B = B' := by
  let _ := G.open_haar
  let D := B - B'
  have hi (C : G.Readout) : Integrable (fun x => D x * conj (C x)) G.haar :=
    (D.continuous.mul (Complex.continuous_conj.comp C.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hz : (∫ x, D x * conj (D x) ∂G.haar) = 0 := by
    have he (x) : D x * conj (D x) = D x * conj (B x) - D x * conj (B' x) := by
      rw [← mul_sub,← map_sub]
      rfl
    simp_rw [he]
    rw [integral_sub (hi B) (hi B')]
    exact sub_eq_zero.mpr (h D)
  simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,integral_complex_ofReal,
    Complex.ofReal_eq_zero] at hz
  have ht : (fun x => ‖D x‖^2) =ᵐ[G.haar] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
      ((D.continuous.norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))).mp hz
  apply ContinuousMap.ext
  exact congrFun ((Continuous.ae_eq_iff_eq G.haar B.continuous B'.continuous).mp
    (ht.mono fun x hx => sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hx))))

namespace Conditional

omit [TopologicalSpace X] in
theorem unique (h : Conditional G μ π F B) (h' : Conditional G μ π F B') : B = B' :=
  Model.pairing_unique fun A => (h A).trans (h' A).symm

omit [TopologicalSpace X] in
theorem scale (h : Conditional G μ π F B) (c : ℂ) :
    Conditional G μ π (fun x => c * F x) (c • B) := by
  intro A
  have he (x y : ℂ) : x * conj (c*y) = conj c * (x * conj y) := by rw [map_mul]; ring
  simp only [Model.pairing,ContinuousMap.smul_apply,smul_eq_mul,he,integral_const_mul]
  exact congrArg (conj c * ·) (h A)

def shift (v : Vec d) (B : G.Readout) : G.Readout :=
  ⟨fun y => B (G.leftAction v y),B.continuous.comp (G.continuous_leftAction v)⟩

variable [BorelSpace X]

theorem translate (h : Conditional G μ π F B) (hπ : Continuous π) (hf : Continuous F)
    {U : X → X} (hu : MeasurePreserving U μ μ) (v : Vec d)
    (he : ∀ x, π (U x) = G.leftAction v (π x)) :
    Conditional G μ π (F ∘ U) (shift v B) := by
  intro A
  let C := shift (G.inv v) A
  have hy : Measurable (fun y => C y * conj (B y)) :=
    (C.continuous.mul (Complex.continuous_conj.comp B.continuous)).measurable
  have hx : Measurable (fun x => C (π x) * conj (F x)) :=
    ((C.continuous.comp hπ).mul (Complex.continuous_conj.comp hf)).measurable
  have hmy := G.haar_invariant v
  have h₁ := integral_map (μ := G.haar) hmy.measurable.aemeasurable hy.aestronglyMeasurable
  have h₂ := integral_map (μ := μ) hu.measurable.aemeasurable hx.aestronglyMeasurable
  rw [hmy.map_eq] at h₁
  rw [hu.map_eq] at h₂
  have hC (y) : C (G.leftAction v y) = A y := congrArg A (G.action_inv_left v y)
  simp only [he,hC] at h₁ h₂
  exact h₁.symm.trans ((h C).trans h₂)

theorem transform (h : Conditional G μ π F B) (hπ : Continuous π) (hf : Continuous F)
    {U : X → X} (hu : MeasurePreserving U μ μ) (v : Vec d)
    (he : ∀ x, π (U x) = G.leftAction v (π x))
    {c : ℂ} (hc : ∀ x, F (U x) = c * F x) (y : G.Space) :
    B (G.leftAction v y) = c * B y := by
  have ht := h.translate hπ hf hu v he
  rw [show F ∘ U = fun x => c * F x from funext hc] at ht
  exact DFunLike.congr_fun (ht.unique (h.scale c)) y

#print axioms unique
#print axioms translate
#print axioms transform
end Conditional

end Cyclic.Orders.Nil
end
