import SharpPartnersConcentrationZip

noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical ENNReal
namespace Cyclic.Sharp.Star
open Euclid (Four Three Coupling omit1 omit2 omit3 omit4)
set_option autoImplicit false

variable {H : Type}

def starProd (P : Vertex → H → ℝ) (j : Vertex) (u : Param H) :=
  P j u.1 * (P (flip1 j) u.2.1 * (P (flip2 j) u.2.2.1 *
    (P (flip3 j) u.2.2.2.1 * P (flip4 j) u.2.2.2.2)))

lemma starProd_nn {P : Vertex → H → ℝ} (h : ∀ j x, 0 ≤ P j x) (j : Vertex) (u : Param H) :
    0 ≤ starProd P j u :=
  mul_nonneg (h _ _) (mul_nonneg (h _ _) (mul_nonneg (h _ _) (mul_nonneg (h _ _) (h _ _))))

lemma starProd_total (P : Vertex → H → ℝ) (u : Vertex → H) :
    (∏ j, P j (u j) * (P (flip1 j) (u (flip1 j)) * (P (flip2 j) (u (flip2 j)) *
      (P (flip3 j) (u (flip3 j)) * P (flip4 j) (u (flip4 j)))))) =
    (∏ j, P j (u j))^5 := by
  simp only [prod_mul_distrib]
  rw [flip1.prod_comp (fun j => P j (u j)),flip2.prod_comp (fun j => P j (u j)),
    flip3.prod_comp (fun j => P j (u j)),flip4.prod_comp (fun j => P j (u j))]
  ring

lemma weight_rearrange {H : Type} [AddCommGroup H] {P : Vertex → H → ℝ}
    (hn : ∀ j x, 0 ≤ P j x) (z : Param H) :
    (∏ j, starProd P j (coords j z)) ^ (1/16:ℝ) =
      ∏ j, (P j (point j z)) ^ (5/16:ℝ) := by
  have h (j : Vertex) (_ : j ∈ univ) := hn j (point j z)
  simp only [starProd,neighbours]
  rw [starProd_total P (fun j => point j z),← Real.rpow_natCast_mul (prod_nonneg h),
    Real.finsetProd_rpow _ _ h]
  norm_num

variable [MeasurableSpace H] {τ : Measure H} [SFinite τ] {P : Vertex → H → ℝ}

lemma array_integral (τ : Measure H) [SFinite τ] (P : Vertex → H → ℝ) (j : Vertex) :
    (∫ z, starProd P j z ∂law τ) =
      (∫ x, P j x ∂τ) * ((∫ x, P (flip1 j) x ∂τ) * ((∫ x, P (flip2 j) x ∂τ) *
        ((∫ x, P (flip3 j) x ∂τ) * (∫ x, P (flip4 j) x ∂τ)))) := by
  simp only [← integral_prod_mul]
  rfl

omit [SFinite τ] in
lemma array_integrable (hi : ∀ j, Integrable (P j) τ) (j : Vertex) :
    Integrable (starProd P j) (law τ) :=
  (hi j).mul_prod ((hi _).mul_prod ((hi _).mul_prod ((hi _).mul_prod (hi _))))

variable [AddCommGroup H] [MeasurableAdd₂ H] [MeasurableNeg H] [τ.IsAddLeftInvariant]

lemma starProd_measure (hm : ∀ j, Measurable (P j)) (hi : ∀ j, Integrable (P j) τ)
    (hn : ∀ j x, 0 ≤ P j x) (j : Vertex) :
    (∫⁻ z, ENNReal.ofReal (starProd P j (coords j z)) ∂law τ) =
      ENNReal.ofReal (∫ z, starProd P j z ∂law τ) := by
  have h : Measurable (starProd P j) := by unfold starProd; fun_prop
  rw [(coords_preserving τ j).lintegral_comp h.ennreal_ofReal]
  exact (ofReal_integral_eq_lintegral_ofReal (array_integrable hi j)
    (ae_of_all _ (starProd_nn hn j))).symm

/-- Star Hölder with sixteen different input densities. This form is
needed when the active coordinates are fixed and only the passive
directions are integrated. The individual masses need not be ≤ 1. -/
theorem varying_holder (hm : ∀ j, Measurable (P j)) (hi : ∀ j, Integrable (P j) τ)
    (hn : ∀ j x, 0 ≤ P j x) :
    (∫⁻ z, ENNReal.ofReal (∏ j, (P j (point j z))^(5/16:ℝ)) ∂law τ) ≤
      ENNReal.ofReal (∏ j, (∫ x, P j x ∂τ) ^ (5/16:ℝ)) := by
  let Q := fun j z => ENNReal.ofReal (starProd P j (coords j z))
  have hQ (j) (_ : j ∈ univ) : AEMeasurable (Q j) (law τ) := by
    have h : Measurable (starProd P j) := by unfold starProd; fun_prop
    exact (h.comp (measurable_coords _)).ennreal_ofReal.aemeasurable
  apply le_trans _ ((ENNReal.lintegral_prod_norm_pow_le univ hQ (p := fun _ => 1/16)
    (by rw [sum_const,card_univ,card_vertex]; norm_num) (by intros; norm_num)).trans_eq ?_)
  · apply lintegral_mono
    intro z
    have h (j) (_ : j ∈ univ) := starProd_nn hn j (coords j z)
    dsimp only
    rw [← weight_rearrange hn,← ENNReal.ofReal_rpow_of_nonneg (prod_nonneg h) (by norm_num),
      ENNReal.ofReal_prod_of_nonneg h,ENNReal.prod_rpow_of_nonneg (by norm_num)]
  · have h (j) (_ : j ∈ univ) : 0 ≤ ∫ z, starProd P j z ∂law τ :=
      integral_nonneg (starProd_nn hn j)
    have h₁ (j) (_ : j ∈ univ) : 0 ≤ ∫ x, P j x ∂τ := integral_nonneg (hn _)
    simp only [Q,starProd_measure hm hi hn]
    rw [ENNReal.prod_rpow_of_nonneg (by norm_num),← ENNReal.ofReal_prod_of_nonneg h,
      ENNReal.ofReal_rpow_of_nonneg (prod_nonneg h) (by norm_num)]
    simp_rw [array_integral]
    rw [starProd_total (fun j (_ : Unit) => ∫ x, P j x ∂τ) (fun _ => ()),
      ← Real.rpow_natCast_mul (prod_nonneg h₁),Real.finsetProd_rpow _ _ h₁]
    norm_num

#print axioms varying_holder

end Cyclic.Sharp.Star
end
