import OrdersDescentDual

/-! Bessel and Fourier mass stability for arbitrary compact abelian groups. -/
noncomputable section
namespace Cyclic.Orders.Toral
open MeasureTheory Sharp Finset
open scoped Classical BigOperators ComplexConjugate InnerProductSpace
set_option autoImplicit false

variable {X : Type} [AddCommGroup X] [TopologicalSpace X]

lemma charValue_add (χ : chars X) (x y : X) :
    charValue χ (x+y) = charValue χ x * charValue χ y := by
  rw [charValue, map_add, AddCircle.toCircle_add, Circle.coe_mul]
  rfl

lemma charValue_diag (χ : chars X) (x : X) :
    charValue χ x * conj (charValue χ x) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, charValue_norm]; norm_num

namespace Dual
variable [MeasurableSpace X] [BorelSpace X] (m : Measure X) [IsProbabilityMeasure m]
variable [CompactSpace X]

def vec (χ : chars X) : Lp ℂ 2 m :=
  ContinuousMap.toLp 2 m ℂ (⟨charValue χ, charValue_cont _⟩ : C(X,ℂ))

lemma vec_ae (χ : chars X) : vec m χ =ᵐ[m] charValue χ :=
  ContinuousMap.coeFn_toLp m _

variable {f g : X → ℂ}

lemma inner_coeff (hf : MemLp f 2 m) (χ : chars X) :
    ⟪vec m χ, hf.toLp f⟫_ℂ = coeff m f χ := by
  rw [L2.inner_def, coeff]
  refine integral_congr_ae ?_
  filter_upwards [vec_ae m χ, hf.coeFn_toLp] with x hx hfx
  rw [hx,hfx,RCLike.inner_apply]

omit [CompactSpace X] [AddCommGroup X] [TopologicalSpace X] [BorelSpace X]
  [IsProbabilityMeasure m] in
lemma norm_toLp (hf : MemLp f 2 m) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂m := by
  apply Complex.ofReal_injective
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hf.toLp f)
  rw [L2.inner_def] at h
  rw [Complex.ofReal_pow, ← integral_complex_ofReal]
  refine h.symm.trans (integral_congr_ae ?_)
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]

variable [MeasurableAdd X] [m.IsAddLeftInvariant]

theorem orthogonal : Orthonormal ℂ (vec m) := by
  rw [orthonormal_iff_ite]
  intro χ ψ
  rw [L2.inner_def]
  have he : (∫ x, ⟪vec m χ x,vec m ψ x⟫_ℂ ∂m) =
      ∫ x, charValue ψ x * conj (charValue χ x) ∂m := by
    apply integral_congr_ae
    filter_upwards [vec_ae m χ, vec_ae m ψ] with x hx hy
    rw [hx, hy, RCLike.inner_apply]
  rw [he]
  split
  next hh => subst ψ; simp [charValue_diag]
  next hh =>
    obtain ⟨x,hx⟩ : ∃ x, χ x ≠ ψ x := by
      by_contra! he
      exact hh (DFunLike.ext _ _ he)
    refine haar_char_zero m _ (fun a b => ?_) (x := x) ?_
    · rw [charValue_add, charValue_add, map_mul]; ring
    · intro heq
      have hn : conj (charValue χ x) ≠ 0 := by
        rw [ne_eq, map_eq_zero]
        exact norm_ne_zero_iff.mp (by rw [charValue_norm]; norm_num)
      exact hx (charValue_inj (mul_right_cancel₀ hn ((charValue_diag χ x).trans heq.symm)))

theorem bessel (hf : MemLp f 2 m) (S : Finset (chars X)) :
    ∑ χ ∈ S, ‖coeff m f χ‖^2 ≤ ∫ x, ‖f x‖ ^ 2 ∂m := by
  simpa only [inner_coeff, norm_toLp] using
    (orthogonal m).sum_inner_products_le (s := S) (hf.toLp f)

theorem coeff_sum (hf : MemLp f 2 m) :
    Summable (fun χ => ‖coeff m f χ‖^2) := by
  simpa only [inner_coeff] using (orthogonal m).inner_products_summable (hf.toLp f)

omit [CompactSpace X] [MeasurableAdd X] [m.IsAddLeftInvariant] in
lemma coeff_subtract (hf : MemLp f 2 m) (hg : MemLp g 2 m) (χ : chars X) :
    coeff m (g-f) χ = coeff m g χ - coeff m f χ := by
  have hi {u : X → ℂ} (hu : MemLp u 2 m) :
      Integrable (fun x => u x * conj (charValue χ x)) m := by
    apply (hu.integrable (by norm_num)).mul_bdd
      (Complex.continuous_conj.comp (charValue_cont χ)).aestronglyMeasurable
      (c := 1)
    exact Filter.Eventually.of_forall fun x => by rw [Function.comp_apply, Complex.norm_conj, charValue_norm]
  simp only [coeff, Pi.sub_apply, sub_mul]
  exact integral_sub (hi hg) (hi hf)

theorem stable (hf : MemLp f 2 m) (hg : MemLp g 2 m) (S : Finset (chars X)) :
    ∑ χ ∈ S, ‖coeff m g χ‖ ^ 2 ≤ 2 * (∑ χ ∈ S, ‖coeff m f χ‖^2) +
      2 * ∫ x, ‖g x - f x‖ ^ 2 ∂m := by
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (bessel m (hg.sub hf) S) (by norm_num)))
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro χ _
  rw [coeff_subtract m hf hg]
  have hh := norm_sub_le_norm_sub_add_norm_sub (coeff m g χ) (coeff m f χ) 0
  simp only [sub_zero] at hh
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hh 2,
    sq_nonneg (‖coeff m g χ - coeff m f χ‖ - ‖coeff m f χ‖)]

#print axioms stable
#print axioms coeff_sum
end Dual
end Cyclic.Orders.Toral
end
