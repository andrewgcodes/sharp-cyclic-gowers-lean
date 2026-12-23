import SharpGowersOverlapAverage

/-! The squared modulus of a matrix coefficient is a matrix coefficient
on the tensor square. This turns the coset bound into Cauchy–Schwarz. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal ComplexConjugate
namespace Cyclic.Sharp.Overlap
set_option autoImplicit false

variable {E : Type} [MeasurableSpace E] [AddCommGroup E] [MeasurableAdd₂ E]
variable {m : Measure E} {F : E → ℂ} {K : E → E → ℂ} {B : Set E}

variable {T : Type} [MeasurableSpace T] [AddCommGroup T] [MeasurableAdd₂ T] {ν : Measure T}
variable [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant] [SFinite m] [m.IsAddLeftInvariant]
variable {σ : T →+ E} {g : E → ℂ}

def tensor (g : E → ℂ) (q : E × E) := g q.1 * conj (g q.2)

omit [MeasurableAdd₂ E] [AddCommGroup E] in
theorem tensor_meas (hg : Measurable g) : Measurable (tensor g) := by
  unfold tensor
  fun_prop

omit [MeasurableAdd₂ E] [AddCommGroup E] [SFinite m] [m.IsAddLeftInvariant] in
theorem tensor_square (hi : Integrable (fun x => ‖g x‖^2) m) :
    Integrable (fun q => ‖tensor g q‖^2) (m.prod m) := by
  simp only [tensor,norm_mul,Complex.norm_conj,mul_pow]
  exact hi.mul_prod hi

omit [MeasurableAdd₂ E] [m.IsAddLeftInvariant] in
theorem tensor_ac (m : Measure E) [SFinite m] (g : E → ℂ) (a : E) :
    ac (m.prod m) (tensor g) (a,a) = (↑(‖ac m g a‖^2) : ℂ) := by
  have he (q : E × E) : tensor g q * conj (tensor g (q + (a,a))) =
      (g q.1 * conj (g (q.1+a))) * conj (g q.2 * conj (g (q.2+a))) := by
    simp only [tensor, Prod.fst_add,Prod.snd_add,map_mul]; ring
  unfold ac
  simp only [he]
  rw [integral_prod_mul (fun x => g x * conj (g (x+a)))
    (fun x => conj (g x * conj (g (x+a)))),integral_conj,Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

omit [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant] [MeasurableAdd₂ T] [AddCommGroup T] in
theorem mean_nonneg_norm_sq (f : T → ℂ) :
    ‖∫ t, (↑(‖f t‖ ^ 2) : ℂ) ∂ν‖ = ∫ t, ‖f t‖ ^ 2 ∂ν := by
  rw [integral_complex_ofReal,Complex.norm_real,Real.norm_of_nonneg]
  exact integral_nonneg fun _ => sq_nonneg _

theorem tensor_max (hσ : Measurable σ) (hg : Measurable g)
    (hi : Integrable (fun x => ‖g x‖^2) m) (y : E) :
    (∫ t, ‖ac m g (y+σ t)‖^2 ∂ν) ≤ ∫ t, ‖ac m g (σ t)‖^2 ∂ν := by
  let _ : MeasurableAdd₂ (E × E) := ⟨(measurable_fst.fst.add measurable_snd.fst).prodMk
    (measurable_fst.snd.add measurable_snd.snd)⟩
  let e : T →+ E × E := σ.prod σ
  have he : Measurable e := hσ.prodMk hσ
  have h := project_max (ν := ν) he (tensor_meas hg) (tensor_square hi) (y,y)
  change ‖∫ t, ac (m.prod m) (tensor g) (y+σ t,y+σ t) ∂ν‖ ≤
    ‖∫ t, ac (m.prod m) (tensor g) (σ t,σ t) ∂ν‖ at h
  simp only [tensor_ac] at h
  rw [mean_nonneg_norm_sq (fun t => ac m g (y+σ t)),
    mean_nonneg_norm_sq (fun t => ac m g (σ t))] at h
  exact h

omit [SFinite m] in
theorem ac_ae {g' : E → ℂ} (he : g =ᵐ[m] g') : ac m g = ac m g' := by
  funext z
  have ht := (measurePreserving_add_left m z).quasiMeasurePreserving.ae_eq_comp he
  apply integral_congr_ae
  filter_upwards [he,ht] with x hx hx'
  simp only [Function.comp_apply] at hx'
  simp only [hx,add_comm x z,hx']

theorem coset_max (hσ : Measurable σ) (hg : MemLp g 2 m) (y : E) :
    (∫ t, ‖ac m g (y+σ t)‖^2 ∂ν) ≤ ∫ t, ‖ac m g (σ t)‖^2 ∂ν := by
  have he := hg.aestronglyMeasurable.ae_eq_mk
  have h' := (memLp_congr_ae he).mp hg
  rw [ac_ae he]
  exact tensor_max hσ hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    ((memLp_two_iff_integrable_sq_norm h'.aestronglyMeasurable).mp h') y

#print axioms tensor_ac
#print axioms coset_max
end Cyclic.Sharp.Overlap
