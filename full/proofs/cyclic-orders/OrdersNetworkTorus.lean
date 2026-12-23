import OrdersNetworkNested
import OrdersNetworkSpace
import SharpGowersSectionFourier
import SharpTorus

/-! Exact Fourier mass of a primitive subtorus projection. The same
identity holds on a product when all frequencies of the second factor
are left unrestricted. -/

noncomputable section
namespace Cyclic.Orders.Toral
open MeasureTheory Finset Sharp UnitAddTorus
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {d t r : ℕ}
open Projection

namespace Projection
variable (i : Primitive d t) {f : Torus d → ℂ}

lemma mean_translate (f : Torus d → ℂ) (u : Torus t) (x : Torus d) :
    mean i.torus f (x + i.torus u) = mean i.torus f x := by
  simpa only [mean,map_add,add_assoc] using
    integral_add_left_eq_self (μ := haar t) (fun v => f (x + i.torus v)) u

lemma coeff_off (f : Torus d → ℂ) {k : Z d} (h : i.dual k ≠ 0) :
    mFourierCoeff (mean i.torus f) k = 0 := by
  let z := mFourierCoeff (mean i.torus f) k
  have he (u : Torus t) : z = z * mFourier (i.dual k) u := by
    rw [i.dual_char,← Lifted.torus_shift_coeff]
    simp_rw [mean_translate]
    rfl
  have hi := integral_congr_ae (μ := haar t)
    (f := fun _ => z) (g := fun u => z * mFourier (i.dual k) u)
    (Filter.Eventually.of_forall he)
  rw [integral_const,probReal_univ,one_smul,integral_const_mul,torus_integral_char,
    if_neg h,mul_zero] at hi
  exact hi

lemma coeff_on (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1)
    {k : Z d} (h : i.dual k = 0) :
    mFourierCoeff (mean i.torus f) k = mFourierCoeff f k := by
  apply Thick.haar_average_coeff hf hb i.torus_measurable
  intro u
  rw [← i.dual_char,h,mFourier_zero]
  rfl

end Projection

theorem energy_sum (i : Primitive d t) {f : Torus d → ℂ}
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    energy (haar d) i.torus f =
      ∑' k : {k : Z d // i.dual k = 0}, ‖mFourierCoeff f k.val‖^2 := by
  let S := {k : Z d | i.dual k = 0}
  have hl : MemLp (mean i.torus f) 2 (haar d) :=
    MemLp.of_bound (mean_meas _ i.torus_measurable hf).aestronglyMeasurable 1
      (Filter.Eventually.of_forall (mean_unit _ hb))
  have hs : Function.support (fun k => ‖mFourierCoeff (mean i.torus f) k‖^2) ⊆ S := by
    intro k hk
    by_contra he
    exact hk (by simp [coeff_off i f (k := k) he])
  refine (torus_parseval hl).tsum_eq.symm.trans
    ((tsum_subtype_eq_of_support_subset hs).symm.trans ?_)
  refine tsum_congr fun k => ?_
  rw [coeff_on i hf hb k.property]

theorem energy_mass (i : Primitive d t) {f : Torus d → ℂ}
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    energy (haar d) i.torus f = rationalMass f (space i) := by
  have he : {k : Z d | i.dual k = 0} = {k : Z d | rat k ∈ space i} :=
    Set.ext fun k => (mem_space_iff i k).symm
  rw [energy_sum i hf hb]
  exact congrArg (fun S : Set (Z d) => ∑' k : S, ‖mFourierCoeff f k.val‖^2) he

theorem prod_mass {B : Type} [AddCommGroup B] [MeasurableSpace B]
    (b : Measure B) [IsProbabilityMeasure b] (i : Primitive d t)
    {f : Torus d × B → ℂ} (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    energy ((haar d).prod b) ((AddMonoidHom.inl (Torus d) B).comp i.torus) f =
      ∫ y, rationalMass (fun x => f (x,y)) (space i) ∂b := by
  let A (x : Torus d × B) := ∫ v, f (x.1+i.torus v,x.2) ∂haar t
  have hm : Measurable A := by
    have h : Measurable (fun z : (Torus d × B) × Torus t =>
        f (z.1.1+i.torus z.2,z.1.2)) :=
      hf.comp ((measurable_fst.fst.add (i.torus_measurable.comp measurable_snd)).prodMk
        measurable_fst.snd)
    exact (h.stronglyMeasurable.integral_prod_right' (ν := haar t)).measurable
  have hi : Integrable (fun z => ‖A z‖^2) ((haar d).prod b) := by
    refine Integrable.of_bound (hm.norm.pow_const 2).aestronglyMeasurable 1 ?_
    refine Filter.Eventually.of_forall fun z => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (norm_nonneg _) (mean_unit i.torus
      (f := fun x => f (x,z.2)) (fun _ => hb _) z.1)
  have he (z : Torus d × B) (v : Torus t) :
      z + ((AddMonoidHom.inl (Torus d) B).comp i.torus) v = (z.1+i.torus v,z.2) := by
    simp [Prod.ext_iff]
  unfold energy
  simp_rw [he]
  refine (integral_prod_symm _ hi).trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  exact energy_mass i (hf.comp (measurable_id.prodMk measurable_const)) (fun _ => hb _)

#print axioms energy_sum
#print axioms energy_mass
#print axioms prod_mass
end Cyclic.Orders.Toral
end
