import SharpDenomLastDefs

/-! On an abelian Haar space any three vertices of a parallelogram
are independent, with product Haar measure. No compactness is used. -/

noncomputable section
namespace Cyclic.Sharp.Last
open MeasureTheory MeasureTheory.Measure
open scoped Classical BigOperators ENNReal
set_option autoImplicit false
variable {E : Type} [AddCommGroup E] [MeasurableSpace E] {r : ℕ}

variable [MeasurableAdd₂ E] (m : Measure E) [SigmaFinite m] [m.IsAddLeftInvariant]
variable {f g k : E → ℝ≥0∞}

omit [SigmaFinite m] in
private theorem separate (hf : Measurable f) (hg : Measurable g) (hk : Measurable k) (a : E → E → E) :
    (∫⁻ x, ∫⁻ u, ∫⁻ v, f x * g (x+u) * k (a x u + v) ∂m ∂m ∂m) =
    (∫⁻ x, f x ∂m) * (∫⁻ x, g x ∂m) * (∫⁻ x, k x ∂m) := by
  have h (x u : E) : (∫⁻ v, f x * g (x+u) * k (a x u + v) ∂m) =
      f x * g (x+u) * (∫⁻ x, k x ∂m) := by
    rw [lintegral_const_mul _ (by fun_prop),
      lintegral_add_left_eq_self]
  have hh (x : E) : (∫⁻ u, f x * g (x+u) * (∫⁻ x, k x ∂m) ∂m) =
      f x * (∫⁻ x, g x ∂m) * (∫⁻ x, k x ∂m) := by
    have hgm : Measurable (fun u => g (x+u)) := hg.comp (measurable_const.add measurable_id)
    rw [lintegral_mul_const _ (by fun_prop),
      lintegral_const_mul _ hgm,lintegral_add_left_eq_self]
  simp only [h,hh]
  rw [lintegral_mul_const _ (by fun_prop),lintegral_mul_const _ hf]

theorem triple4 (hf : Measurable f) (hg : Measurable g) (hk : Measurable k) :
    (∫⁻ z : (E × E) × E, f z.2 * g (z.2+z.1.1) * k (z.2+z.1.2) ∂(m.prod m).prod m) =
    (∫⁻ x, f x ∂m) * (∫⁻ x, g x ∂m) * (∫⁻ x, k x ∂m) := by
  rw [lintegral_prod_symm _ (by fun_prop)]
  refine Eq.trans ?_ (separate (f := f) m hf hg hk (fun x _ => x))
  apply lintegral_congr
  intro x
  exact lintegral_prod _ (by fun_prop)

theorem triple3 (hf : Measurable f) (hg : Measurable g) (hk : Measurable k) :
    (∫⁻ z : (E × E) × E, f z.2 * g (z.2+z.1.1) * k (z.2+z.1.1+z.1.2) ∂(m.prod m).prod m) =
    (∫⁻ x, f x ∂m) * (∫⁻ x, g x ∂m) * (∫⁻ x, k x ∂m) := by
  rw [lintegral_prod_symm _ (by fun_prop)]
  refine Eq.trans ?_ (separate (f := f) m hf hg hk (fun x u => x+u))
  apply lintegral_congr
  intro x
  exact lintegral_prod _ (by fun_prop)

theorem triple2 (hf : Measurable f) (hg : Measurable g) (hk : Measurable k) :
    (∫⁻ z : (E × E) × E, f z.2 * g (z.2+z.1.2) * k (z.2+z.1.1+z.1.2) ∂(m.prod m).prod m) =
    (∫⁻ x, f x ∂m) * (∫⁻ x, g x ∂m) * (∫⁻ x, k x ∂m) := by
  rw [lintegral_prod_symm _ (by fun_prop)]
  refine Eq.trans ?_ (separate (f := f) m hf hg hk (fun x u => x+u))
  apply lintegral_congr
  intro x
  rw [lintegral_prod_symm _ (by fun_prop)]
  apply lintegral_congr
  intro u
  apply lintegral_congr
  intro v
  dsimp
  rw [add_right_comm x v u]

variable [MeasurableNeg E] [m.IsNegInvariant]

theorem triple1 (hf : Measurable f) (hg : Measurable g) (hk : Measurable k) :
    (∫⁻ z : (E × E) × E, f (z.2+z.1.1) * g (z.2+z.1.2) * k (z.2+z.1.1+z.1.2)
      ∂(m.prod m).prod m) =
    (∫⁻ x, f x ∂m) * (∫⁻ x, g x ∂m) * (∫⁻ x, k x ∂m) := by
  let F := fun z : (E × E) × E => k z.2 * g (z.2-z.1.1) * f (z.2-z.1.2)
  have he : (∫⁻ z, F z ∂(m.prod m).prod m) =
      (∫⁻ x, f x ∂m) * (∫⁻ x, g x ∂m) * (∫⁻ x, k x ∂m) := by
    unfold F
    rw [lintegral_prod_symm _ (by fun_prop)]
    have h (x : E) : (∫⁻ u : E × E, k x * g (x-u.1) * f (x-u.2) ∂m.prod m) =
        k x * (∫⁻ u, g u ∂m) * (∫⁻ u, f u ∂m) := by
      rw [lintegral_prod _ (by fun_prop)]
      dsimp
      have hs (u : E) : (∫⁻ v, k x * g (x-u) * f (x-v) ∂m) =
          k x * g (x-u) * (∫⁻ v, f v ∂m) := by
        rw [lintegral_const_mul _ (by fun_prop),lintegral_sub_left_eq_self]
      simp only [hs]
      rw [lintegral_mul_const _ (by fun_prop),lintegral_const_mul _ (by fun_prop),
        lintegral_sub_left_eq_self]
    simp only [h]
    rw [lintegral_mul_const _ (by fun_prop),lintegral_mul_const _ hk]
    ac_rfl
  refine Eq.trans ?_ he
  rw [lintegral_prod _ (by fun_prop),lintegral_prod F (by unfold F; fun_prop)]
  apply lintegral_congr
  intro u
  rw [← lintegral_add_left_eq_self (μ := m) (fun x => F (u,x)) (u.1+u.2)]
  apply lintegral_congr
  intro x
  dsimp [F]
  rw [show u.1+u.2+x-u.1 = x+u.2 by abel,show u.1+u.2+x-u.2 = x+u.1 by abel,
    show u.1+u.2+x = x+u.1+u.2 by abel]
  ac_rfl

#print axioms triple4
#print axioms triple1
end Cyclic.Sharp.Last
end
