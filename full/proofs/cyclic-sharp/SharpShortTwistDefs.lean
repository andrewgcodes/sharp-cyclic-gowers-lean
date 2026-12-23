import SharpShortThickPopular
import SharpPartnersCut
import SharpPartnersReflect

/-! Support selection for twisted cubes and its composition with
horizontal thickening. -/
noncomputable section
namespace Cyclic.Sharp.Thick
open MeasureTheory Finset UnitAddTorus
open scoped Classical Matrix ENNReal
set_option autoImplicit false

def InputStatement : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {d m n r : ℕ} (M : Matrix (Fin m) (Fin d) ℤ)
      (f : Ext M → ℂ) (T : Star.Param (Ext M) → ℂ),
    2 ≤ n → r ≤ n → Active M r → Measurable f → (∀ x, ‖f x‖ ≤ 1) →
    (∀ a, Summable (fun l => ‖f (Ext.mk M a l)‖^2)) →
    (∀ a, (∑' l, ‖f (Ext.mk M a l)‖^2) ≤ 1) →
    Star.Base (Ext.μ M) (Star.square f) → Reflect.Phase T →
    eps n ≤ (Reflect.mixed (Ext.μ M) T (Reflect.same f)).re →
    ∃ D : Set (Ext M), MeasurableSet D ∧ (Ext.label '' D).Finite ∧
      Size (C*n) D ∧ Narrow D r ∧ eps (C*n) ≤ count M D ∧
      ∀ B ⊆ D, MeasurableSet B → eps (C*n)*(Ext.μ M).real B ≤
        Star.signed (Ext.μ M) (Reflect.integrand T (Reflect.same f)) B

def TwistedStatement : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {d m n r : ℕ} (M : Matrix (Fin m) (Fin d) ℤ)
      (f : Ext M → ℂ) (T : Star.Param (Ext M) → ℂ) (V : Finset (Z d)),
    2 ≤ n → r ≤ n → Active M r → Measurable f → (∀ x, ‖f x‖ ≤ 1) →
    (∀ a, Summable (fun l => ‖f (Ext.mk M a l)‖^2)) →
    (∀ a, (∑' l, ‖f (Ext.mk M a l)‖^2) ≤ 1) →
    Star.Base (Ext.μ M) (Star.square f) → Reflect.Phase T →
    eps n ≤ (Reflect.mixed (Ext.μ M) T (Reflect.same f)).re →
    ∃ U : Finset (Z d), V ⊆ U ∧ (Split.freq U).rank ≤ C*n + rank V + r ∧
      (∀ i : Fin d, i.val < r → Pi.single i 1 ∈ U) ∧
      ∀ u : Split (Split.freq U),
        ∃ (A : Matrix (Fin m) (Fin (Split.freq U).rank) ℤ)
          (e : Ext M ≃+ Ext A × Torus (d-(Split.freq U).rank)),
          MeasurePreserving e (Ext.μ M) ((Ext.μ A).prod (haar (d-(Split.freq U).rank))) ∧
          MeasurePreserving e.symm ((Ext.μ A).prod (haar (d-(Split.freq U).rank))) (Ext.μ M) ∧
          (∀ t, e.symm (0,t) = Ext.mk M (u.kernelTorus t) 0) ∧
          (∀ x, ((e x).1.base,(e x).2) = u.torusEquiv x.base) ∧
          ∃ B : Set (Ext M), MeasurableSet B ∧ Ext.μ M B ≠ ∞ ∧
            eps (C*n) ≤ (Ext.μ M).real B ∧ (Ext.μ M).real B ≤ (2:ℝ)^(C*n) ∧
            eps (C*n) ≤ Star.signed (Ext.μ M) (Reflect.integrand T (Reflect.same f)) B ∧
            ∀ y, Restriction.fibre (haar (d-(Split.freq U).rank)) (e.symm ⁻¹' B) y = 0 ∨
              eps (C*n) ≤ Restriction.fibre (haar (d-(Split.freq U).rank)) (e.symm ⁻¹' B) y

end Cyclic.Sharp.Thick
end
