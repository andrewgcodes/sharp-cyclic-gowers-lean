import SharpShortTwistDefs

/-! Signed selection on any extension, in its original coordinates. -/
noncomputable section
namespace Cyclic.Sharp.Thick
open MeasureTheory Finset UnitAddTorus
open scoped Classical Matrix ENNReal
set_option autoImplicit false

def GeneralStatement : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {d m n : ℕ} (M : Matrix (Fin m) (Fin d) ℤ)
      (f : Ext M → ℂ) (T : Star.Param (Ext M) → ℂ) (V : Finset (Z d)),
    2 ≤ n → M.rank ≤ n → Measurable f → (∀ x, ‖f x‖ ≤ 1) →
    (∀ a, Summable (fun l => ‖f (Ext.mk M a l)‖^2)) →
    (∀ a, (∑' l, ‖f (Ext.mk M a l)‖^2) ≤ 1) →
    Star.Base (Ext.μ M) (Star.square f) → Reflect.Phase T →
    eps n ≤ (Reflect.mixed (Ext.μ M) T (Reflect.same f)).re →
    ∃ U : Finset (Z d), V ⊆ U ∧ (Split.freq U).rank ≤ C*n + rank V ∧
      (∀ i, M.row i ∈ U) ∧
      ∀ u : Split (Split.freq U),
        ∃ (A : Matrix (Fin m) (Fin (Split.freq U).rank) ℤ)
          (e : Ext M ≃+ Ext A × Torus (d-(Split.freq U).rank)),
          MeasurePreserving e (Ext.μ M) ((Ext.μ A).prod (haar (d-(Split.freq U).rank))) ∧
          MeasurePreserving e.symm ((Ext.μ A).prod (haar (d-(Split.freq U).rank))) (Ext.μ M) ∧
          (∀ t, e.symm (0,t) = Ext.lift M (u.realEquiv.symm (0,Ext.rep t),0)) ∧
          (∀ x, ((e x).1.base,(e x).2) = u.torusEquiv x.base) ∧
          ∃ B : Set (Ext M), MeasurableSet B ∧ Ext.μ M B ≠ ∞ ∧
            eps (C*n) ≤ (Ext.μ M).real B ∧ (Ext.μ M).real B ≤ (2:ℝ)^(C*n) ∧
            eps (C*n) ≤ Star.signed (Ext.μ M) (Reflect.integrand T (Reflect.same f)) B ∧
            ∀ y, Restriction.fibre (haar (d-(Split.freq U).rank)) (e.symm ⁻¹' B) y = 0 ∨
              eps (C*n) ≤ Restriction.fibre (haar (d-(Split.freq U).rank)) (e.symm ⁻¹' B) y

end Cyclic.Sharp.Thick
end
