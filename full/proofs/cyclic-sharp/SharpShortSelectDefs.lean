import SharpDescentFibreDefs

/-! Lifts of a horizontal displacement pair. We enumerate both labels
simultaneously and use counting measure on the resulting pair. -/
noncomputable section
namespace Cyclic.Sharp.Fibre
open MeasureTheory UnitAddTorus Finset
open scoped Classical ENNReal
set_option autoImplicit false
variable {d m t n : ℕ} {M : Mat d m}

def qa (M : Mat d m) (a : TorusPair d) (l : Z m × Z m) : Ext M × Ext M :=
  (Ext.mk M (a 0) l.1,Ext.mk M (a 1) l.2)

lemma qa_measurable (M : Mat d m) :
    Measurable (Function.uncurry (qa M)) :=
  by
    unfold Function.uncurry qa
    apply Measurable.prodMk
    · apply Ext.mk_meas
      · exact (measurable_pi_apply (0 : Fin 2)).comp measurable_fst
      · exact measurable_snd.fst
    · apply Ext.mk_meas
      · exact (measurable_pi_apply (1 : Fin 2)).comp measurable_fst
      · exact measurable_snd.snd

abbrev Selected (n : ℕ) (M : Mat d m) (w : (Ext M × Ext M) → Z t → ℝ) : Prop :=
  ∃ (E : TorusPair d → Prop) (γ : TorusPair d → Z t) (q : TorusPair d → Ext M × Ext M),
      MeasurableSet {a | E a} ∧ Measurable γ ∧ (Set.range γ).Finite ∧ Measurable q ∧
      (∀ a, (q a).1.base = a 0) ∧ (∀ a, (q a).2.base = a 1) ∧
      eps (2*n) ≤ (steps 2 d).real {a | E a} ∧ ∀ a, E a → eps (2*n) ≤ w (q a) (γ a)

end Cyclic.Sharp.Fibre
end
