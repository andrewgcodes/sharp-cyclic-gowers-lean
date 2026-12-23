import SharpCoordDual
import SharpDenomPrimitive

/-! Projection along the sixfold parametrization of a primitive subtorus. -/
noncomputable section
namespace Cyclic.Sharp.Flat
open MeasureTheory Filter UnitAddTorus
open scoped Classical Matrix ComplexConjugate
set_option autoImplicit false
variable {d m s r : ℕ} {M : Matrix (Fin m) (Fin d) ℤ}
  (i : Primitive d s) (j : Primitive s r) {f : Ext M → ℂ}

def v (t : Torus s) : Coord.Vec d × Z m := (i.re (Ext.rep t),0)

def z (M : Matrix (Fin m) (Fin d) ℤ) (i : Primitive d s) (t : Torus s) : Ext M :=
  Ext.lift M (v i t)

def J (M : Matrix (Fin m) (Fin d) ℤ) (i : Primitive d s) (j : Primitive s r) (w : Torus r) :
    Ext M := Ext.lift M ((i.comp j).re ((6 : ℕ) • Ext.rep w),0)

def proj (f : Ext M → ℂ) (x : Ext M) : ℂ := ∫ w, f (x + J M i j w) ∂haar r

def band (f : Ext M → ℂ) : ℝ :=
  ∫ ξ in {ξ : Ext.Dual M | j.dual (i.dual ξ.label) = 0}, ‖Ext.hat f ξ‖^4 ∂Ext.μ Mᵀ

def square (f : Ext M → ℂ) : ℂ :=
  ∫ q : Ext M × Ext M, ∫ x, Gowers.delta q.1 (Gowers.delta q.2 f) x
      ∂Ext.μ M ∂(Ext.μ M).prod (Ext.μ M)

lemma v_measurable : Measurable (v (m := m) i) :=
  (i.re.continuous_of_finiteDimensional.measurable.comp (Ext.measurable_rep s)).prodMk
    measurable_const

lemma z_measurable (M : Matrix (Fin m) (Fin d) ℤ) : Measurable (z M i) :=
  (Ext.measurable_lift M).comp (v_measurable i)

lemma J_measurable (M : Matrix (Fin m) (Fin d) ℤ) : Measurable (J M i j) := by
  have hs : Measurable (fun w : Torus r => (6 : ℕ) • Ext.rep w) :=
    (measurable_const (a := (6 : ℕ))).smul (Ext.measurable_rep r)
  exact (Ext.measurable_lift M).comp
    (((i.comp j).re.continuous_of_finiteDimensional.measurable.comp hs).prodMk measurable_const)

lemma measurable_band_set (M : Matrix (Fin m) (Fin d) ℤ) :
    MeasurableSet {ξ : Ext.Dual M | j.dual (i.dual ξ.label) = 0} :=
  ((measurable_of_countable (fun l => j.dual (i.dual l))).comp
    (Ext.measurable_label Mᵀ)) (measurableSet_singleton 0)

#print axioms J_measurable
#print axioms measurable_band_set
end Cyclic.Sharp.Flat
