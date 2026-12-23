import OrdersModelCube
import OrdersTorusDefs
import SharpGowersTwistCube

noncomputable section
namespace Cyclic.Orders.Nil
open Finset Sharp MeasureTheory UnitAddTorus Filter
open scoped Classical BigOperators ComplexConjugate Matrix
set_option autoImplicit false

variable {s : ℕ} {M : Twist.IMat s} {B : Vec s → Vec s → ℝ}
variable {θ : Z s → ℂ} {g h : Vec s → ℂ}

def cross (B : Vec s → Vec s → ℝ) (g h : Vec s → ℂ) (w t : Torus s) : ℂ :=
  Gowers.e (-B (Ext.rep w) (Ext.rep t)) * g (Ext.rep t + Ext.rep w) * conj (h (Ext.rep t))

theorem cross_measurable (hg : Twist.Conditions M B θ g) (hh : Twist.Conditions M B θ h) :
    Measurable (Function.uncurry (cross B g h)) := by
  have hw : Measurable fun z : Torus s × Torus s => Ext.rep z.1 :=
    (Ext.measurable_rep s).comp measurable_fst
  have hx : Measurable fun z : Torus s × Torus s => Ext.rep z.2 :=
    (Ext.measurable_rep s).comp measurable_snd
  have hb := hg.measurable_pairing.comp (hw.prodMk hx)
  exact ((Twist.e_measurable.comp hb.neg).mul (hg.measurable.comp (hx.add hw))).mul
    (continuous_star.measurable.comp (hh.measurable.comp hx))

lemma cross_bound (B : Vec s → Vec s → ℝ) (hg : ∀ x, ‖g x‖ ≤ 1)
    (hh : ∀ x, ‖h x‖ ≤ 1) (w t : Torus s) : ‖cross B g h w t‖ ≤ 1 := by
  rw [cross,norm_mul,norm_mul,Twist.phase_norm,one_mul,Complex.norm_conj]
  exact mul_le_one₀ (hg _) (norm_nonneg _) (hh _)

#print axioms cross_measurable

end Cyclic.Orders.Nil
end
