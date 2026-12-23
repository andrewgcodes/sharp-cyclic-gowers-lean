import OrdersGowersPureLift
import OrdersGowersPureSelect

/-! For a fixed coset and base, the two fields in the cross coefficient
are independent of the variable displacement. The two changes of
representative have no effect on the fourth moment. -/
noncomputable section
namespace Cyclic.Orders.Nil.Pure
open Sharp MeasureTheory Filter UnitAddTorus
open scoped Classical ComplexConjugate BigOperators Matrix
set_option autoImplicit false
variable {n d s : ℕ} {M : Twist.IMat d} {B : Vec d → Vec d → ℝ}
  {θ : Z d → ℂ} {f : Vec d → ℂ}

open Twist (derivative row phase_add phase_norm action)

lemma phase_group {u v w z r : ℝ} {a b : ℂ} (he : u+v+w = z+r) :
    Gowers.e u * (Gowers.e v * a) * (Gowers.e w * conj b) =
      Gowers.e z * (Gowers.e r * a * conj b) := by
  calc
    _ = Gowers.e (u+v+w) * a * conj b := by rw [phase_add,phase_add]; ring
    _ = _ := by rw [he,phase_add]; ring

variable (h : Twist.Conditions M B θ f)
include h

lemma cross_formula (i : Primitive d s) (x a : Vec d) (w t : Torus s) :
    cross (form i B) (sectionAt i B f (x+a)) (sectionAt i B f x) w t =
      Gowers.e (B (a+i.re (Ext.rep w)) x - B (x+a) (i.re (Ext.rep w))) *
        derivative B f (a+i.re (Ext.rep w)) (x+i.re (Ext.rep t)) := by
  simp only [cross,form,sectionAt,action,Twist.dot_zero,add_zero,map_add,map_mul,
    ← Gowers.e_neg,derivative]
  rw [show i.re (Ext.rep t) + i.re (Ext.rep w) + (x+a) =
      x + i.re (Ext.rep t) + (a+i.re (Ext.rep w)) by abel,
    add_comm (i.re (Ext.rep t)) x]
  apply phase_group
  simp only [h.add_left,h.add_right]
  ring

theorem cross_fourth (i : Primitive d s) (x a : Torus d) (w : Torus s) :
    fourth (cross (form i B) (sectionAt i B f (Ext.rep x+Ext.rep a))
      (sectionAt i B f (Ext.rep x)) w) = fourth (slice i.torus (row B f (a+i.torus w)) x) := by
  have he := lift_fourth h i (Ext.rep x) (Ext.rep a+i.re (Ext.rep w))
  rw [Ext.torus_add,Ext.torus_rep,Ext.torus_rep] at he
  exact (phase_fourth (phase_norm _) (cross_formula h i (Ext.rep x) (Ext.rep a) w)).trans he

theorem cross_selection (hb : ∀ x, ‖f x‖ ≤ 1) (i : Primitive d s) :
    ∃ a x : Vec d,
      (∫ z, ∑' l, Toral.power (haar d) i.torus (row B f z) l ^ 2 ∂haar d) ≤
      ∫ w, fourth (cross (form i B) (sectionAt i B f (x+a)) (sectionAt i B f x) w) ∂haar s := by
  obtain ⟨a,x,he⟩ := select i.torus_measurable h.row_measurable (row_unit B hb)
  exact ⟨Ext.rep a,Ext.rep x,he.trans_eq (integral_congr_ae
    (Eventually.of_forall fun w => (cross_fourth h i x a w).symm))⟩

#print axioms cross_formula
#print axioms cross_selection

end Cyclic.Orders.Nil.Pure
end
