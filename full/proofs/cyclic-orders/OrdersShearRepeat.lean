import OrdersShearMetric

/-! The same lifted input may occupy every slot. A
failure of exact equality in any slot provides the needed
amplitude bound from the original guard. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
open ArrayLift (Layer profile)
open Nil (Vec)
open Nil (axis)
variable {v w : Vec (dim k r)} {P : Coefficients k r} {x y : Shifts k r}
variable {B : ℝ}
open Gowers
open Control.Period (phase_norm)
variable {L : ℝ} {a b : ℂ}
open NearFour.Exact (Stable)
variable {p : ℕ} {f : ZMod p → Vec r} {g : ZMod p → ℂ}


def repeatInput (k : ℕ) (v : Vec r) : Shifts k r := fun _ => v

lemma repeat_bound (k : ℕ) {v : Vec r} (hv : ‖v‖ ≤ B) : ‖repeatInput k v‖ ≤ B :=
  (pi_norm_le_iff_of_nonneg ((norm_nonneg v).trans hv)).mpr fun _ => hv

theorem repeat_guard (hk : 1 ≤ k) (hB : 1 ≤ B) (hs : Stable B f g) (u v : ZMod p) :
    Guard B (repeatInput k (f u)) (repeatInput k (f v)) (g u) (g v) := by
  refine ⟨hs.2.2.1 u,hs.2.2.1 v,?_⟩
  intro z hz
  have hh (j : Fin k) : ‖g v - g u‖ ≤ B * ‖z‖ ∧ (f v - f u = z j ∨ ‖g u‖ ≤ B * ‖z‖) := by
    have hi : Nil.integral (f v - f u - z j) := hz j
    obtain ⟨ha,hb⟩ := hs.2.2.2 u v (z j) hi
    have he := mul_le_mul_of_nonneg_left (norm_le_pi_norm z j) (zero_le_one.trans hB)
    exact ⟨ha.trans he,hb.imp_right (fun h => h.trans he)⟩
  refine ⟨(hh ⟨0,hk⟩).1,?_⟩
  by_cases hc : ‖g u‖ ≤ B * ‖z‖
  · exact Or.inr hc
  exact Or.inl (funext fun j => (hh j).2.resolve_right hc)

theorem repeat_metric (hk : 1 ≤ k) (hB : 1 ≤ B) (hs : Stable B f g)
    (P : Coefficients k r) (u v : ZMod p) :
    ‖g v*e (evaluate P (repeatInput k (f v))) - g u*e (evaluate P (repeatInput k (f u)))‖ ≤
      (rate k r B * dim k r) * (raw k r).model.dist
        (point (nearest P) (repeatInput k (f u))) (point (nearest P) (repeatInput k (f v))) :=
  metric_dist hB (repeat_bound k (hs.2.1 u)) (repeat_bound k (hs.2.1 v))
    (repeat_guard hk hB hs u v) P

#print axioms repeat_bound
#print axioms repeat_guard
#print axioms repeat_metric

end Cyclic.Orders.Joint.Shear
end
