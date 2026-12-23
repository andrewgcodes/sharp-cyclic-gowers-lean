import OrdersDenomLower
import OrdersCoordLead
import SharpDescentRounded

/-! The translation coordinates of a cycle lie on an exact period
grid. The centered time does not see the choice of representatives. -/
noncomputable section
namespace Cyclic.Orders.Nil.Lower
open Balance
open Sharp.Obstruction (centered centered_add)
set_option autoImplicit false
variable {m r p : ℕ}

theorem time_path (u : Cycle (model m r) p) (n : ℤ) :
    time m r (u.path n) = (n:ℝ) • time m r (u.path 1) :=
  funext fun i => u.first n _ (model_weight (.time i : Slot m r))

theorem time_rep [NeZero p] (u : Cycle (model m r) p) (x : ZMod p) :
    time m r (u.rep x) = (x.val:ℝ) • time m r (u.path 1) := by
  rw [Cycle.rep,time_path,Int.cast_natCast]

theorem time_velocity (u : Cycle (model m r) p) :
    integral ((p:ℝ) • time m r (u.path 1)) := by
  have he := u.periodic 0 p (by simp)
  simp only [Model.EquivMod,u.zero,Model.inv_zero,Model.zero_mul] at he
  have hv := time_integral m r he
  rwa [time_path,Int.cast_natCast] at hv

theorem centered_equiv {x y : Vec (dim m r)} (h : (model m r).EquivMod x y) :
    centered (time m r x) = centered (time m r y) := by
  obtain ⟨a,ha,rfl⟩ := Model.equiv_iff.mp h
  obtain ⟨k,hk⟩ := Sharp.Obstruction.Clock.integral_vec (time_integral m r ha)
  rw [time_mul,hk,centered_add]

#print axioms time_rep
#print axioms time_velocity
#print axioms centered_equiv
end Cyclic.Orders.Nil.Lower
end
