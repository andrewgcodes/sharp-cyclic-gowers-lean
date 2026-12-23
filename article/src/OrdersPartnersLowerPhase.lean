import OrdersPartnersLowerDefs

noncomputable section
namespace Cyclic.Orders.Nil.Lower
open Finset Balance Filter Topology
open Sharp.Obstruction (rounded)
open Sharp.Vertical (realZ)
open scoped Classical BigOperators
set_option autoImplicit false

variable {m r p : ℕ}

open Sharp.Obstruction.Clock (arg arg_add arg_integral integral_vec)

theorem phase_lattice (m r : ℕ) (x : Vec (dim m r)) {y : Vec (dim m r)} (hy : integral y) :
    phase m r ((model m r).mul x y) = phase m r x := by
  obtain ⟨k,hk⟩ := integral_vec (time_integral m r hy)
  have he : arg (time m r ((model m r).mul x y)) + time m r y = arg (time m r x) := by
    rw [time_mul,hk,arg_add]
  obtain ⟨z,hz⟩ := eval_integral (integral_read hy).2 (arg_integral (time m r ((model m r).mul x y)))
  change Gowers.e (eval _ (arg (time m r ((model m r).mul x y)))) = _
  rw [eval_mul,he,hz,Gowers.e_int]
  rfl

theorem phase_equiv {x y : Vec (dim m r)} (h : (model m r).EquivMod x y) :
    phase m r x = phase m r y := by
  obtain ⟨k,hk,rfl⟩ := Model.equiv_iff.mp h
  exact (phase_lattice m r x hk).symm

theorem phase_center (m r : ℕ) (c : ℝ) (x : Vec (dim m r)) :
    phase m r ((model m r).mul (center m r c) x) = Gowers.e c * phase m r x := by
  rw [phase,eval_mul,eval_center,time_mul,time_center,zero_add,Sharp.Twist.phase_add]
  rfl

#print axioms phase_norm
#print axioms phase_equiv
#print axioms phase_center

end Cyclic.Orders.Nil.Lower
end
