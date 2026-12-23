import OrdersGateCorrect
import OrdersShortExactFour
import OrdersDenomNearFourQuot

/-! The full lattice of integral relations, before selecting
any long or short directions. The target can have torsion. -/
noncomputable section
namespace Cyclic.Orders.Joint.Gate
open Finset Module
open Sharp (Z eps)
open Menu (eval cost)
open NearFour (Vec)
open NearFour.Anchor (realZ realZ_bound box mem_box read read_apply)
open NearFour.Metric (quotient quot_int extend_of_kernel)
open scoped Classical BigOperators
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] {d r k a : ℕ} {B : Fin d → G}

def lattice (B : Fin d → G) := (LinearMap.ker (read B)).map realZ

theorem mem_lattice {x : Vec d} : x ∈ lattice B ↔ ∃ z : Z d, read B z = 0 ∧ realZ z = x := by
  rfl

lemma finite_lattice (B : Fin d → G) (R : ℝ) :
    {x : Vec d | x ∈ lattice B ∧ ‖x‖ ≤ R}.Finite := by
  refine ((box d ⌈R⌉₊).finite_toSet.image realZ).subset ?_
  rintro x ⟨hx,hh⟩
  obtain ⟨z,_,rfl⟩ := mem_lattice.mp hx
  refine ⟨z,mem_box.mpr fun i => ?_,rfl⟩
  have h := (norm_le_pi_norm (realZ z) i).trans (hh.trans (Nat.le_ceil R))
  change ‖(z i:ℝ)‖ ≤ _ at h
  rw [Real.norm_eq_abs,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast] at h
  exact Nat.cast_le.mp h

structure Frame (B : Fin d → G) (r a : ℕ) where
  v : Fin r → Z d
  c : Vec d →ₗ[ℝ] Vec r
  rank : r ≤ d
  zero : ∀ i, read B (v i) = 0
  integral : ∀ z : Z d, read B z = 0 → ∀ i, ∃ m : ℤ, c (realZ z) i = (m : ℝ)
  recover : ∀ z : Z d, read B z = 0 → realZ z = ∑ i, c (realZ z) i • realZ (v i)
  bound : ∀ i x, |c x i| * ‖realZ (v i)‖ ≤ (2:ℝ)^a * ‖x‖
  dual : ∀ i j, c (realZ (v j)) i = if i = j then 1 else 0

#print axioms finite_lattice
end Cyclic.Orders.Joint.Gate
end
